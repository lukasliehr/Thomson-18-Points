import T18.DrawingEmbedDebtCheck
import T18.DrawingEmbedRoutes

/-!
A pruned forest. A cut reply with coinciding removed vertices is a
request to run the degree filter. It is accepted only after the filter
actually rejects the graph. All other replies use the original solver.
-/

noncomputable section
open Thomson18.Queue (Vertex edge allV allPairs allV_sound allPairs_sound)
open Thomson18.Drawing Finset
open scoped Classical
namespace Thomson18.Deletion.Debt

def marked (t : Proof) : Bool :=
  match t.here with
  | .cut c => c.u == c.v
  | _ => false

def bypass (g n : ℕ) (t : Proof) := marked t && !viable g n

theorem no_bypass {g n : ℕ} (h : viable g n = true) (t : Proof) :
    bypass g n t = false := by simp [bypass,h]

def scan (ts : List Whole.Block) : Nat → Graph → Marks → Proof → Bool
  | 0,g,_,t => t.here.check ts 0 g
  | n+1,g,m,t => t.here.check ts (n+1) g &&
      allPairs (fun x y => !needs g x y || t.branches.any fun r =>
        respond g x y r.1
          (!chosen n r.1 m || bypass r.1.child n r.2 || scan ts n r.1.child (r.1.extend m) r.2))


theorem scan_here {ts : List Whole.Block} {n : ℕ} {g : Graph} {m : Marks} {t : Proof}
    (h : scan ts n g m t = true) : t.here.check ts n g = true :=
  by cases n with
    | zero => exact h
    | succ n => exact (Bool.and_eq_true_iff.mp h).1

theorem response_of_scan {ts : List Whole.Block} {n : ℕ} {g : Graph} {m : Marks} {t : Proof}
    (h : scan ts (n+1) g m t = true) {x y : Vertex} (he : needs g x y = true) :
    ∃ (c : Candidate) (p : Proof), joins c.del x y = true ∧ two g c = true ∧
      (edge g c.alt.1 c.alt.2 = true ∨ (removes g c = true ∧
        (chosen n c m = true → viable c.child n = true → scan ts n c.child (c.extend m) p = true))) := by
  have ht := allPairs_sound (Bool.and_eq_true_iff.mp h).2 x y
  simp only [he,Bool.not_true,Bool.false_or,List.any_eq_true,respond,
    Bool.and_eq_true,Bool.or_eq_true] at ht
  obtain ⟨⟨c,p⟩,_,⟨ha,hb⟩,hc⟩ := ht
  refine ⟨c,p,ha,hb,hc.imp_right (fun z => ⟨z.1,fun hh cert => ?_⟩)⟩
  exact z.2.resolve_left (by simp [hh,no_bypass cert])


variable {A T : Atlas} {p : Equiv.Perm Vertex} {n k : ℕ} {ts : List Whole.Block}
variable {x u y v : Label}

def Ready (ts : List Whole.Block) (n : ℕ) (A : Atlas) (p : Equiv.Perm Vertex) :=
  ∃ g m t, Reads A g p ∧ Records A p m ∧ scan ts n g m t = true

theorem Ready.undo (s : A.Cut x u y v) (min : A.Least x y) (env : A.Envelope n) (goal : Goal A n)
    (h : Ready ts (n+1) (A.split x u y v) p) : Ready ts n A p := by
  obtain ⟨g,m,t,read,marks,ok⟩ := h
  obtain ⟨c,w,joinsC,hc,left⟩ := response_of_scan ok (need_split s read)
  have del := ends_of_joins joinsC
  have alt := alt_ends s read del hc
  have ne : ¬edge g c.alt.1 c.alt.2 = true := by
    rw [read]
    have z := s.can_delete.2.2.2.2
    rcases alt with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact z
    · rw [a,b]; exact fun e => z (s.rev e)
  obtain ⟨hr,child⟩ := left.resolve_left ne
  have read' := step_down s read del hr
  have marks' := carry_marks s marks del alt
  have ch : chosen n c m = true :=
    Bool.and_eq_true_iff.mpr ⟨read'.budget env,read'.selected s.reg (del.least min) marks'⟩
  exact ⟨c.child,c.extend m,w,read',marks',child ch (goal.certificate s.reg read')⟩

theorem Ready.descend (path : T.Reverse A k) (env : A.Envelope n) (goal : Goal A n)
    (h : Ready ts (n+k) T p) : Ready ts n A p := by
  induction path generalizing n with
  | start => exact h
  | @erase A x u y v k s hm _ _ ih =>
    rw [show n+(k+1) = n+1+k by omega] at h
    exact Ready.undo s hm env goal (ih (s.bounds env) (goal.up s hm) h)


def Walks (xs : List Whole.Block) (roots : List Graph) : Prop :=
  ∀ g ∈ roots, ∃ (blocks : List Whole.Block) (t : Proof), blocks ⊆ xs ∧
    (bypass g 5 t || scan blocks 5 g [] t) = true

theorem traversal {xs : List Whole.Block} {lists : ℕ → List Graph}
    (h : Generation.Priority.Remaining lists) (walk : Walks xs (lists 18)) : Cover.Traversal xs :=
  fun T A d hs hd path env bound =>
    if cut : Cover.CutPair A.edge then Or.inr (Or.inr cut)
    else
      have hl := Generation.linked_of_no_cut hs.sphere.toRegular path cut
      have ⟨g,hg,p,read⟩ := Generation.Priority.root h.final hs hl
      have ⟨blocks,t,sub,ht⟩ := walk g hg
      have good := viable_of_possible read (possible path hs.sphere.toRegular env hd)
      have origin : Ready blocks (5-d+d) T p := by
        rw [Nat.sub_add_cancel hd]
        exact ⟨g,[],t,read,by simp [Records],by simpa [no_bypass good] using ht⟩
      have henv : A.Envelope (5-d) :=
        ⟨fun i => le_trans (env.1 i) (by omega),env.2.1,le_trans env.2.2 (by omega)⟩
      have self : Goal A (5-d) := ⟨A,0,Nat.zero_le _,.start,env⟩
      have ⟨_,_,_,rd,_,ok⟩ := Ready.descend path henv self origin
      (verdict rd env (by omega) _ (scan_here ok)).extend sub

#print axioms traversal
end Thomson18.Deletion.Debt
