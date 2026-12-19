import T18.DeleteTies

/-!
A sufficient deletion proof using preferred completions and symmetry.
Existing direct proofs can be reused independently on any subset.
-/

noncomputable section
open Thomson18.Drawing Finset
open Thomson18.Queue (Vertex edge allPairs allPairs_sound Code)
open CAP.Enum
open scoped Classical
namespace Thomson18.Deletion.Refine

def scan (ts : List Whole.Block) (autos : List Code) :
    Nat → Nat → Graph → Marks → Proof → Bool
  | 0,_,g,_,t => t.here.check ts 0 g
  | n+1,r,g,m,t => t.here.check ts (n+1) g &&
      allPairs (fun i j =>
        !(Trail.trial g (n+1) r (Trail.witness t) i j && Trail.budget g n i j) ||
        autos.any (earlier g m i j) ||
        t.branches.any fun w =>
          Trail.respond g i j w.1
            (!chosen n w.1 m || !allList (holds w.1.child w.1.del) (w.1.extend m) ||
              Debt.bypass w.1.child n w.2 ||
              scan ts autos n (Trail.offer g i j) w.1.child (w.1.extend m) w.2))

variable {A T : Atlas} {n k r : ℕ} {ts : List Whole.Block} {autos : List Code}
variable {x u y v : Label} {g : Graph} {m : Marks} {t : Proof}

theorem scan_here (h : scan ts autos n r g m t = true) : t.here.check ts n g = true :=
  match n with
  | 0 => h
  | _+1 => (Bool.and_eq_true_iff.mp h).1

def Ready (ts : List Whole.Block) (n : ℕ) (A : Atlas) :=
  ∃ p autos r g m t, Reads A g p ∧ Records A p m ∧ Trail.Upper A r ∧
    scan ts autos n r g m t = true

theorem Ready.undo (s : A.Cut x u y v) (least : A.Least x y) (best : Best A x y)
    (env : A.Envelope n) (hn : n ≤ 5) (goal : Debt.Goal A n)
    (h : Ready ts (n+1) (A.split x u y v)) : Ready ts n A :=
  have ⟨_,autos,r,g,m,t,table,prior,cap,ok⟩ := h
  have ⟨p,read,marks,minimal⟩ := representative table prior x y autos
  have good := Trail.trial_ok s least env hn goal read cap (Trail.witness t)
  have pay := Trail.budget_ok s env read
  have hit := allPairs_sound (Bool.and_eq_true_iff.mp ok).2 (p.symm x) (p.symm y)
  have hit' := (Bool.or_eq_true_iff.mp hit).resolve_left (by simp [good,pay,minimal])
  have ⟨⟨c,w⟩,_,found⟩ := List.any_eq_true.mp hit'
  have ⟨front,back⟩ := Bool.and_eq_true_iff.mp found
  have ⟨joined,exactTwo⟩ := Bool.and_eq_true_iff.mp front
  have del := ends_of_joins joined
  have alt := alt_ends s read del exactTwo
  have accepted :=
    (Bool.or_eq_true_iff.mp back).resolve_left (Trail.no_cheaper s least env hn read alt)
  have ne : ¬edge g c.alt.1 c.alt.2 = true :=
    fun adj =>
      have f := (read _ _).mp adj
      have z := s.can_delete.2.2.2.2
      alt.elim (fun a => z (by simpa only [a.1,a.2] using f))
        (fun a => z (s.rev (by simpa only [a.1,a.2] using f)))
  have ⟨hr,child⟩ := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp accepted).resolve_left ne)
  have read' := step_down s read del hr
  have marks' := carry_marks s marks del alt
  have ch : chosen n c m = true :=
    Bool.and_eq_true_iff.mpr ⟨read'.budget env,read'.selected s.reg (del.least least) marks'⟩
  have tie := selection read' s.reg (best.ends del) marks'
  have checked := (Bool.or_eq_true_iff.mp child).resolve_left
    (by simp [ch,tie,Debt.no_bypass (goal.certificate s.reg read')])
  have cap' : Trail.Upper A (Trail.offer g (p.symm x) (p.symm y)) :=
    .inr ⟨x,u,y,v,s.allow,(Trail.offer_eq s read).symm⟩
  ⟨_,_,_,_,_,_,read',marks',cap',checked⟩

theorem Ready.descend (path : Path T A k) :
    ∀ n, n+k ≤ 5 → A.Envelope n → Debt.Goal A n → Ready ts (n+k) T → Ready ts n A :=
  Path.rec
    (motive := fun B j _ => ∀ n, n+j ≤ 5 → B.Envelope n → Debt.Goal B n →
      Ready ts (n+j) T → Ready ts n B)
    (fun _ _ _ _ h => h)
    (fun {_ _ _ _ _ j} s hm best _ ih l len env goal h =>
      have eq : l+1+j = l+(j+1) := by omega
      Ready.undo s hm best env (by omega) goal
        (ih (l+1) (eq.trans_le len) (s.bounds env) (goal.up s hm) (eq.symm ▸ h)))
    path

def Answer (xs : List Whole.Block) (g : Graph) : Prop :=
  (∃ (blocks : List Whole.Block) (t : Proof), blocks ⊆ xs ∧
    (Debt.bypass g 5 t || Trail.scan blocks 5 (Trail.grade 11 11) g [] t) = true) ∨
  ∃ (blocks : List Whole.Block) (autos : List Code) (t : Proof), blocks ⊆ xs ∧
    scan blocks autos 5 (Trail.grade 11 11) g [] t = true

def Walks (xs : List Whole.Block) (roots : List Graph) := ∀ g ∈ roots, Answer xs g

variable {xs : List Whole.Block} {roots left right : List Graph}

theorem Walks.append (a : Walks xs left) (b : Walks xs right) :
    Walks xs (left ++ right) :=
  fun g hg => (List.mem_append.mp hg).elim (a g) (b g)

theorem of_original (h : Trail.Walks xs roots) : Walks xs roots :=
  fun g hg => .inl (h _ hg)

theorem resolve {p : Equiv.Perm Vertex} (read : Reads T g p) (doneG : Answer xs g)
    (hs : Seed T) (hd : k ≤ 5) (path : Path T A k) (env : A.Envelope 0)
    (bound : (univ.filter fun i => A.degree i = 4).card ≤ 4+k) : Outcome xs A :=
  have henv : A.Envelope (5-k) :=
    ⟨fun i => le_trans (env.1 i) (by omega),env.2.1,le_trans env.2.2 (by omega)⟩
  have self : Debt.Goal A (5-k) := ⟨A,0,Nat.zero_le _,.start,env⟩
  doneG.elim
    (fun old =>
      have ⟨blocks,t,sub,ht⟩ := old
      have good := Debt.viable_of_possible read (Debt.possible path.original hs.sphere.toRegular env hd)
      have root : Trail.Ready blocks 5 T p :=
        ⟨_,g,[],t,read,by simp [Records],.inl rfl,
          (Bool.or_eq_true_iff.mp ht).resolve_left (by simp [Debt.no_bypass good])⟩
      have start : Trail.Ready blocks (5-k+k) T p := (Nat.sub_add_cancel hd).symm ▸ root
      have ⟨_,_,_,_,rd,_,_,ok⟩ :=
        Trail.Ready.descend path.original (5-k) (by omega) henv self start
      (verdict rd env (by omega) _ (Trail.scan_here ok)).extend sub)
    (fun new =>
      have ⟨blocks,autos,t,sub,ht⟩ := new
      have root : Ready blocks 5 T :=
        ⟨p,autos,_,g,[],t,read,by simp [Records],.inl rfl,ht⟩
      have start : Ready blocks (5-k+k) T := (Nat.sub_add_cancel hd).symm ▸ root
      have ⟨_,_,_,_,_,_,rd,_,_,ok⟩ := Ready.descend path (5-k) (by omega) henv self start
      (verdict rd env (by omega) _ (scan_here ok)).extend sub)

/-- Reuse all 34 prior proofs without modifying the original route. -/
theorem traversal (generation : Generation.Priority.Reached 18 roots)
    (walk : Walks xs (Trail.Pilot.remaining roots)) : Cover.Traversal xs :=
  fun T A d hs hd path env bound =>
    if cut : Cover.CutPair A.edge then Or.inr (Or.inr cut)
    else
      have ⟨B,hB,preferred⟩ := restart hs hd path env
      have conn := Generation.linked_of_no_cut hB.sphere.toRegular preferred.original cut
      have ⟨g,hg,_,read⟩ := Generation.Priority.root generation hB conn
      have proof : Answer xs g :=
        if prior : g ∈ Trail.Paired.roots then .inl (Trail.Paired.assembled xs g prior)
        else walk g (List.mem_filter.mpr ⟨hg,by simp [prior]⟩)
      resolve read proof hB hd preferred env bound

#print axioms traversal
end Thomson18.Deletion.Refine

