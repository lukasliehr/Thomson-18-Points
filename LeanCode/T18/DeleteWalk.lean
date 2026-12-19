import T18.DeleteWindow

/-!
A deletion walk with two shared thresholds. Replies are needed only
for candidates inside the interval. If the other diagonal beats the
candidate strictly, the reply need not construct a child graph.
-/

noncomputable section
open Thomson18.Queue (Vertex edge allPairs allPairs_sound)
open Thomson18.Drawing Finset
open scoped Classical

namespace Thomson18.Deletion.Trail

def respond (g : Graph) (i j : Vertex) (c : Candidate) (next : Bool) : Bool :=
  (joins c.del i j && two g c) &&
    (cheaper g c.alt (offer g i j) ||
      (edge g c.alt.1 c.alt.2 || (removes g c && next)))

def scan (ts : List Whole.Block) : Nat → Nat → Graph → Marks → Proof → Bool
  | 0,_,g,_,t => t.here.check ts 0 g
  | n+1,r,g,m,t => t.here.check ts (n+1) g &&
      allPairs (fun i j =>
        !(trial g (n+1) r (witness t) i j && budget g n i j) ||
        t.branches.any fun w =>
          respond g i j w.1
            (!chosen n w.1 m || Debt.bypass w.1.child n w.2 ||
              scan ts n (offer g i j) w.1.child (w.1.extend m) w.2))

variable {A T : Atlas} {p : Equiv.Perm Vertex} {n k r : ℕ} {ts : List Whole.Block}
variable {x u y v : Label} {g : Graph} {m : Marks} {t : Proof}

theorem scan_here (h : scan ts n r g m t = true) : t.here.check ts n g = true :=
  match n with
  | 0 => h
  | _+1 => (Bool.and_eq_true_iff.mp h).1

def Ready (ts : List Whole.Block) (n : ℕ) (A : Atlas) (p : Equiv.Perm Vertex) :=
  ∃ r g m t, Reads A g p ∧ Records A p m ∧ Upper A r ∧ scan ts n r g m t = true

theorem Ready.undo (s : A.Cut x u y v) (least : A.Least x y) (env : A.Envelope n)
    (hn : n ≤ 5) (goal : Debt.Goal A n)
    (h : Ready ts (n+1) (A.split x u y v) p) : Ready ts n A p :=
  have ⟨r,g,m,t,read,marks,cap,ok⟩ := h
  have good := trial_ok s least env hn goal read cap (witness t)
  have pay := budget_ok s env read
  have hit := allPairs_sound (Bool.and_eq_true_iff.mp ok).2 (p.symm x) (p.symm y)
  have hit' := (Bool.or_eq_true_iff.mp hit).resolve_left (by simp [good,pay])
  have ⟨⟨c,w⟩,_,found⟩ := List.any_eq_true.mp hit'
  have ⟨front,back⟩ := Bool.and_eq_true_iff.mp found
  have ⟨joined,exactTwo⟩ := Bool.and_eq_true_iff.mp front
  have del := ends_of_joins joined
  have alt := alt_ends s read del exactTwo
  have accepted := (Bool.or_eq_true_iff.mp back).resolve_left (no_cheaper s least env hn read alt)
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
  have checked := (Bool.or_eq_true_iff.mp child).resolve_left
    (by simp [ch,Debt.no_bypass (goal.certificate s.reg read')])
  have cap' : Upper A (offer g (p.symm x) (p.symm y)) :=
    .inr ⟨x,u,y,v,s.allow,(offer_eq s read).symm⟩
  ⟨_,_,_,_,read',marks',cap',checked⟩

theorem Ready.descend (path : T.Reverse A k) :
    ∀ n, n+k ≤ 5 → A.Envelope n → Debt.Goal A n → Ready ts (n+k) T p → Ready ts n A p :=
  Atlas.Reverse.rec
    (motive := fun B j _ => ∀ n, n+j ≤ 5 → B.Envelope n → Debt.Goal B n →
      Ready ts (n+j) T p → Ready ts n B p)
    (fun _ _ _ _ h => h)
    (fun {_ _ _ _ _ j} s hm _ _ ih l len env goal h =>
      have eq : l+1+j = l+(j+1) := by omega
      Ready.undo s hm env (by omega) goal
        (ih (l+1) (eq.trans_le len) (s.bounds env) (goal.up s hm) (eq.symm ▸ h)))
    path

def Walks (xs : List Whole.Block) (roots : List Graph) : Prop :=
  ∀ g ∈ roots, ∃ (blocks : List Whole.Block) (t : Proof), blocks ⊆ xs ∧
    (Debt.bypass g 5 t || scan blocks 5 (grade 11 11) g [] t) = true

variable {xs : List Whole.Block} {roots left right : List Graph}

theorem Walks.append (a : Walks xs left) (b : Walks xs right) :
    Walks xs (left ++ right) :=
  fun g hg => (List.mem_append.mp hg).elim (a g) (b g)

/-- Consumes the final coverage theorem of either priority split route. -/
theorem traversal (generation : Generation.Priority.Reached 18 roots)
    (walk : Walks xs roots) : Cover.Traversal xs :=
  fun T A d hs hd path env bound =>
    if cut : Cover.CutPair A.edge then Or.inr (Or.inr cut)
    else
      have hl := Generation.linked_of_no_cut hs.sphere.toRegular path cut
      have ⟨g,hg,p,read⟩ := Generation.Priority.root generation hs hl
      have ⟨blocks,t,sub,ht⟩ := walk g hg
      have good := Debt.viable_of_possible read (Debt.possible path hs.sphere.toRegular env hd)
      have root : Ready blocks 5 T p :=
        ⟨_,g,[],t,read,by simp [Records],.inl rfl,
          (Bool.or_eq_true_iff.mp ht).resolve_left (by simp [Debt.no_bypass good])⟩
      have henv : A.Envelope (5-d) :=
        ⟨fun i => le_trans (env.1 i) (by omega),env.2.1,le_trans env.2.2 (by omega)⟩
      have self : Debt.Goal A (5-d) := ⟨A,0,Nat.zero_le _,.start,env⟩
      have start : Ready blocks (5-d+d) T p := (Nat.sub_add_cancel hd).symm ▸ root
      have ⟨_,_,_,_,rd,_,_,ok⟩ := Ready.descend path (5-d) (by omega) henv self start
      (verdict rd env (by omega) _ (scan_here ok)).extend sub

#print axioms traversal
end Thomson18.Deletion.Trail
