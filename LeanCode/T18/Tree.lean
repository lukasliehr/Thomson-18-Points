import T18.TreeKernel
import T18.Penalty

/-! A closed chord box contains all its boundary points. Tree shape is
checked independently of the Legendre lower bound on each leaf. -/
namespace Thomson18.Tree
noncomputable section
open scoped RealInnerProductSpace

abbrev Grid := Pair → Nat → ℝ
abbrev Chords := Pair → ℝ

def Contains (g : Grid) (x : Chords) (b : Box) : Prop :=
  ∀ i, g i (b i.val).1 ≤ x i ∧ x i ≤ g i (b i.val).2

variable {g : Grid} {x : Chords} {b : Box}

theorem below_contains (h : Contains g x b) (i : Pair) (k : Nat) (hk : x i ≤ g i k) :
    Contains g x (below b i k) :=
  fun j => if hj : j = i then by simpa [below, hj] using And.intro (h i).1 hk
    else by simpa [below, show j.val ≠ i.val from fun e => hj (Fin.ext e)] using h j

theorem above_contains (h : Contains g x b) (i : Pair) (k : Nat) (hk : g i k ≤ x i) :
    Contains g x (above b i k) :=
  fun j => if hj : j = i then by simpa [above, hj] using And.intro hk (h i).2
    else by simpa [above, show j.val ≠ i.val from fun e => hj (Fin.ext e)] using h j

theorem split (h : Contains g x b) (i : Pair) (k : Nat) :
    Contains g x (below b i k) ∨ Contains g x (above b i k) :=
  (le_total (x i) (g i k)).imp (below_contains h i k) (above_contains h i k)

def Leaves (P : Nat → Box → Prop) : Nat → Nat → Nat → Box → Nat → Prop
  | 0, _, _, _, _ => False
  | d+1, n, t, box, base =>
    if Nat.beq n 1 then P base box else
      Leaves P d (leftSize t) (leftCode t) (below box (axis t) (cut t)) base ∧
      Leaves P d (Nat.sub n (leftSize t)) (rightCode t) (above box (axis t) (cut t))
        (base + leftSize t)

theorem legal_axis {n t : Nat} (hl : legal n t b = true) : axis t < 153 :=
  Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hl).1).1).1

theorem reach {P : Nat → Box → Prop} {d n t base : Nat}
    (hs : shape d n t b = true) (hl : Leaves P d n t b base) (hb : Contains g x b) :
    ∃ j c, P j c ∧ Contains g x c := by
  induction d generalizing n t b base
  · exact False.elim hl
  case succ d ih =>
    by_cases h : Nat.beq n 1 = true
    · exact ⟨base,b,by simpa only [Leaves,if_pos h] using hl,hb⟩
    · simp only [shape, Leaves, if_neg h, Bool.and_eq_true] at hs hl
      exact (split hb ⟨axis t, legal_axis hs.1⟩ (cut t)).elim
        (ih hs.2.1 hl.1) (ih hs.2.2 hl.2)

def Low (Y : Configuration) := Admissible Y ∧ energy Y ≤ U

theorem low_perm {Y : Configuration} (h : Low Y) (σ : Equiv.Perm Label) : Low (Y ∘ σ) :=
  ⟨perm_adm h.1 σ, (perm_energy Y σ).trans_le h.2⟩

/-- A degree-six energy certificate may use the payload at the indicated
ordinal, or any other witness proving the same inequality. -/
def Priced (s : Ticket) (g : Grid) (measure : Configuration → Chords) : Prop :=
  Leaves (fun _ c => ∀ Y, Admissible Y → Contains g (measure Y) c → U < energy Y)
    96 s.leaves s.tree full 0

theorem ordinary {s : Ticket} {Y : Configuration} {measure : Configuration → Chords}
    (hs : valid s = true) (hE : Priced s g measure) (hy : Low Y) :
    ¬ Contains g (measure Y) full :=
  fun hb =>
    let ⟨_, _, e, h⟩ := reach (Bool.and_eq_true_iff.mp hs).2 hE hb
    hy.2.not_gt (e Y hy.1 h)

/-- Each validated graph transfer is a true permutation carrying all
adjacency entries. Identity suffices for the untouched trees. -/
theorem relabel {s : Ticket} (hs : valid s = true) :
    ∃ σ : Equiv.Perm Label, ∀ i j, Queue.edge s.target i j = Queue.edge s.source (σ i) (σ j) :=
  let ok : transferOK s = true := (Bool.and_eq_true_iff.mp hs).1
  if h : isTransfer s = true then
    have hv : s.labels.valid = true ∧ Queue.allPairs (edgeMatch s) = true :=
      Bool.and_eq_true_iff.mp (by simpa only [transferOK, if_pos h] using ok)
    ⟨s.labels.perm hv.1, fun i j => eq_of_beq (Queue.allPairs_sound hv.2 i j)⟩
  else
    have he : s.target = s.source := by simpa [transferOK, h] using ok
    ⟨Equiv.refl _, fun i j => congrArg (fun t => Queue.edge t i j) he⟩

end
end Thomson18.Tree

