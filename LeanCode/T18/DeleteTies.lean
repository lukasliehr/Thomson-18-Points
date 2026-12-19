import T18.DeletePrefer
import T18.DeleteSymmetry

/-! Transport the two finite neighbour sums through a graph reading.
No hash uniqueness property or symmetry search completeness is needed. -/

noncomputable section
open Thomson18.Drawing Finset
open Thomson18.Queue (Vertex edge)
open Thomson18.Generation (sumV sumV_eq)
open CAP.Enum
open scoped Classical
namespace Thomson18.Deletion.Refine

variable {A : Atlas} {g : Graph} {p : Equiv.Perm Vertex}
variable {x y : Label} {m : Marks} {del : Pair}

def localValue (g : Graph) (f : Vertex → ℕ) (i : Vertex) :=
  sumV fun j => if edge g i j then f j else 0

theorem local_eq (h : Reads A g p) {f : Vertex → ℕ} {F : Label → ℕ}
    (eq : ∀ i, f i = F (p i)) (i : Vertex) :
    localValue g f i = ∑ j ∈ A.nbr (p i), F j :=
  let t := fun j => if A.edge (p i) j then F j else 0
  have step (j : Vertex) : (if edge g i j then f j else 0) = t (p j) :=
    if_congr (h i j) (eq j) rfl
  have total : (∑ j, t j) = ∑ j ∈ A.nbr (p i), F j :=
    by simp only [t,Atlas.nbr,sum_filter]
  (sumV_eq _).trans ((sum_congr rfl fun j _ => step j).trans ((Equiv.sum_comp p t).trans total))

def initial (g : Graph) (i : Vertex) := Rank.degree g i + 32*neighborCost g i

theorem initial_eq (h : Reads A g p) (i : Vertex) : initial g i = startValue A (p i) :=
  have eq (j : Vertex) : (2:ℕ)^(4 * (Rank.degree g j - 4)) = 2^(4 * (A.degree (p j) - 4)) :=
    congrArg (fun v => (2:ℕ)^(4*(v-4))) (h.degree j)
  have cost : neighborCost g i = A.penalty (p i) :=
    local_eq (F := fun j => 2^(4*(A.degree j-4)))
      (f := fun j => 2^(4*(Rank.degree g j-4))) h eq i
  congrArg₂ Nat.add (h.degree i) (congrArg (32 * ·) cost)

def step (g : Graph) (f : Vertex → ℕ) (i : Vertex) :=
  (localValue g (fun j => mix (f j)) i + 33*f i) % width

theorem step_eq (h : Reads A g p) {f : Vertex → ℕ} {F : Label → ℕ}
    (eq : ∀ i, f i = F (p i)) (i : Vertex) :
    step g f i = update A F (p i) :=
  have a := local_eq (f := fun j => mix (f j)) (F := fun j => mix (F j))
    h (fun j => congrArg mix (eq j)) i
  congrArg (fun n => n % width) (congrArg₂ Nat.add a (congrArg (33 * ·) (eq i)))

def detail (g : Graph) (e : Pair) :=
  let f := step g (step g (initial g))
  (f e.1 + f e.2) % width

theorem detail_eq (h : Reads A g p) (e : Pair) :
    detail g e = secondary A (p e.1) (p e.2) :=
  have first := step_eq (f := initial g) (F := startValue A) h (initial_eq h)
  have second := step_eq (f := step g (initial g)) (F := update A (startValue A)) h first
  congrArg (fun n => n % width) (congrArg₂ Nat.add (second e.1) (second e.2))

def tied (g : Graph) (del e : Pair) :=
  !joins del e.1 e.2 && Nat.beq (Rank.common g e.1 e.2) 2 && Nat.beq (cost g del) (cost g e)

def holds (g : Graph) (del e : Pair) :=
  !tied g del e || Nat.ble (detail g del) (detail g e)

theorem Best.ends (h : Best A x y) (eq : Ends p del x y) : Best A (p del.1) (p del.2) :=
  eq.elim (fun z => by simpa only [z.1,z.2] using h)
    (fun z => by simpa only [z.1,z.2] using h.rev)

theorem selection (h : Reads A g p) (reg : A.Regular) (best : Best A (p del.1) (p del.2))
    (marks : Records A p m) : allList (holds g del) m = true :=
  (allList_iff _ _).mpr fun e he =>
    if tie : tied g del e = true then
      have ⟨left,matchCost⟩ := Bool.and_eq_true_iff.mp tie
      have two := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp left).2
      have ⟨_,_,box⟩ := marks e he
      have q := allowed_of_card reg box ((h.common _ _).symm.trans two)
      have eq := (h.cost del).symm.trans ((Nat.beq_eq.mp matchCost).trans (h.cost e))
      have le := (detail_eq h del).trans_le ((best _ _ _ _ q eq).trans_eq (detail_eq h e).symm)
      Bool.or_eq_true_iff.mpr (Or.inr (Nat.ble_eq.mpr le))
    else Bool.or_eq_true_iff.mpr (Or.inl (by simp [tie]))

#print axioms selection
end Thomson18.Deletion.Refine

