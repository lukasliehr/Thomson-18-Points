import T18.DrawingEmbedDebt

/-! Translate deletion lower bounds to literal graph6 observations.
The screen is invoked only at nodes marked by a proposal. -/

noncomputable section
open Thomson18.Queue (Vertex edge allV allPairs allV_sound allPairs_sound)
open Thomson18.Generation (sumV sumV_eq)
open CAP.Enum Finset Thomson18.Drawing
open scoped Classical
namespace Thomson18.Deletion.Debt

def capacity (g : Graph) (i : Vertex) (k : ℕ) := sumV fun j =>
  (edge g i j && Nat.ble k (Rank.degree g j) && Nat.ble 2 (Rank.common g i j)).toNat

def need (g : Graph) (i : Vertex) := Rank.degree g i - 6

def viable (g d : ℕ) : Bool :=
  (allV fun i => Nat.ble (Rank.degree g i) (6+d) &&
    Nat.ble (need g i) (capacity g i 5)) &&
  Nat.ble (sumV (fun i => need g i - capacity g i 6) + Deletion.fours g) 6 &&
  Nat.ble (2 * sumV (need g)) (2*d + sumV (fun i => min (need g i) (capacity g i 7)))

variable {T A B : Atlas} {p : Equiv.Perm Vertex} {g : Graph} {n m : ℕ}

theorem capacity_card (h : Reads A g p) (i : Vertex) (k : ℕ) :
    capacity g i k = (usable A (p i) k).card :=
  let F := usable A (p i) k
  have eq (j : Vertex) : (edge g i j && Nat.ble k (Rank.degree g j) &&
      Nat.ble 2 (Rank.common g i j)).toNat = if p j ∈ F then 1 else 0 :=
    have ev : (edge g i j && Nat.ble k (Rank.degree g j) && Nat.ble 2 (Rank.common g i j)) = true ↔
        p j ∈ F := by
      have m : p j ∈ F ↔ p j ∈ A.nbr (p i) ∧ k ≤ A.degree (p j) ∧
          2 ≤ common A (p i) (p j) := Finset.mem_filter
      have a : p j ∈ A.nbr (p i) ↔ A.edge (p i) (p j) := Atlas.mem_nbr
      simp only [Bool.and_eq_true,h.degree,h.common,h i j,Nat.ble_eq,and_assoc]
      exact (and_congr a.symm Iff.rfl).trans m.symm
    by simp only [← ev]; cases (edge g i j && Nat.ble k (Rank.degree g j) &&
      Nat.ble 2 (Rank.common g i j)) <;> rfl
  by
    rw [capacity,sumV_eq]
    exact (sum_congr rfl fun j _ => eq j).trans <|
      (Equiv.sum_comp p (fun j => if j ∈ F then (1:ℕ) else 0)).trans (by simp [F])

theorem viable_of_possible (h : Reads A g p) (e : Possible A n) : viable g n = true :=
  have eq (i) : need g i = excess A (p i) := by rw [need,h.degree,excess]
  have localok (i : Vertex) : Nat.ble (Rank.degree g i) (6+n) &&
      Nat.ble (need g i) (capacity g i 5) := by
    simp only [Bool.and_eq_true,Nat.ble_eq,h.degree,eq,capacity_card h]
    exact ⟨e.individual _,e.incident _⟩
  have total : sumV (need g) = A.surplus := by
    rw [sumV_eq]
    exact (sum_congr rfl fun i _ => eq i).trans (Equiv.sum_comp p (excess A))
  have weak : sumV (fun i => need g i - capacity g i 6) = ∑ i, demand A i := by
    rw [sumV_eq,← Equiv.sum_comp p (demand A)]
    exact sum_congr rfl fun i _ => by rw [eq,capacity_card h];rfl
  have high : sumV (fun i => min (need g i) (capacity g i 7)) = ∑ i, doubleCap A i := by
    rw [sumV_eq,← Equiv.sum_comp p (doubleCap A)]
    exact sum_congr rfl fun i _ => by rw [eq,capacity_card h];rfl
  by
    simp only [viable,Bool.and_eq_true,Nat.ble_eq,weak,high,total,h.fours_eq]
    exact ⟨⟨(allBelow_iff _ _).mpr fun _ _ => localok _,e.weak⟩,e.paired⟩

def Goal (T : Atlas) (n : ℕ) : Prop :=
  ∃ A k, k ≤ n ∧ T.Reverse A k ∧ A.Envelope 0

theorem Goal.certificate (goal : Goal A n) (reg : A.Regular) (h : Reads A g p) :
    viable g n = true :=
  let ⟨_,_,k,path,env⟩ := goal
  viable_of_possible h (possible path reg env k)

theorem append (p₁ : T.Reverse B m) (p₂ : B.Reverse A n) : T.Reverse A (m+n) := by
  induction p₂ with
  | start => exact p₁
  | erase s hm del path ih => exact .erase s hm del ih

theorem Goal.up {x u y v : Label} (goal : Goal A n) (s : A.Cut x u y v)
    (hm : A.Least x y) : Goal (A.split x u y v) (n+1) :=
  have ⟨B,k,hk,path,env⟩ := goal
  ⟨B,1+k,by omega,append (.erase s hm s.can_delete .start) path,env⟩

#print axioms Goal.certificate
end Thomson18.Deletion.Debt

