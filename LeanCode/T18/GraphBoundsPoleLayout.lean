import T18.GraphBoundsFour
import T18.DrawingRows

/-! Pole test layout. The high layout has seven neighbours in class A.
The low layout pads the neighbour set to three vertices. The remaining
ordinary vertices form class B. -/
noncomputable section
namespace Thomson18.Crossing.Star
open Finset
open scoped RealInnerProductSpace


def number (d : Bool) := if d then 7 else 3
def cluster (d : Bool) : Finset Label := if d then {1,2,3,4,5,6,7} else {1,2,3}
def cls (p : Label) (A : Finset Label) (i : Label) : Fin 3 :=
  if i = p then 2 else if i ∈ A then 0 else 1

def site (d : Bool) := cls 0 (cluster d)
def pair (d : Bool) (i j : Label) : Fin 3 :=
  if i = 0 then site d j else if j = 0 then site d i else 2

def typ (d : Bool) (i j k : Label) : Fin 4 :=
  if i = 0 ∨ j = 0 ∨ k = 0 then
    if i ∈ cluster d ∨ j ∈ cluster d ∨ k ∈ cluster d then
      if (i ∈ cluster d ∧ j ∈ cluster d) ∨ (i ∈ cluster d ∧ k ∈ cluster d) ∨
        (j ∈ cluster d ∧ k ∈ cluster d) then 0 else 1
    else 2
  else 3

theorem pair_symm : ∀ d i j, pair d i j = pair d j i := by decide +kernel
theorem cluster_size : ∀ d, (cluster d).card = number d := by decide +kernel
theorem outside : ∀ d, 0 ∉ cluster d := by decide +kernel

private theorem cls_card {p : Label} {A : Finset Label} (hp : p ∉ A) (c : Fin 3) :
    Fintype.card {i // cls p A i = c} =
      (if c = 0 then A.card else if c = 1 then 18 - (A.card + 1) else 1) :=
  have h₀ : univ.filter (fun i => cls p A i = 0) = A :=
    ext fun i => by
      rw [mem_filter, and_iff_right (mem_univ _)]
      by_cases hi : i = p
      · simp [hi,hp,cls]
      · simp [hi,cls]
  have h₁ : univ.filter (fun i => cls p A i = 1) = (insert p A)ᶜ :=
    ext fun i => by
      rw [mem_filter, and_iff_right (mem_univ _)]
      by_cases hi : i = p
      · simp [hi,cls]
      · simp [hi,cls]
  have h₂ : univ.filter (fun i => cls p A i = 2) = {p} :=
    ext fun i => by
      rw [mem_filter, and_iff_right (mem_univ _)]
      by_cases hi : i = p
      · simp [hi,cls]
      · by_cases h : i ∈ A <;> simp [hi,cls,h]
  have hx : c = 0 ∨ c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c
  by rw [Fintype.card_subtype]
     rcases hx with rfl|rfl|rfl
     · rw [h₀]; rfl
     · rw [h₁,card_compl,card_insert_of_notMem hp]; rfl
     · rw [h₂,card_singleton]; rfl

theorem arrange {d : Bool} {p : Label} {A : Finset Label}
    (hp : p ∉ A) (hn : A.card = number d) :
    ∃ σ : Equiv.Perm Label, σ 0 = p ∧ ∀ i, cls p A (σ i) = site d i :=
  have he (c : Fin 3) :
      Fintype.card {i // site d i = c} = Fintype.card {i // cls p A i = c} :=
    by rw [site,cls_card (outside d),cls_card hp,cluster_size,hn]
  let e := fun c => Fintype.equivOfCardEq (he c)
  let σ := Equiv.ofFiberEquiv (f := site d) (g := cls p A) e
  have hm : ∀ i, cls p A (σ i) = site d i := Equiv.ofFiberEquiv_map e
  have h₂ : cls p A (σ 0) = 2 := (hm 0).trans (by simp [site,cls])
  ⟨σ, by unfold cls at h₂; split_ifs at h₂ <;> first | assumption | contradiction, hm⟩

end Thomson18.Crossing.Star

