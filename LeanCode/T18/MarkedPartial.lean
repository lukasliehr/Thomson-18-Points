import T18.MarkedBoxTransfer
import T18.MarkedR08

/-! Reuse every covered cell while removing whole proved endpoints.
The list can be extended without replaying any earlier grid. -/
noncomputable section
namespace Thomson18.Marked.Cell
set_option Elab.async false

def Signed (xs : List (Fin 19)) : Prop := ∀ r ∈ xs, Box12.Cover.EndpointTest r

theorem record {r : Fin 19} {xs : List (Fin 19)}
    (p : Box12.Cover.EndpointTest r) (q : Signed xs) : Signed (r :: xs) := by
  intro i hi
  rcases List.mem_cons.mp hi with e|h
  · exact e.symm ▸ p
  · exact q i h

def Residual (xs : List (Fin 19)) : Prop :=
  ∀ r : Fin 19, r ∉ xs → ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → x ≤ y → y ≤ z →
    Plain.prod x ≤ 744/1000 → 0 ≤ det (Plain.prod x) (Plain.prod y) (Plain.prod z) →
    ¬ Covers (plainCells r.val) (Plain.radius x) (Plain.radius y) (Plain.radius z) →
    0 ≤ 2^52 * Poly.ordinary r (Plain.radius x) (Plain.radius y) (Plain.radius z)

theorem restore {xs : List (Fin 19)} (certified : Signed xs) (h : Residual xs) :
    OrdinaryRemaining := by
  intro r x y z hx hy hz hxy hyz hu hd hk
  by_cases hr : r ∈ xs
  · exact ordinary_of_product (certified r hr) hx hy hz hxy hyz hu hd
  · exact h r hr x y z hx hy hz hxy hyz hu hd hk

theorem initial : Signed [4,8] :=
  record Box12.E4.signed (record Box12.R08.signed (show Signed [] from fun _ h => nomatch h))

#print axioms initial
#print axioms restore
end Thomson18.Marked.Cell
