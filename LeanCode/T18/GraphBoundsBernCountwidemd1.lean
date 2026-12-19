import T18.GraphBoundsBernCountwidemd1Part02

namespace Thomson18.Crossing.Bern.Countwidemd1
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem node1110 : Safe small (child small 1 0 (child small 0 1 (child small 1 1 (child small 0 1 lo)))) (child small 1 0 (child small 0 1 (child small 1 1 (child small 0 1 aux)))) :=
  valid_safe small cap.pre (.split 2 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 914558657 7046) (.leaf 1 0)) (.split 1 (.split 2 (.leaf 721288584 33575) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0)) (.split 2 (.leaf 1 0) (.leaf 1 0))) (.split 2 (.split 1 (.split 2 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.split 1 (.leaf 1 0) (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.leaf 1 0))))) (.leaf 1 0)) (.split 1 (.leaf 1 0) (.leaf 1 0))))
      (child small 1 0 (child small 0 1 (child small 1 1 (child small 0 1 lo)))) (child small 1 0 (child small 0 1 (child small 1 1 (child small 0 1 aux)))) (by decide +kernel)

theorem node1111 : Safe small (child small 1 1 (child small 0 1 (child small 1 1 (child small 0 1 lo)))) (child small 1 1 (child small 0 1 (child small 1 1 (child small 0 1 aux)))) :=
  valid_safe small cap.pre (.split 2 (.split 2 (.leaf 1 0) (.split 2 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0))) (.split 2 (.split 2 (.split 2 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.split 0 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0))) (.split 0 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0))))
      (child small 1 1 (child small 0 1 (child small 1 1 (child small 0 1 lo)))) (child small 1 1 (child small 0 1 (child small 1 1 (child small 0 1 aux)))) (by decide +kernel)

theorem node111 : Safe small (child small 0 1 (child small 1 1 (child small 0 1 lo))) (child small 0 1 (child small 1 1 (child small 0 1 aux))) :=
  split_safe small cap.pre 1 _ _ node1110 node1111

theorem node11 : Safe small (child small 1 1 (child small 0 1 lo)) (child small 1 1 (child small 0 1 aux)) :=
  split_safe small cap.pre 0 _ _ node110 node111

theorem node1 : Safe small (child small 0 1 lo) (child small 0 1 aux) :=
  split_safe small cap.pre 1 _ _ node10 node11

theorem node : Safe small lo aux :=
  split_safe small cap.pre 0 _ _ node0 node1

theorem sign (x y z : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (h : pEval box negDet x y z ≤ 0) : 0 ≤ pEval box slack x y z :=
  Thomson18.Crossing.Bern.parts_sound box slack negDet rootX_ok rootY_ok
    (expand_safe pre cap dominance₁ dominance₂ node) x y z
    (by simpa [box] using hx.1) (by simpa [box] using hx.2)
    (by simpa [box] using hy.1) (by simpa [box] using hy.2)
    (by simpa [box] using hz.1) (by simpa [box] using hz.2) h

#print axioms sign

end Thomson18.Crossing.Bern.Countwidemd1
