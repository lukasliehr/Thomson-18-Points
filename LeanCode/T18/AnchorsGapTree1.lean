import T18.AnchorsGapData1
import T18.GraphBoundsBernTransfer

/-! Prove both entrywise lower bounds and verify all 15 leaves. -/
namespace Thomson18.Anchors.Gap1
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

open CAP CAP.Bernstein Thomson18.Crossing.Bern
noncomputable def cfg : Compression := ⟨176,18446744073709552261,10862074460540819214369914499418843850558015397139833823701795293738389605449728,15⟩
noncomputable def small := slim p cfg

private theorem cap : Capacity p cfg := capacity (by decide +kernel)
private theorem checkX : (rootOk p (pack p xs) &&
    dominates p cfg (rootX p (pack p xs)) shortX) = true := by decide +kernel
private theorem checkY : (rootOk p (pack p ys) &&
    dominates p cfg (rootX p (pack p ys)) shortY) = true := by decide +kernel

theorem rx : rootOk p (pack p xs) = true := (Bool.and_eq_true_iff.mp checkX).1
theorem ry : rootOk p (pack p ys) = true := (Bool.and_eq_true_iff.mp checkY).1
private theorem pre : Pre p := (rootOk_eq p (pack p xs) rx).1

private theorem node000 : Safe small (child small 0 0 (child small 1 0 (child small 0 0 shortX)))
      (child small 0 0 (child small 1 0 (child small 0 0 shortY))) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.leaf 1046354 22593) (.split 1 (.leaf 1 0) (.leaf 1 0))) (.leaf 1 0)) (child small 0 0 (child small 1 0 (child small 0 0 shortX)))
      (child small 0 0 (child small 1 0 (child small 0 0 shortY))) (by decide +kernel)

private theorem node001 : Safe small (child small 0 1 (child small 1 0 (child small 0 0 shortX)))
      (child small 0 1 (child small 1 0 (child small 0 0 shortY))) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.leaf 1 0))) (.leaf 1 0)) (child small 0 1 (child small 1 0 (child small 0 0 shortX)))
      (child small 0 1 (child small 1 0 (child small 0 0 shortY))) (by decide +kernel)

private theorem node00 : Safe small (child small 1 0 (child small 0 0 shortX))
      (child small 1 0 (child small 0 0 shortY)) :=
  split_safe small cap.pre 0 _ _ node000 node001

private theorem node01 : Safe small (child small 1 1 (child small 0 0 shortX))
      (child small 1 1 (child small 0 0 shortY)) :=
  valid_safe small cap.pre (.split 0 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (child small 1 1 (child small 0 0 shortX))
      (child small 1 1 (child small 0 0 shortY)) (by decide +kernel)

private theorem node0 : Safe small (child small 0 0 shortX)
      (child small 0 0 shortY) :=
  split_safe small cap.pre 1 _ _ node00 node01

private theorem node1 : Safe small (child small 0 1 shortX)
      (child small 0 1 shortY) :=
  valid_safe small cap.pre (.split 1 (.split 0 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (child small 0 1 shortX)
      (child small 0 1 shortY) (by decide +kernel)

private theorem node : Safe small shortX
      shortY :=
  split_safe small cap.pre 0 _ _ node0 node1

theorem safe : Safe p (rootX p (pack p xs)) (rootX p (pack p ys)) :=
  expand_safe pre cap (Bool.and_eq_true_iff.mp checkX).2 (Bool.and_eq_true_iff.mp checkY).2 node
#print axioms safe
end Thomson18.Anchors.Gap1
