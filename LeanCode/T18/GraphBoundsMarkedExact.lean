import T18.GraphBoundsMarkedCuts
import T18.GraphBoundsMarkedTrees

/-! Every remaining C03 marked slack is reduced to explicit Boolean
checks. The signed square root, Gram restriction, contacts, interpolation
and all occurrences of real numbers are handled in the transfer. -/

noncomputable section
namespace Thomson18.Marked.Special.Exterior
open Box12 Crossing
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
set_option Elab.async false

structure Unary : Prop where
  model0 : P0.model.test e0 = true
  high0 : Patch.signs P0.model P0.upperPanel P0.upperPanelProofs = true
  cost0 : P0.trial.upperOK e0 P0.cap = true
  low0 : Patch.signs P0.model P0.lowerPanel P0.lowerPanelProofs = true
  model1 : P1.model.test e1 = true
  high1 : Patch.signs P1.model P1.upperPanel P1.upperPanelProofs = true
  cost1 : P1.trial.upperOK e1 P1.cap = true
  low1 : Patch.signs P1.model P1.lowerPanel P1.lowerPanelProofs = true
  model2 : P2.model.test e2 = true
  high2 : Patch.signs P2.model P2.upperPanel P2.upperPanelProofs = true
  cost2 : P2.trial.upperOK e2 P2.cap = true
  low2 : Patch.signs P2.model P2.lowerPanel P2.lowerPanelProofs = true
  model3 : P3.model.test e3 = true
  high3 : Patch.signs P3.model P3.upperPanel P3.upperPanelProofs = true
  cost3 : P3.trial.upperOK e3 P3.cap = true
  low3 : Patch.signs P3.model P3.lowerPanel P3.lowerPanelProofs = true
  model4 : P4.model.test e4 = true
  high4 : Patch.signs P4.model P4.upperPanel P4.upperPanelProofs = true
  cost4 : P4.trial.upperOK e4 P4.cap = true
  low4 : Patch.signs P4.model P4.lowerPanel P4.lowerPanelProofs = true
  model5 : P5.model.test e5 = true
  high5 : Patch.signs P5.model P5.upperPanel P5.upperPanelProofs = true
  cost5 : P5.trial.upperOK e5 P5.cap = true
  low5 : Patch.signs P5.model P5.lowerPanel P5.lowerPanelProofs = true
  model6 : P6.model.test e6 = true
  high6 : Patch.signs P6.model P6.upperPanel P6.upperPanelProofs = true
  cost6 : P6.trial.upperOK e6 P6.cap = true
  low6 : Patch.signs P6.model P6.lowerPanel P6.lowerPanelProofs = true
  model7 : P7.model.test e7 = true
  high7 : Patch.signs P7.model P7.upperPanel P7.upperPanelProofs = true
  cost7 : P7.trial.upperOK e7 P7.cap = true
  low7 : Patch.signs P7.model P7.lowerPanel P7.lowerPanelProofs = true
  low8 : Patch.signs E8.model P8.lowerPanel P8.lowerPanelProofs = true
  low9 : Patch.signs E9.model P9.lowerPanel P9.lowerPanelProofs = true
  low10 : Patch.signs E10.model P10.lowerPanel P10.lowerPanelProofs = true
  low11 : Patch.signs E11.model P11.lowerPanel P11.lowerPanelProofs = true
  low12 : Patch.signs E12.model P12.lowerPanel P12.lowerPanelProofs = true
  low13 : Patch.signs E13.model P13.lowerPanel P13.lowerPanelProofs = true
  low14 : Patch.signs E14.model P14.lowerPanel P14.lowerPanelProofs = true
  low15 : Patch.signs E15.model P15.lowerPanel P15.lowerPanelProofs = true
  low16 : Patch.signs E16.model P16.lowerPanel P16.lowerPanelProofs = true
  low17 : Patch.signs E17.model P17.lowerPanel P17.lowerPanelProofs = true
  low18 : Patch.signs E18.model P18.lowerPanel P18.lowerPanelProofs = true

theorem Unary.ready0 (h : Unary) : Ready P0.trial 0 := by
  have hu : Good P0.upperPanel 0 := good (r := 0) (m := P0.model) (g := P0.upperPanelProofs) h.model0 h.high0
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P0.lowerPanel 0 := good (r := 0) (m := P0.model) (g := P0.lowerPanelProofs)
    h.model0 h.low0 (by unfold Cache.patchOK; decide +kernel)
  exact ready (p := P0.trial) (g := P0.cap) hl hl hu h.cost0

theorem Unary.ready1 (h : Unary) : Ready P1.trial 1 := by
  have hu : Good P1.upperPanel 1 := good (r := 1) (m := P1.model) (g := P1.upperPanelProofs) h.model1 h.high1
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P1.lowerPanel 1 := good (r := 1) (m := P1.model) (g := P1.lowerPanelProofs)
    h.model1 h.low1 (by unfold Cache.patchOK; decide +kernel)
  exact ready (p := P1.trial) (g := P1.cap) hl hl hu h.cost1

theorem Unary.ready2 (h : Unary) : Ready P2.trial 2 := by
  have hu : Good P2.upperPanel 2 := good (r := 2) (m := P2.model) (g := P2.upperPanelProofs) h.model2 h.high2
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P2.lowerPanel 2 := good (r := 2) (m := P2.model) (g := P2.lowerPanelProofs)
    h.model2 h.low2 (by unfold Cache.patchOK; decide +kernel)
  exact ready (p := P2.trial) (g := P2.cap) hl hl hu h.cost2

theorem Unary.ready3 (h : Unary) : Ready P3.trial 3 := by
  have hu : Good P3.upperPanel 3 := good (r := 3) (m := P3.model) (g := P3.upperPanelProofs) h.model3 h.high3
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P3.lowerPanel 3 := good (r := 3) (m := P3.model) (g := P3.lowerPanelProofs)
    h.model3 h.low3 (by unfold Cache.patchOK; decide +kernel)
  exact ready (p := P3.trial) (g := P3.cap) hl hl hu h.cost3

theorem Unary.ready4 (h : Unary) : Ready P4.trial 4 := by
  have hu : Good P4.upperPanel 4 := good (r := 4) (m := P4.model) (g := P4.upperPanelProofs) h.model4 h.high4
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P4.lowerPanel 4 := good (r := 4) (m := P4.model) (g := P4.lowerPanelProofs)
    h.model4 h.low4 (by unfold Cache.patchOK; decide +kernel)
  exact ready (p := P4.trial) (g := P4.cap) hl hl hu h.cost4

theorem Unary.ready5 (h : Unary) : Ready P5.trial 5 := by
  have hu : Good P5.upperPanel 5 := good (r := 5) (m := P5.model) (g := P5.upperPanelProofs) h.model5 h.high5
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P5.lowerPanel 5 := good (r := 5) (m := P5.model) (g := P5.lowerPanelProofs)
    h.model5 h.low5 (by unfold Cache.patchOK; decide +kernel)
  exact ready (p := P5.trial) (g := P5.cap) hu hl hu h.cost5

theorem Unary.ready6 (h : Unary) : Ready P6.trial 6 := by
  have hu : Good P6.upperPanel 6 := good (r := 6) (m := P6.model) (g := P6.upperPanelProofs) h.model6 h.high6
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P6.lowerPanel 6 := good (r := 6) (m := P6.model) (g := P6.lowerPanelProofs)
    h.model6 h.low6 (by unfold Cache.patchOK; decide +kernel)
  exact ready (p := P6.trial) (g := P6.cap) hu hl hu h.cost6

theorem Unary.ready7 (h : Unary) : Ready P7.trial 7 := by
  have hu : Good P7.upperPanel 7 := good (r := 7) (m := P7.model) (g := P7.upperPanelProofs) h.model7 h.high7
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P7.lowerPanel 7 := good (r := 7) (m := P7.model) (g := P7.lowerPanelProofs)
    h.model7 h.low7 (by unfold Cache.patchOK; decide +kernel)
  exact ready (p := P7.trial) (g := P7.cap) hu hl hu h.cost7

theorem Unary.ready8 (h : Unary) : Ready P8.trial 8 := by
  have hu : Good E8.patch 8 := good (r := 8) (m := E8.model) (g := E8.proofs) E8.model_ok E8.patch_ok
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P8.lowerPanel 8 := good (r := 8) (m := E8.model) (g := P8.lowerPanelProofs)
    E8.model_ok h.low8 (by unfold Cache.patchOK; decide +kernel)
  refine ⟨hu,hl,hu,valid8.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid8.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem Unary.ready9 (h : Unary) : Ready P9.trial 9 := by
  have hu : Good E9.patch 9 := good (r := 9) (m := E9.model) (g := E9.proofs) E9.model_ok E9.patch_ok
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P9.lowerPanel 9 := good (r := 9) (m := E9.model) (g := P9.lowerPanelProofs)
    E9.model_ok h.low9 (by unfold Cache.patchOK; decide +kernel)
  refine ⟨hu,hl,hu,valid9.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid9.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem Unary.ready10 (h : Unary) : Ready P10.trial 10 := by
  have hu : Good E10.patch 10 := good (r := 10) (m := E10.model) (g := E10.proofs) E10.model_ok E10.patch_ok
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P10.lowerPanel 10 := good (r := 10) (m := E10.model) (g := P10.lowerPanelProofs)
    E10.model_ok h.low10 (by unfold Cache.patchOK; decide +kernel)
  refine ⟨hu,hl,hu,valid10.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid10.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem Unary.ready11 (h : Unary) : Ready P11.trial 11 := by
  have hu : Good E11.patch 11 := good (r := 11) (m := E11.model) (g := E11.proofs) E11.model_ok E11.patch_ok
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P11.lowerPanel 11 := good (r := 11) (m := E11.model) (g := P11.lowerPanelProofs)
    E11.model_ok h.low11 (by unfold Cache.patchOK; decide +kernel)
  refine ⟨hu,hl,hu,valid11.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid11.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem Unary.ready12 (h : Unary) : Ready P12.trial 12 := by
  have hu : Good E12.patch 12 := good (r := 12) (m := E12.model) (g := E12.proofs) E12.model_ok E12.patch_ok
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P12.lowerPanel 12 := good (r := 12) (m := E12.model) (g := P12.lowerPanelProofs)
    E12.model_ok h.low12 (by unfold Cache.patchOK; decide +kernel)
  refine ⟨hu,hl,hu,valid12.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid12.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem Unary.ready13 (h : Unary) : Ready P13.trial 13 := by
  have hu : Good E13.patch 13 := good (r := 13) (m := E13.model) (g := E13.proofs) E13.model_ok E13.patch_ok
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P13.lowerPanel 13 := good (r := 13) (m := E13.model) (g := P13.lowerPanelProofs)
    E13.model_ok h.low13 (by unfold Cache.patchOK; decide +kernel)
  refine ⟨hu,hl,hu,valid13.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid13.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem Unary.ready14 (h : Unary) : Ready P14.trial 14 := by
  have hu : Good E14.patch 14 := good (r := 14) (m := E14.model) (g := E14.proofs) E14.model_ok E14.patch_ok
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P14.lowerPanel 14 := good (r := 14) (m := E14.model) (g := P14.lowerPanelProofs)
    E14.model_ok h.low14 (by unfold Cache.patchOK; decide +kernel)
  refine ⟨hu,hl,hu,valid14.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid14.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem Unary.ready15 (h : Unary) : Ready P15.trial 15 := by
  have hu : Good E15.patch 15 := good (r := 15) (m := E15.model) (g := E15.proofs) E15.model_ok E15.patch_ok
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P15.lowerPanel 15 := good (r := 15) (m := E15.model) (g := P15.lowerPanelProofs)
    E15.model_ok h.low15 (by unfold Cache.patchOK; decide +kernel)
  refine ⟨hu,hl,hu,valid15.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid15.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem Unary.ready16 (h : Unary) : Ready P16.trial 16 := by
  have hu : Good E16.patch 16 := good (r := 16) (m := E16.model) (g := E16.proofs) E16.model_ok E16.patch_ok
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P16.lowerPanel 16 := good (r := 16) (m := E16.model) (g := P16.lowerPanelProofs)
    E16.model_ok h.low16 (by unfold Cache.patchOK; decide +kernel)
  refine ⟨hu,hl,hu,valid16.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid16.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem Unary.ready17 (h : Unary) : Ready P17.trial 17 := by
  have hu : Good E17.patch 17 := good (r := 17) (m := E17.model) (g := E17.proofs) E17.model_ok E17.patch_ok
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P17.lowerPanel 17 := good (r := 17) (m := E17.model) (g := P17.lowerPanelProofs)
    E17.model_ok h.low17 (by unfold Cache.patchOK; decide +kernel)
  refine ⟨hu,hl,hu,valid17.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid17.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem Unary.ready18 (h : Unary) : Ready P18.trial 18 := by
  have hu : Good E18.patch 18 := good (r := 18) (m := E18.model) (g := E18.proofs) E18.model_ok E18.patch_ok
    (by unfold Cache.patchOK; decide +kernel)
  have hl : Good P18.lowerPanel 18 := good (r := 18) (m := E18.model) (g := P18.lowerPanelProofs)
    E18.model_ok h.low18 (by unfold Cache.patchOK; decide +kernel)
  refine ⟨hu,hl,hu,valid18.costPos,?_⟩
  intro t h₁ h₂
  change (((25:ℤ):ℝ) ≤ 100*t) at h₁
  change 100*t ≤ ((25:ℤ):ℝ)+((20:ℕ):ℝ) at h₂
  push_cast at h₁ h₂
  exact valid18.cap t ⟨by linarith only [h₁], by linarith only [h₂]⟩

structure Lateral : Prop where
  okN0LZ : test 0 1 false 14 (poly 0 1 P0.trial P1.trial false) treeN0LZ = true
  okN0HZ : test 0 1 true 14 (poly 0 1 P0.trial P1.trial true) treeN0HZ = true
  okN1LZ : test 1 2 false 14 (poly 1 2 P1.trial P2.trial false) treeN1LZ = true
  okN1HZ : test 1 2 true 14 (poly 1 2 P1.trial P2.trial true) treeN1HZ = true
  okN2LZ : test 2 3 false 14 (poly 2 3 P2.trial P3.trial false) treeN2LZ = true
  okN2HZ : test 2 3 true 14 (poly 2 3 P2.trial P3.trial true) treeN2HZ = true
  okN3LZ : test 3 4 false 14 (poly 3 4 P3.trial P4.trial false) treeN3LZ = true
  okN3HZ : test 3 4 true 14 (poly 3 4 P3.trial P4.trial true) treeN3HZ = true
  okN5LZ : test 5 6 false 14 (poly 5 6 P5.trial P6.trial false) treeN5LZ = true
  okN5HZ : test 5 6 true 14 (poly 5 6 P5.trial P6.trial true) treeN5HZ = true
  okN6LZ : test 6 7 false 14 (poly 6 7 P6.trial P7.trial false) treeN6LZ = true
  okN6HZ : test 6 7 true 14 (poly 6 7 P6.trial P7.trial true) treeN6HZ = true
  okN8LP : test 8 9 false 16 (both 8 9 P8.trial P9.trial false true) treeN8LP = true
  okN8LM : test 8 9 false 16 (both 8 9 P8.trial P9.trial false false) treeN8LM = true
  okN8HP : test 8 9 true 16 (both 8 9 P8.trial P9.trial true true) treeN8HP = true
  okN8HM : test 8 9 true 16 (both 8 9 P8.trial P9.trial true false) treeN8HM = true
  okN9LP : test 9 10 false 16 (both 9 10 P9.trial P10.trial false true) treeN9LP = true
  okN9LM : test 9 10 false 16 (both 9 10 P9.trial P10.trial false false) treeN9LM = true
  okN9HP : test 9 10 true 16 (both 9 10 P9.trial P10.trial true true) treeN9HP = true
  okN9HM : test 9 10 true 16 (both 9 10 P9.trial P10.trial true false) treeN9HM = true
  okN10LP : test 10 11 false 16 (both 10 11 P10.trial P11.trial false true) treeN10LP = true
  okN10LM : test 10 11 false 16 (both 10 11 P10.trial P11.trial false false) treeN10LM = true
  okN10HP : test 10 11 true 16 (both 10 11 P10.trial P11.trial true true) treeN10HP = true
  okN10HM : test 10 11 true 16 (both 10 11 P10.trial P11.trial true false) treeN10HM = true
  okN11LP : test 11 12 false 16 (both 11 12 P11.trial P12.trial false true) treeN11LP = true
  okN11LM : test 11 12 false 16 (both 11 12 P11.trial P12.trial false false) treeN11LM = true
  okN11HP : test 11 12 true 16 (both 11 12 P11.trial P12.trial true true) treeN11HP = true
  okN11HM : test 11 12 true 16 (both 11 12 P11.trial P12.trial true false) treeN11HM = true
  okN12LP : test 12 13 false 16 (both 12 13 P12.trial P13.trial false true) treeN12LP = true
  okN12LM : test 12 13 false 16 (both 12 13 P12.trial P13.trial false false) treeN12LM = true
  okN12HP : test 12 13 true 16 (both 12 13 P12.trial P13.trial true true) treeN12HP = true
  okN12HM : test 12 13 true 16 (both 12 13 P12.trial P13.trial true false) treeN12HM = true
  okN13LP : test 13 14 false 16 (both 13 14 P13.trial P14.trial false true) treeN13LP = true
  okN13LM : test 13 14 false 16 (both 13 14 P13.trial P14.trial false false) treeN13LM = true
  okN13HP : test 13 14 true 16 (both 13 14 P13.trial P14.trial true true) treeN13HP = true
  okN13HM : test 13 14 true 16 (both 13 14 P13.trial P14.trial true false) treeN13HM = true
  okN14LP : test 14 15 false 16 (both 14 15 P14.trial P15.trial false true) treeN14LP = true
  okN14LM : test 14 15 false 16 (both 14 15 P14.trial P15.trial false false) treeN14LM = true
  okN14HP : test 14 15 true 16 (both 14 15 P14.trial P15.trial true true) treeN14HP = true
  okN14HM : test 14 15 true 16 (both 14 15 P14.trial P15.trial true false) treeN14HM = true
  okN15LP : test 15 16 false 16 (both 15 16 P15.trial P16.trial false true) treeN15LP = true
  okN15LM : test 15 16 false 16 (both 15 16 P15.trial P16.trial false false) treeN15LM = true
  okN15HP : test 15 16 true 16 (both 15 16 P15.trial P16.trial true true) treeN15HP = true
  okN15HM : test 15 16 true 16 (both 15 16 P15.trial P16.trial true false) treeN15HM = true
  okN16LP : test 16 17 false 16 (both 16 17 P16.trial P17.trial false true) treeN16LP = true
  okN16LM : test 16 17 false 16 (both 16 17 P16.trial P17.trial false false) treeN16LM = true
  okN16HP : test 16 17 true 16 (both 16 17 P16.trial P17.trial true true) treeN16HP = true
  okN16HM : test 16 17 true 16 (both 16 17 P16.trial P17.trial true false) treeN16HM = true
  okN17LP : test 17 18 false 16 (both 17 18 P17.trial P18.trial false true) treeN17LP = true
  okN17LM : test 17 18 false 16 (both 17 18 P17.trial P18.trial false false) treeN17LM = true
  okN17HP : test 17 18 true 16 (both 17 18 P17.trial P18.trial true true) treeN17HP = true
  okN17HM : test 17 18 true 16 (both 17 18 P17.trial P18.trial true false) treeN17HM = true

theorem Lateral.band0 (h : Lateral) (b : Unary) : Zero 0 1 := by
  apply checked_zero b.ready0 b.ready1 (by decide +kernel) (by decide +kernel)
  intro alt
  cases alt
  · exact ⟨treeN0LZ,h.okN0LZ⟩
  · exact ⟨treeN0HZ,h.okN0HZ⟩

theorem Lateral.band1 (h : Lateral) (b : Unary) : Zero 1 2 := by
  apply checked_zero b.ready1 b.ready2 (by decide +kernel) (by decide +kernel)
  intro alt
  cases alt
  · exact ⟨treeN1LZ,h.okN1LZ⟩
  · exact ⟨treeN1HZ,h.okN1HZ⟩

theorem Lateral.band2 (h : Lateral) (b : Unary) : Zero 2 3 := by
  apply checked_zero b.ready2 b.ready3 (by decide +kernel) (by decide +kernel)
  intro alt
  cases alt
  · exact ⟨treeN2LZ,h.okN2LZ⟩
  · exact ⟨treeN2HZ,h.okN2HZ⟩

theorem Lateral.band3 (h : Lateral) (b : Unary) : Zero 3 4 := by
  apply checked_zero b.ready3 b.ready4 (by decide +kernel) (by decide +kernel)
  intro alt
  cases alt
  · exact ⟨treeN3LZ,h.okN3LZ⟩
  · exact ⟨treeN3HZ,h.okN3HZ⟩

theorem Lateral.band5 (h : Lateral) (b : Unary) : Zero 5 6 := by
  apply checked_zero b.ready5 b.ready6 (by decide +kernel) (by decide +kernel)
  intro alt
  cases alt
  · exact ⟨treeN5LZ,h.okN5LZ⟩
  · exact ⟨treeN5HZ,h.okN5HZ⟩

theorem Lateral.band6 (h : Lateral) (b : Unary) : Zero 6 7 := by
  apply checked_zero b.ready6 b.ready7 (by decide +kernel) (by decide +kernel)
  intro alt
  cases alt
  · exact ⟨treeN6LZ,h.okN6LZ⟩
  · exact ⟨treeN6HZ,h.okN6HZ⟩

theorem Lateral.band8 (h : Lateral) (b : Unary) : Both 8 9 := by
  apply checked_both b.ready8 b.ready9 (by decide +kernel) (by decide +kernel)
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN8LM,h.okN8LM⟩
  · exact ⟨treeN8LP,h.okN8LP⟩
  · exact ⟨treeN8HM,h.okN8HM⟩
  · exact ⟨treeN8HP,h.okN8HP⟩

theorem Lateral.band9 (h : Lateral) (b : Unary) : Both 9 10 := by
  apply checked_both b.ready9 b.ready10 (by decide +kernel) (by decide +kernel)
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN9LM,h.okN9LM⟩
  · exact ⟨treeN9LP,h.okN9LP⟩
  · exact ⟨treeN9HM,h.okN9HM⟩
  · exact ⟨treeN9HP,h.okN9HP⟩

theorem Lateral.band10 (h : Lateral) (b : Unary) : Both 10 11 := by
  apply checked_both b.ready10 b.ready11 (by decide +kernel) (by decide +kernel)
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN10LM,h.okN10LM⟩
  · exact ⟨treeN10LP,h.okN10LP⟩
  · exact ⟨treeN10HM,h.okN10HM⟩
  · exact ⟨treeN10HP,h.okN10HP⟩

theorem Lateral.band11 (h : Lateral) (b : Unary) : Both 11 12 := by
  apply checked_both b.ready11 b.ready12 (by decide +kernel) (by decide +kernel)
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN11LM,h.okN11LM⟩
  · exact ⟨treeN11LP,h.okN11LP⟩
  · exact ⟨treeN11HM,h.okN11HM⟩
  · exact ⟨treeN11HP,h.okN11HP⟩

theorem Lateral.band12 (h : Lateral) (b : Unary) : Both 12 13 := by
  apply checked_both b.ready12 b.ready13 (by decide +kernel) (by decide +kernel)
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN12LM,h.okN12LM⟩
  · exact ⟨treeN12LP,h.okN12LP⟩
  · exact ⟨treeN12HM,h.okN12HM⟩
  · exact ⟨treeN12HP,h.okN12HP⟩

theorem Lateral.band13 (h : Lateral) (b : Unary) : Both 13 14 := by
  apply checked_both b.ready13 b.ready14 (by decide +kernel) (by decide +kernel)
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN13LM,h.okN13LM⟩
  · exact ⟨treeN13LP,h.okN13LP⟩
  · exact ⟨treeN13HM,h.okN13HM⟩
  · exact ⟨treeN13HP,h.okN13HP⟩

theorem Lateral.band14 (h : Lateral) (b : Unary) : Both 14 15 := by
  apply checked_both b.ready14 b.ready15 (by decide +kernel) (by decide +kernel)
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN14LM,h.okN14LM⟩
  · exact ⟨treeN14LP,h.okN14LP⟩
  · exact ⟨treeN14HM,h.okN14HM⟩
  · exact ⟨treeN14HP,h.okN14HP⟩

theorem Lateral.band15 (h : Lateral) (b : Unary) : Both 15 16 := by
  apply checked_both b.ready15 b.ready16 (by decide +kernel) (by decide +kernel)
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN15LM,h.okN15LM⟩
  · exact ⟨treeN15LP,h.okN15LP⟩
  · exact ⟨treeN15HM,h.okN15HM⟩
  · exact ⟨treeN15HP,h.okN15HP⟩

theorem Lateral.band16 (h : Lateral) (b : Unary) : Both 16 17 := by
  apply checked_both b.ready16 b.ready17 (by decide +kernel) (by decide +kernel)
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN16LM,h.okN16LM⟩
  · exact ⟨treeN16LP,h.okN16LP⟩
  · exact ⟨treeN16HM,h.okN16HM⟩
  · exact ⟨treeN16HP,h.okN16HP⟩

theorem Lateral.band17 (h : Lateral) (b : Unary) : Both 17 18 := by
  apply checked_both b.ready17 b.ready18 (by decide +kernel) (by decide +kernel)
  intro alt s
  cases alt <;> cases s
  · exact ⟨treeN17LM,h.okN17LM⟩
  · exact ⟨treeN17LP,h.okN17LP⟩
  · exact ⟨treeN17HM,h.okN17HM⟩
  · exact ⟨treeN17HP,h.okN17HP⟩

theorem indices0 : ∀ i j : Fin 19, i.val + 1 = j.val → i.val ≠ 4 →
    (endpoint i).common = 0 → (endpoint j).common = 0 →
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6 := by decide +kernel

theorem Lateral.everyZero (a : Lateral) (b : Unary) (i j : Fin 19)
    (h : Adjacent 0 i j) : Zero i j := by
  have hi := h.next
  rcases indices0 i j h.next h.nocentral h.left h.right with rfl | rfl | rfl | rfl | rfl | rfl
  · have he : j = 1 := Fin.ext hi.symm
    subst j
    exact a.band0 b
  · have he : j = 2 := Fin.ext hi.symm
    subst j
    exact a.band1 b
  · have he : j = 3 := Fin.ext hi.symm
    subst j
    exact a.band2 b
  · have he : j = 4 := Fin.ext hi.symm
    subst j
    exact a.band3 b
  · have he : j = 6 := Fin.ext hi.symm
    subst j
    exact a.band5 b
  · have he : j = 7 := Fin.ext hi.symm
    subst j
    exact a.band6 b

theorem indices1 : ∀ i j : Fin 19, i.val + 1 = j.val → i.val ≠ 4 →
    (endpoint i).common = 1 → (endpoint j).common = 1 →
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by decide +kernel

theorem Lateral.everyBoth (a : Lateral) (b : Unary) (i j : Fin 19)
    (h : Adjacent 1 i j) : Both i j := by
  have hi := h.next
  rcases indices1 i j h.next h.nocentral h.left h.right with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : j = 9 := Fin.ext hi.symm
    subst j
    exact a.band8 b
  · have he : j = 10 := Fin.ext hi.symm
    subst j
    exact a.band9 b
  · have he : j = 11 := Fin.ext hi.symm
    subst j
    exact a.band10 b
  · have he : j = 12 := Fin.ext hi.symm
    subst j
    exact a.band11 b
  · have he : j = 13 := Fin.ext hi.symm
    subst j
    exact a.band12 b
  · have he : j = 14 := Fin.ext hi.symm
    subst j
    exact a.band13 b
  · have he : j = 15 := Fin.ext hi.symm
    subst j
    exact a.band14 b
  · have he : j = 16 := Fin.ext hi.symm
    subst j
    exact a.band15 b
  · have he : j = 17 := Fin.ext hi.symm
    subst j
    exact a.band16 b
  · have he : j = 18 := Fin.ext hi.symm
    subst j
    exact a.band17 b

theorem Lateral.outside (a : Lateral) (b : Unary) : Outside :=
  ⟨fun i j h x y z c _ hu _ => a.everyZero b i j h x y z c hu,
   fun i j h x y z c _ hu _ => a.everyBoth b i j h x y z c hu⟩

structure CommonChecks : Prop where
  low8 : checked 8 9 18 (smallRoot 8 9 panel8 panel9) lowerCut8 = true
  high8 : checked 8 9 14 (largeRoot 8 9 panel8 panel9) upperCut8 = true
  low9 : checked 9 10 18 (smallRoot 9 10 panel9 panel10) lowerCut9 = true
  high9 : checked 9 10 14 (largeRoot 9 10 panel9 panel10) upperCut9 = true
  low10 : checked 10 11 18 (smallRoot 10 11 panel10 panel11) lowerCut10 = true
  high10 : checked 10 11 14 (largeRoot 10 11 panel10 panel11) upperCut10 = true
  low11 : checked 11 12 18 (smallRoot 11 12 panel11 panel12) lowerCut11 = true
  high11 : checked 11 12 14 (largeRoot 11 12 panel11 panel12) upperCut11 = true
  low12 : checked 12 13 18 (smallRoot 12 13 panel12 panel13) lowerCut12 = true
  high12 : checked 12 13 14 (largeRoot 12 13 panel12 panel13) upperCut12 = true
  low13 : checked 13 14 18 (smallRoot 13 14 panel13 panel14) lowerCut13 = true
  high13 : checked 13 14 14 (largeRoot 13 14 panel13 panel14) upperCut13 = true
  low15 : checked 15 16 18 (smallRoot 15 16 panel15 panel16) lowerCut15 = true
  high15 : checked 15 16 14 (largeRoot 15 16 panel15 panel16) upperCut15 = true
  low16 : checked 16 17 18 (smallRoot 16 17 panel16 panel17) lowerCut16 = true
  high16 : checked 16 17 14 (largeRoot 16 17 panel16 panel17) upperCut16 = true
  low17 : checked 17 18 18 (smallRoot 17 18 panel17 panel18) lowerCut17 = true
  high17 : checked 17 18 14 (largeRoot 17 18 panel17 panel18) upperCut17 = true
  low14 : checked 14 15 18 (smallRoot 14 15 panel14 panel15) lowerCut14 = true
  high14 : checked 14 15 14 (largeRoot 14 15 panel14 panel15) upperCut14 = true

structure Numeric : Prop where
  unary : Unary
  lateral : Lateral
  common : CommonChecks

theorem Numeric.correct (h : Numeric) : CorrectTen :=
  ⟨⟨h.lateral.outside h.unary,
    h.common.low8,h.common.high8,
    h.common.low9,h.common.high9,
    h.common.low10,h.common.high10,
    h.common.low11,h.common.high11,
    h.common.low12,h.common.high12,
    h.common.low13,h.common.high13,
    h.common.low15,h.common.high15,
    h.common.low16,h.common.high16,
    h.common.low17,h.common.high17⟩,
    h.common.low14,h.common.high14⟩

theorem Numeric.folded (h : Numeric) : Cell.Folded := h.correct.folded

#print axioms Lateral.outside
#print axioms Numeric.correct
#print axioms Numeric.folded

end Thomson18.Marked.Special.Exterior
