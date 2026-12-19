import T18.AnchorsCap
import T18.AnchorsReflCapData
import T18.AnchorsShared
import T18.AnchorsMatchK3

namespace Thomson18.Anchors
open Refl
set_option maxRecDepth 100000
set_option Elab.async false

theorem extraP_sound (r s t : ℝ) : ev extraP r s t = extra r s t := by
  simp only [extraP, gapP, ev_smul, ev_mul, ev_pow, ev_add, ev_sub, ev_con, ev_vR, ev_vS,
    ev_vT, extra]
  push_cast
  ring

theorem match3 (r s t : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    value Band3.terms r s t / 2^80 - extra r s t ≤
      blend cap3.cert cap4.cert (744/1000) (760/1000) num3 r s t := by
  have h := ev_nonneg r s t match3_check hr hs ht
  rw [ev_sub, ev_add, ev_smul, ev_sortMons, rowP_sound r s t cap3.ratFits cap4.ratFits
      cap3.slices cap4.slices cap3.slices_flat cap4.slices_flat
      (fun r s t => cached_sound r s t _ cap3.asm)
      (fun r s t => cached_sound r s t _ cap4.asm),
    ev_vT, extraP_sound] at h
  have e1 : ((93/125 : ℚ) : ℝ) = 744/1000 := by norm_num
  have e2 : ((19/25 : ℚ) : ℝ) = 760/1000 := by norm_num
  have e3 : (((17469281074217/12500000000000) : ℚ) : ℝ) = num3 := by norm_num [num3]
  have e4 : ((1/1208925819614629174706176 : ℚ) : ℝ) = 1/2^80 := by norm_num
  rw [e1, e2, e3, e4, Rat.cast_zero,sub_zero] at h
  linarith

#print axioms match3
end Thomson18.Anchors
