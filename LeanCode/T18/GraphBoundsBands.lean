import T18.GraphBoundsDefs

/-! Marked-anchor bounds for the two edge classes. -/
noncomputable section
namespace Thomson18.Queue
open scoped RealInnerProductSpace Classical
open Finset


/-- Lower edge threshold in the checker, after the +1 shift. -/
theorem edge_lower {Y : Configuration} (hb : Geometric Y) {i j : Label}
    (he : Contact Y i j) :
    ((if (both Y i j).card == 0 then 1600000000 else
        if (both Y i j).card == 1 then 1450000000 else 1370000000 : ℕ) : ℝ) ≤
        (⟪Y i,Y j⟫ + 1) * 10^9 :=
  if hz : (both Y i j).card = 0 then
    have hl := (hb.zero i j he.1 hz).resolve_left (by linarith only [he.2])
    by norm_num [hz]; linarith only [hl]
  else if ho : (both Y i j).card = 1 then
    have hl := (hb.one i j he.1 ho).resolve_left (by linarith only [he.2])
    by norm_num [ho]; linarith only [hl]
  else by norm_num [hz,ho]; linarith only [he.2]

theorem nonedge_upper {Y : Configuration} (hb : Geometric Y) {i j : Label}
    (hne : i ≠ j) (he : ¬ Contact Y i j) :
    (⟪Y i,Y j⟫ + 1) * 10^9 ≤
      ((if (both Y i j).card == 0 then 820000000 else
        if (both Y i j).card == 1 then 1250000000 else
        if Nat.ble 2 (thinBoth Y i j).card then 1370000000 else 1350000000 : ℕ) : ℝ) :=
  have ht : ⟪Y i,Y j⟫ < 37/100 := lt_of_not_ge fun h => he ⟨hne,h⟩
  if hz : (both Y i j).card = 0 then
    have hu := (hb.zero i j hne hz).resolve_right (by linarith only [ht])
    by norm_num [hz]; linarith only [hu]
  else if ho : (both Y i j).card = 1 then
    have hu := (hb.one i j hne ho).resolve_right (by linarith only [ht])
    by norm_num [ho]; linarith only [hu]
  else if hs : 2 ≤ (thinBoth Y i j).card then
    by norm_num [hz,ho,Nat.ble_eq,hs]; linarith only [ht]
  else
    have hu : ⟪Y i,Y j⟫ < 35/100 := lt_of_not_ge fun h => hs (hb.high i j hne he h)
    by norm_num [hz,ho,Nat.ble_eq,hs]; linarith only [hu]

end Thomson18.Queue

