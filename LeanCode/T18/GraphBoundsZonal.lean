import T18.GraphBoundsCounts
import T18.LabelledRoot

/-! Exact factors for the 13 nonconstant zonal matrices of N18-mixed.json.
The two classes of the table are expanded to labels before projection. -/
noncomputable section
namespace Thomson18.Crossing.Price
open scoped RealInnerProductSpace
open Labelled Finset Matrix
def zrow (a : Bool) : ℕ → ℤ × ℤ
  | 0 => if a then (0,-4085078740695) else (0,-4076867322328)
  | 1 => if a then (0,331776355875) else (0,334642656708)
  | 2 => if a then (-32431841386,750900190874) else (27294230076,892242639556)
  | 3 => if a then (-32819011401,157320215412) else (22094073240,233686830271)
  | 4 => if a then (0,103541979874) else (0,127546308701)
  | 5 => if a then (0,53469015681) else (0,101371998349)
  | 6 => if a then (0,0) else (0,0)
  | 7 => if a then (0,0) else (0,0)
  | 8 => if a then (0,0) else (0,0)
  | 9 => if a then (0,5667231674) else (0,15946073429)
  | 10 => if a then (0,12690851501) else (0,29703333549)
  | 11 => if a then (0,-20838844850) else (0,450461840)
  | 12 => if a then (0,-23861890366) else (0,-422841190)
  | _ => (0,0)

def zsq (a : Bool) (l : Label) :=
  (zrow a l.val).1.natAbs ^ 2 + (zrow a l.val).2.natAbs ^ 2

def zmat (l : Label) : Matrix Label (Fin 2) ℤ :=
  fun i j => if j.val == 0 then (zrow (marked i) l.val).1 else (zrow (marked i) l.val).2

def zonal (Y : Configuration) (i j : Label) : ℝ :=
  ∑ l : Label, Labelled.gram (zmat l) 48 i j * Zonal.P (l.val + 1) ⟪Y i,Y j⟫

theorem zonal_nonneg {Y : Configuration} (ha : Admissible Y) :
    0 ≤ ∑ i, ∑ j, zonal Y i j :=
  calc
    0 ≤ ∑ l : Label, ∑ i, ∑ j, Labelled.gram (zmat l) 48 i j * Zonal.P (l.val+1) ⟪Y i,Y j⟫ :=
      sum_nonneg fun l _ => Zonal.projection (gram_psd (zmat l) 48) ha.2 _
    _ = ∑ i, ∑ l : Label, ∑ j, Labelled.gram (zmat l) 48 i j * Zonal.P (l.val+1) ⟪Y i,Y j⟫ := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem zmat_diag (i l : Label) :
    Labelled.gram (zmat l) 48 i i = (zsq (marked i) l : ℝ)/4^48 := by
  simp [gram_entry,zsq,zmat,Fin.sum_univ_two,sq]

theorem ztrace_check : tally (fun i => tally (zsq (marked i))) = 316188153363754586169097778 :=
  by decide +kernel

theorem trace_eq {Y : Configuration} (ha : Admissible Y) :
    Labelled.trace (zonal Y) = 316188153363754586169097778 / 4^48 :=
  have he : Labelled.trace (zonal Y) =
      (tally (fun i => tally (zsq (marked i))) : ℝ) / 4^48 := by
    simp only [Labelled.trace,zonal,zmat_diag,real_inner_self_eq_norm_sq,ha.2,one_pow,
      Zonal.P_one,mul_one,tally_eq,Nat.cast_sum,sum_div]
  by rw [he,ztrace_check,Nat.cast_ofNat]

theorem enough {Y : Configuration} (ha : Admissible Y) :
    120.084736798 < CAP.Wsos.dsum3 tripleCost / 6 - Labelled.trace (zonal Y) := by
  rw [sum_cost,trace_eq ha]
  norm_num

#print axioms enough

end Thomson18.Crossing.Price

