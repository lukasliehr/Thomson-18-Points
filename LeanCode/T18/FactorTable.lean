import T18.FactorCheck
import T18.FactorPair
import T18.OrderedRows

namespace Thomson18.FactorReplay
open CAP CAP.Enum Ordered Ordered.Fast
noncomputable section

theorem library_ok (k : ℕ) (h : k < 8) :
    tableTest (library k) (low k) (up k) = true := by
  interval_cases k
  · exact t0_valid
  · exact t1_valid
  · exact t2_valid
  · exact t3_valid
  · exact t4_valid
  · exact t5_valid
  · exact t6_valid
  · exact t7_valid

theorem valid_columns : ∀ k : Fin 8, ∀ i : Fin 7, Leaf.columnOK 224 (columns k i) = true := by
  decide +kernel

theorem columns_ok (k : ℕ) (h : k < 8) (v : Key) :
    Leaf.columnOK 224 (columns k (lookup v)) = true :=
  match v with
  | none => valid_columns ⟨k,h⟩ 0
  | some i => valid_columns ⟨k,h⟩ ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩

theorem rows (k : ℕ) (hk : k < 8) (s : Fin 16) :
    D6.Rows (knot (low k) (up k) (2*s.val)) (knot (low k) (up k) (2*(s.val+1)))
      ((library k).p s) ((library k).q s) :=
  let hs := (allBelow_iff _ _).mp (library_ok k hk) s s.isLt
  let h' : allBelow (fun j => rowOK (library k)
        (knot (low k) (up k) (2*s.val)) (knot (low k) (up k) (2*(s.val+1)))
        (14*s.val+j) j) 14 = true := by
    simpa only [force,Nat.mul_eq,Nat.add_eq, mul_add, mul_one] using hs
  fun j => row_sound j.isLt ((allBelow_iff _ _).mp h' j j.isLt)

theorem col_link (k : ℕ) (i : Fin 6) :
    columns k (i.val+1) = (library k).col i := by fin_cases i <;> rfl

theorem p_link (k : ℕ) (s : Fin 16) (j : D6.J) :
    (fun i : Fin 6 => Leaf.unpack (columns k (i.val+1)) (14*s.val+j.val)) =
      (library k).p s j :=
  funext fun i => congrArg (fun c => Leaf.unpack c (14*s.val+j.val)) (col_link k i)

end
end Thomson18.FactorReplay

