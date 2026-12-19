import T18.Basic

/-! The two-height problem. All constants in this file are exact. -/
noncomputable section
namespace Thomson18.Height

def f (p : ℝ × ℝ) : ℝ := energy (rings p.1 p.2)

def m : ℝ × ℝ :=
  (67514716845029962484966385241967001915889084610756814059132668646675735583623115448128508719542940314349049972 / 10^110,
   20341042434316499595498115891975459812997894601398800728844333750133815847215759740765470008244848501085007449 / 10^110)

def R : ℝ := 1 / 10^106

def J (p : ℝ × ℝ) : Prop :=
  (675/1000 ≤ p.1 ∧ p.1 ≤ 676/1000) ∧ (203/1000 ≤ p.2 ∧ p.2 ≤ 204/1000)

def K (p : ℝ × ℝ) : Prop := |p.1 - m.1| ≤ R ∧ |p.2 - m.2| ≤ R

theorem m_mem_J : J m := by norm_num [J, m]

theorem R_pos : 0 < R := by norm_num [R]

end Thomson18.Height

