import T18.CenterData
import CAP.Interval.Ball

/-! Check every pair in the original ring order against the permuted signed
integer table. Products, roots, and sums use the Lean4CAP ball checker. -/

noncomputable section
namespace Thomson18.Centers
open CAP.Interval
open scoped RealInnerProductSpace

abbrev Ball := ℕ × ℕ × Bool
abbrev XYZ := Ball × Ball × Ball
def bias : ℕ := 281474976710656
def aa : Ball := (282217308872827,1,true)
def bb : Ball := (281698628837432,1,true)
def z0 : Ball := (281474976710656,0,true)
def z1 : Ball := (282574488338432,0,true)
def half : Ball := (282024732524544,0,true)
def negB := fsub bias z0
def rad (x : Ball) := fsub bias z1 (fmul 40 bias x x)
def root (x : Ball) (t : ℕ) := fsqrt 40 bias (rad x) t
def diagRoot (x : Ball) (t : ℕ) := fsqrt 40 bias (fmul 40 bias (rad x) half) t

def xyz : Label → XYZ :=
  let u := root aa 811091105006
  let v := diagRoot bb 761217953612
  let w := root bb 1076524753920
  let z := diagRoot aa 573528020510
  ![(z0,z0,z1), (z0,z0,negB z1),
    (u,z0,aa), (z0,u,aa), (negB u,z0,aa), (z0,negB u,aa),
    (v,v,bb), (negB v,v,bb), (negB v,negB v,bb), (v,negB v,bb),
    (w,z0,negB bb), (z0,w,negB bb), (negB w,z0,negB bb), (z0,negB w,negB bb),
    (z,z,negB aa), (negB z,z,negB aa), (negB z,negB z,negB aa), (z,negB z,negB aa)]

def dot (x y : XYZ) : Ball :=
  fadd bias (fadd bias (fmul 40 bias x.1 y.1) (fmul 40 bias x.2.1 y.2.1))
    (fmul 40 bias x.2.2 y.2.2)

def check (v : Ball) (t : ℤ) : Bool :=
  v.2.2 && Nat.ble (((v.1 : ℤ) - bias - t).natAbs + v.2.1) 1000

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
theorem check_all : ∀ i j, check (dot (xyz i) (xyz j)) (target (order i) (order j)) = true :=
  by decide +kernel

abbrev Holds := FEnc 40 bias

theorem encA {a : ℝ} (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90) :
    Holds aa a :=
  FEnc.of_enc (by norm_num [Enc, bias, abs_le, StrictDigits] at ha ⊢; constructor <;> linarith)

theorem encB {b : ℝ} (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    Holds bb b :=
  FEnc.of_enc (by norm_num [Enc, bias, abs_le, StrictDigits] at hb ⊢; constructor <;> linarith)

theorem enc0 : Holds z0 0 := FEnc.of_enc (by norm_num [Enc,bias])
theorem enc1 : Holds z1 1 := FEnc.of_enc (by norm_num [Enc,bias])
theorem encHalf : Holds half (1/2) := FEnc.of_enc (by norm_num [Enc,bias])
theorem encNeg {x : Ball} {a : ℝ} (ha : Holds x a) : Holds (negB x) (-a) :=
  by simpa only [negB, zero_sub] using fsub_sound enc0 ha
theorem encRad {x : Ball} {a : ℝ} (ha : Holds x a) : Holds (rad x) (1-a^2) :=
  by simpa only [rad, sq] using fsub_sound enc1 (fmul_sound ha ha)
theorem encRoot {x : Ball} {a : ℝ} (ha : Holds x a) (t : ℕ) :
    Holds (root x t) (Real.sqrt (1-a^2)) :=
  fsqrt_sound (t := t) (encRad ha)
theorem encDiag {x : Ball} {a : ℝ} (ha : Holds x a) (t : ℕ) :
    Holds (diagRoot x t) (Real.sqrt ((1-a^2)/2)) :=
  by simpa only [diagRoot, mul_one_div] using fsqrt_sound (t := t) (fmul_sound (encRad ha) encHalf)

structure Row (x : XYZ) (y : Point) : Prop where
  first : Holds x.1 (y 0)
  second : Holds x.2.1 (y 1)
  third : Holds x.2.2 (y 2)

theorem rows {a b : ℝ} (ha : Holds aa a) (hb : Holds bb b) :
    ∀ i, Row (xyz i) (rings a b i) :=
  have u := encRoot ha 811091105006
  have v := encDiag hb 761217953612
  have w := encRoot hb 1076524753920
  have z := encDiag ha 573528020510
  by
    intro i
    fin_cases i
    · exact ⟨enc0, enc0, enc1⟩
    · exact ⟨enc0, enc0, encNeg enc1⟩
    · exact ⟨u, enc0, ha⟩
    · exact ⟨enc0, u, ha⟩
    · exact ⟨encNeg u, enc0, ha⟩
    · exact ⟨enc0, encNeg u, ha⟩
    · exact ⟨v, v, hb⟩
    · exact ⟨encNeg v, v, hb⟩
    · exact ⟨encNeg v, encNeg v, hb⟩
    · exact ⟨v, encNeg v, hb⟩
    · exact ⟨w, enc0, encNeg hb⟩
    · exact ⟨enc0, w, encNeg hb⟩
    · exact ⟨encNeg w, enc0, encNeg hb⟩
    · exact ⟨enc0, encNeg w, encNeg hb⟩
    · exact ⟨z, z, encNeg ha⟩
    · exact ⟨encNeg z, z, encNeg ha⟩
    · exact ⟨encNeg z, encNeg z, encNeg ha⟩
    · exact ⟨z, encNeg z, encNeg ha⟩

theorem dot_enc {x y : XYZ} {p q : Point} (hp : Row x p) (hq : Row y q) :
    Holds (dot x y) ⟪p,q⟫ :=
  have eq : ⟪p,q⟫ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  eq.symm ▸ fadd_sound (fadd_sound (fmul_sound hp.first hq.first)
    (fmul_sound hp.second hq.second)) (fmul_sound hp.third hq.third)

end Thomson18.Centers
