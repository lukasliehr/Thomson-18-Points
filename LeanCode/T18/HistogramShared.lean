import T18.HistogramPlain

/-! Separate the common negative-determinant data from the nine slack arrays.
The two wide roots may have different scales, width, data bits and bias.
Only the compressed representations have to agree on a grid. -/
noncomputable section
namespace Thomson18.Histogram.Shared
open CAP.Bernstein Crossing

structure Array where
  degree : ℕ
  width : ℕ
  bits : ℕ
  bias : ℕ
  compression : Bern.Compression
  power : ℕ
  narrow : ℕ

namespace Array

def wide (A : Array) := Plain.grid A.degree A.width A.bits A.bias
def thin (A : Array) := Bern.slim A.wide A.compression

structure Verified (A : Array) : Prop where
  valid : rootOk A.wide A.power = true
  space : Bern.Capacity A.wide A.compression
  down : Bern.dominates A.wide A.compression (rootX A.wide A.power) A.narrow = true

def args (x y z : ℝ) (a : ℕ) := if a = 0 then x else if a = 1 then y else z

theorem witness {A : Array} (h : A.Verified) (x y z : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (s : Bool) (h₁ : pEval A.wide A.power x y z ≤ 0)
    (h₂ : s = true → pEval A.wide A.power x y z < 0) :
    Bern.Bad A.thin A.narrow (fun a => 1-args x y z a) (args x y z) s :=
  let hv : ∀ a, 0 ≤ args x y z a := fun a => by
    unfold args
    split_ifs <;> first | exact hx.1 | exact hy.1 | exact hz.1
  let hu : ∀ a, 0 ≤ 1-args x y z a := fun a =>
    sub_nonneg.mpr (by unfold args; split_ifs <;> first | exact hx.2 | exact hy.2 | exact hz.2)
  let hpre := (rootOk_eq _ _ h.valid).1
  Bern.bad_slim hpre h.space h.down hu hv
    (Bern.root_bad _ _ h.valid x y z x y z
      (by simp [wide,Plain.grid]) (by simp [wide,Plain.grid]) (by simp [wide,Plain.grid])
      s h₁ h₂)

end Array

/-- A determinant proof uses only the three product domains. In particular the
same term is available for all nine trials and all slack denominators. -/
structure Geometry (a b c : Bool) (D : Array) (d : ℕ) : Prop where
  table : D.Verified
  cone : Bern.ConeOK D.wide D.power d (Code.span a) (Code.span b) (Code.span c)

theorem compare {S D : Array} (hs : S.Verified) (hg : D.Verified)
    (he : D.thin = S.thin) (hsafe : Bern.Safe S.thin S.narrow D.narrow)
    (x y z : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (hdet : pEval D.wide D.power x y z ≤ 0) : 0 ≤ pEval S.wide S.power x y z :=
  let neg : Bern.Bad S.thin D.narrow (fun a => 1-Array.args x y z a)
      (Array.args x y z) false :=
    he ▸ Array.witness hg x y z hx hy hz false hdet (fun e => by contradiction)
  let hv : ∀ a, 0 ≤ Array.args x y z a := fun a => by
    unfold Array.args
    split_ifs <;> first | exact hx.1 | exact hy.1 | exact hz.1
  let hu : ∀ a, 0 ≤ 1-Array.args x y z a := fun a =>
    sub_nonneg.mpr (by unfold Array.args; split_ifs <;> first | exact hx.2 | exact hy.2 | exact hz.2)
  le_of_not_gt fun h =>
    hsafe _ _ hu hv (Array.witness hs x y z hx hy hz true h.le (fun _ => h)) neg

theorem certified {r : Index} {a b c : Bool} {S D : Array} {s d : ℕ}
    (hg : Geometry a b c D d) (hs : S.Verified)
    (he : D.thin = S.thin) (hsafe : Bern.Safe S.thin S.narrow D.narrow)
    (hp : 0 < s) (h : (Code.program r a b c).agreesR S.wide S.power s = true) :
    TripleCheck r a b c :=
  fun x hx y hy z hz hv =>
    let ⟨hc,wx,wy,wz,ha⟩ := hg.cone
    let ⟨hx',ex⟩ := Bern.Span.param wx (Code.span_in hx)
    let ⟨hy',ey⟩ := Bern.Span.param wy (Code.span_in hy)
    let ⟨hz',ez⟩ := Bern.Span.param wz (Code.span_in hz)
    have hdet := Bern.negDet_le hc ha
      (x := (Code.span a).coord x) (y := (Code.span b).coord y)
      (z := (Code.span c).coord z) (by rw [ex,ey,ez]; exact hv)
    have h₀ := div_nonneg (compare hs hg.table he hsafe _ _ _ hx' hy' hz' hdet)
      (Nat.cast_nonneg (α := ℝ) s)
    have h₁ := h₀.trans_eq (R.agreesR_sound hp h _ _ _).symm
    sub_nonneg.mp (by simpa only [Code.program_val,ex,ey,ez] using h₁)

#print axioms certified
end Thomson18.Histogram.Shared
