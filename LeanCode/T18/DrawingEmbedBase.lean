import T18.DrawingThree
import T18.GraphBoundsHigh

/- The rotation and fan arguments are adapted from the 17-site project,
   modules DrawDet, DrawPerturb, DrawSeed. -/

/-! Oriented triples and a fixed reference ray. -/
noncomputable section
namespace Thomson18.Draw

def vol (a b c : Point) :=
  a 0 * (b 1*c 2 - b 2*c 1) + a 1 * (b 2*c 0 - b 0*c 2) +
  a 2 * (b 0*c 1 - b 1*c 0)

def apex : Point := !₂[0,0,1]

theorem vol_cycle (x y z : Point) : vol x y z = vol y z x := by unfold vol; ring
theorem vol_swap (x y z : Point) : vol x y z = -vol x z y := by unfold vol; ring

theorem volume_relation (x y a b : Point) :
    vol x a b • y - vol y a b • x = vol b x y • a - vol a x y • b := by
  ext i
  fin_cases i <;> simp [vol] <;> ring

theorem pluecker (o x y a b : Point) :
    vol o x b * vol o a y - vol o a x * vol o y b - vol o a b * vol o x y = 0 := by
  unfold vol
  ring

theorem dual₁ (o x y a b : Point) :
    vol o a x * vol y a b - vol o a y * vol x a b - vol a x y * vol o a b = 0 := by
  unfold vol
  ring

theorem dual₂ (o x y a b : Point) :
    vol o y b * vol x a b - vol o x b * vol y a b - vol b x y * vol o a b = 0 := by
  unfold vol
  ring

theorem dual₃ (o x y a b : Point) :
    vol o x b * vol a x y + vol o a x * vol b x y + vol o x y * vol x a b = 0 := by
  unfold vol
  ring

theorem dual₄ (o x y a b : Point) :
    vol o y b * vol a x y + vol o a y * vol b x y + vol o x y * vol y a b = 0 := by
  unfold vol
  ring

theorem tangent_relation (o x a b c : Point) :
    vol o x a * vol x b c - vol o x b * vol x a c + vol o x c * vol x a b = 0 := by
  unfold vol
  ring

end Thomson18.Draw

end

/-! A generic auxiliary drawing of the fixed graph. The perturbation does
not alter which pairs are called contacts. -/
noncomputable section
open Filter Topology
namespace Thomson18.Draw

abbrev L := Fin 18

def offset (i : L) : Point := !₂[1,(i.val:ℝ),(i.val:ℝ)^2]
def move (Y : Configuration) (t : ℝ) (i : L) := Y i + t • offset i

theorem offset_pair {i j : L} (h : i ≠ j) : vol apex (offset i) (offset j) ≠ 0 := by
  simp [vol,apex,offset]
  exact sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne h.symm))

theorem offset_triple {i j k : L} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    vol (offset i) (offset j) (offset k) ≠ 0 := by
  simp [vol,offset]
  exact
    have ne {x y : L} (h : x ≠ y) : (y.val:ℝ) - x.val ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne h.symm))
    (by
      convert! mul_ne_zero (mul_ne_zero (ne hij) (ne hik)) (ne hjk) using 1
      ring)

theorem lift_ne (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c+t*f t ≠ 0 := by
  by_cases e : c = 0
  · exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and h).mono
      (fun t ht => by rw [e,zero_add]; exact mul_ne_zero ht.1.ne' ht.2)
  · exact ((show ContinuousAt (fun t => c+t*f t) 0 by fun_prop).eventually_ne
      (by simpa using e)).filter_mono nhdsWithin_le_nhds

theorem expand_vol (x y z a b c : Point) (t : ℝ) :
    vol (x+t•a) (y+t•b) (z+t•c) =
    vol x y z + t*((vol a y z + vol x b z + vol x y c) +
      t*((vol a b z + vol a y c + vol x b c) + t*vol a b c)) := by
  simp [vol]
  ring

theorem generic_pair (Y : Configuration) {i j : L} (h : i ≠ j) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), vol apex (move Y t i) (move Y t j) ≠ 0 := by
  have e (t : ℝ) : vol apex (move Y t i) (move Y t j) =
      vol apex (Y i) (Y j) + t*((vol apex (offset i) (Y j) + vol apex (Y i) (offset j)) +
        t*vol apex (offset i) (offset j)) := by
    simp [move,vol]
    ring
  simp only [e]
  exact lift_ne _ (by fun_prop) (lift_ne _ continuous_const (Eventually.of_forall (fun _ => offset_pair h)))

theorem generic_triple (Y : Configuration) {i j k : L} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), vol (move Y t i) (move Y t j) (move Y t k) ≠ 0 := by
  simp only [move, expand_vol]
  exact lift_ne _ (by fun_prop)
    (lift_ne _ (by fun_prop) (lift_ne _ continuous_const (Eventually.of_forall (fun _ =>
      offset_triple hij hik hjk))))

def Apart (x y z w : Point) : Prop :=
  ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 < a+b+c+d →
    a • x + b • y + c • z + d • w ≠ 0


theorem normalize {x y z w : Point} (h : ∀ r ∈ Set.Icc (0 : Fin 4 → ℝ) 1,
    (r 0 + r 1 + r 2 + r 3 ≠ 1) ∨ r 0 • x + r 1 • y + r 2 • z + r 3 • w ≠ 0) :
    Apart x y z w := by
  intro a b c d ha hb hc hd hp e
  let v : Fin 4 → ℝ := ![a,b,c,d]
  exact
    let T := a+b+c+d
    let r : Fin 4 → ℝ := fun i => T⁻¹ * v i
    have hr : r ∈ Set.Icc (0 : Fin 4 → ℝ) 1 :=
      ⟨fun i => by fin_cases i <;> simp [r,v,T] <;> positivity,
       fun i => (inv_mul_le_iff₀ hp).mpr
         (by fin_cases i <;> simp [v] <;> linarith)⟩
    (h r hr).elim
      (fun h' => h' (by
        change T⁻¹*a + T⁻¹*b + T⁻¹*c + T⁻¹*d = 1
        rw [← mul_add,← mul_add,← mul_add,inv_mul_cancel₀ hp.ne']))
      (fun h' => h' (by
        change (T⁻¹*a) • x + (T⁻¹*b) • y + (T⁻¹*c) • z + (T⁻¹*d) • w = 0
        simp only [mul_smul, ← smul_add, e, smul_zero]))

theorem apart_open {x y z w : ℝ → Point} (hx : Continuous x) (hy : Continuous y)
    (hz : Continuous z) (hw : Continuous w) (h : Apart (x 0) (y 0) (z 0) (w 0)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Apart (x t) (y t) (z t) (w t) := by
  let U : Set (ℝ × (Fin 4 → ℝ)) := {p |
    p.2 0 + p.2 1 + p.2 2 + p.2 3 ≠ 1 ∨
    p.2 0 • x p.1 + p.2 1 • y p.1 + p.2 2 • z p.1 + p.2 3 • w p.1 ≠ 0}
  have hopen : IsOpen U :=
    (isOpen_ne_fun (f := fun p : ℝ × (Fin 4 → ℝ) => p.2 0 + p.2 1 + p.2 2 + p.2 3)
      (by fun_prop) (continuous_const (y := 1))).union
    (isOpen_ne_fun (f := fun p : ℝ × (Fin 4 → ℝ) =>
      p.2 0 • x p.1 + p.2 1 • y p.1 + p.2 2 • z p.1 + p.2 3 • w p.1)
      (by fun_prop) (continuous_const (y := 0)))
  have he : ({0} : Set ℝ) ×ˢ Set.Icc (0 : Fin 4 → ℝ) 1 ⊆ U := by
    rintro ⟨t,r⟩ ⟨(ht : t = 0),hr⟩
    exact
      have hr₀ : ∀ i, 0 ≤ r i := hr.1
      have h' : (r 0+r 1+r 2+r 3 ≠ 1) ∨ _ :=
        or_iff_not_imp_left.mpr fun hn =>
          h _ _ _ _ (hr₀ 0) (hr₀ 1) (hr₀ 2) (hr₀ 3) (by rw [not_ne_iff.mp hn]; norm_num)
      ht.symm ▸ h'
  exact
    let ⟨u,v,hu,_,h₀,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hopen he
    (show ∀ᶠ t in 𝓝 (0:ℝ), Apart (x t) (y t) (z t) (w t) from
      Filter.Eventually.mono (p := fun t => t ∈ u) (hu.mem_nhds (h₀ (Set.mem_singleton 0)))
        (fun t ht => normalize fun r hr => hsub (show (t,r) ∈ u ×ˢ v from ⟨ht,hv hr⟩))).filter_mono
        nhdsWithin_le_nhds

end Thomson18.Draw

end

open Thomson18.Drawing Thomson18.DrawingCounts Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Thomson18.Draw

variable {Y : Configuration} {i j k l : L}

def Two (Y : Configuration) (i j k l : L) : Prop :=
  Adj Y i j ∧ Adj Y k l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

def Three (Y : Configuration) (i j k l : L) : Prop :=
  Adj Y i j ∧ Adj Y i k ∧ Adj Y j k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l

/-- An auxiliary realization with a generic apex. Incidence is always that
of the original threshold graph. -/
structure Seed (Y : Configuration) where
  Z : Configuration
  pair : ∀ i j, i ≠ j → vol apex (Z i) (Z j) ≠ 0
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → vol (Z i) (Z j) (Z k) ≠ 0
  two : ∀ i j k l, Two Y i j k l → Apart (Z i) (Z j) (-Z k) (-Z l)
  three : ∀ i j k l, Three Y i j k l → Apart (Z i) (Z j) (Z k) (-Z l)
  keeps : ∀ i j k, 0 < vol (Y i) (Y j) (Y k) → 0 < vol (Z i) (Z j) (Z k)

theorem adj_ne (h : Adj Y i j) : i ≠ j := (mem_neighbors.mp h).1.symm
theorem adj_bound (h : Adj Y i j) : 0.37 ≤ ⟪Y i,Y j⟫ := (mem_neighbors.mp h).2
theorem back (h : Adj Y i j) : Adj Y j i :=
  mem_neighbors.mpr ⟨adj_ne h, (adj_bound h).trans_eq (real_inner_comm (Y j) (Y i))⟩

theorem flat_pair {x y : Point} (hx : ‖x‖ = 1) (hxy : 0.37 ≤ ⟪x,y⟫)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a • x + b • y = 0) : a+b = 0 := by
  have he' := congrArg (fun v : Point => ⟪x,v⟫) he
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,inner_zero_right] at he'
  linarith [mul_le_mul_of_nonneg_left hxy hb]

theorem two_apart (hy : Admissible Y) (hs : Crossing.Scene Y)
    (h : Two Y i j k l) : Apart (Y i) (Y j) (-Y k) (-Y l) := by
  intro a b c d ha hb hc hd hpos he
  have e : a • Y i + b • Y j = c • Y k + d • Y l := by
    simpa only [smul_neg,← sub_eq_add_neg,sub_sub,sub_eq_zero] using he
  exact
    let ⟨h₁,h₂,hik,hil,hjk,hjl⟩ := h
    have hp : 0 < a+b :=
      lt_of_not_ge fun z =>
        have ha' : a = 0 := by linarith
        have hb' : b = 0 := by linarith
        have hf := flat_pair (hy.2 k) (adj_bound h₂) hc hd
          (by rw [← e,ha',hb',zero_smul,zero_smul,zero_add])
        by linarith
    have hq : 0 < c+d :=
      lt_of_not_ge fun z =>
        have hc' : c = 0 := by linarith
        have hd' : d = 0 := by linarith
        hp.ne' (flat_pair (hy.2 i) (adj_bound h₁) ha hb
          (by rw [e,hc',hd',zero_smul,zero_smul,zero_add]))
    Crossing.uncross hs.avoid (adj_ne h₁) (adj_ne h₂) hik hil hjk hjl
      ((show (0.35:ℝ) ≤ 0.37 by norm_num).trans (adj_bound h₁)) (adj_bound h₂)
      ha hb hc hd hp hq e

theorem three_apart (hy : Admissible Y) (hs : Crossing.Scene Y)
    (h : Three Y i j k l) : Apart (Y i) (Y j) (Y k) (-Y l) := by
  intro a b c d ha hb hc hd hpos he
  have e : a • Y i + b • Y j + c • Y k = d • Y l := by
    simpa only [smul_neg,← sub_eq_add_neg,sub_eq_zero] using he
  exact
    let ⟨h₁,h₂,h₃,hil,hjl,hkl⟩ := h
    have hp : 0 < d ∨ 0 < a+b+c :=
      or_iff_not_imp_left.mpr fun hn => by linarith
    have lo : (0.35:ℝ) ≤ 0.37 := by norm_num
    Crossing.no_cone (hy.2 l) (hy.2 i) (hy.2 j) (hy.2 k) hd ha hb hc hp
      (hs.cap _ _ hil.symm) (hs.cap _ _ hjl.symm) (hs.cap _ _ hkl.symm)
      (lo.trans (adj_bound h₁)) (lo.trans (adj_bound h₂)) (lo.trans (adj_bound h₃)) e.symm

theorem move_cont (Y : Configuration) (i : L) : Continuous (fun t => move Y t i) := by
  unfold move
  fun_prop
@[simp] theorem move_zero (Y : Configuration) (i : L) : move Y 0 i = Y i := by simp [move]

theorem perturbed (hs : Crossing.Scene Y) :
    Nonempty (Seed Y) := by
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → vol apex (move Y t i) (move Y t j) ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun ne => generic_pair Y ne
  exact
    have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        vol (move Y t i) (move Y t j) (move Y t k) ≠ 0 :=
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
        eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c =>
          generic_triple Y a b c
    have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k l, Two Y i j k l →
        Apart (move Y t i) (move Y t j) (-move Y t k) (-move Y t l) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
        eventually_all.mpr fun l => eventually_all.mpr fun h =>
          apart_open (move_cont Y i) (move_cont Y j) (move_cont Y k).neg (move_cont Y l).neg
            (by simpa using two_apart hs.admissible hs h)
    have h4 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k l, Three Y i j k l →
        Apart (move Y t i) (move Y t j) (move Y t k) (-move Y t l) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
        eventually_all.mpr fun l => eventually_all.mpr fun h =>
          apart_open (move_cont Y i) (move_cont Y j) (move_cont Y k) (move_cont Y l).neg
            (by simpa using three_apart hs.admissible hs h)
    have h5 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k, 0 < vol (Y i) (Y j) (Y k) →
        0 < vol (move Y t i) (move Y t j) (move Y t k) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
        eventually_all.mpr fun h =>
          (show ∀ᶠ t in 𝓝 (0:ℝ), 0 < vol (move Y t i) (move Y t j) (move Y t k) from
            (isOpen_lt continuous_const
              (show Continuous (fun t => vol (move Y t i) (move Y t j) (move Y t k))
                by unfold vol move; fun_prop)).mem_nhds (by simpa using h)).filter_mono
              nhdsWithin_le_nhds
    let ⟨t,e,f,g,h,k⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists
    ⟨⟨move Y t,e,f,g,h,k⟩⟩

end Thomson18.Draw

end
