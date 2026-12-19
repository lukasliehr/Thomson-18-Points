import T18.GlobalWhole

/-! C08 staged row coverage. The number of Bernstein rows may vary
independently on each pair, always covering the complete chord interval. -/
noncomputable section
namespace Thomson18.Whole.Factor
open Queue Zonal
open scoped Classical

inductive Stage where
  | short | middle | full
  deriving DecidableEq

def Stage.count : Stage → ℕ
  | .short => 4
  | .middle => 8
  | .full => 16

def Stage.step : Stage → ℕ
  | .short => 4
  | .middle => 2
  | .full => 1

theorem Stage.spec (u : Stage) : 0 < u.count ∧ 0 < u.step ∧ u.step * u.count = 16 := by
  cases u <;> decide

def coarse (g : ℕ) (i j : Label) (u : Stage) (s : ℕ) : ℤ :=
  knot 5 g i j (u.step * s)

def CoarseRows (g : ℕ) (i j : Label) (u : Stage) (z : Fin 5 → ℤ) (m : ℤ) : Prop :=
  ∀ s, s < u.count → ∀ r : Index 5,
    let a := coarse g i j u s
    let b := coarse g i j u (s+1)
    m ≤ score z (prices 5 a b r) (constant 5 a b r)

def Staged (g : ℕ) : Prop :=
  ∃ w : ℕ, w < capacity 5 ∧
    ∃ m : Label → Label → ℤ, accept (total (decode 5 w) m) ∧
    ∀ i j, i < j → ∃ u : Stage, CoarseRows g i j u (products (decode 5 w) i j) (m i j)

theorem coarse_table {g : ℕ} {i j : Label} (hij : i < j) {X : Configuration}
    (hx : Admissible X) (hd : Geometric X) (hg : Realizes X g)
    {z : Fin 5 → ℤ} {m : ℤ} {u : Stage} (h : CoarseRows g i j u z m) :
    ∃ (p : Index 5 → Fin 5 → ℤ) (q : Index 5 → ℤ),
      Nonempty (Table degree ‖X i-X j‖ p q) ∧ ∀ k, m ≤ score z (p k) (q k) :=
  let ⟨hl,hu⟩ := contains hx hd hg 5 i j hij
  let f := coarse g i j u
  let hl' : (f 0:ℝ) ≤ unit 5 * ‖X i-X j‖ := by simpa only [f,coarse,mul_zero] using hl
  let hu' : unit 5 * ‖X i-X j‖ ≤ (f u.count:ℝ) := by
    simpa only [f,coarse,u.spec.2.2] using hu
  let ⟨s,_,hs,h1,h2⟩ := Ordered.D6.locate f _ 0 hl' u.spec.1 hu'
  let ⟨_,_,hxx,hyy,hxy,hr⟩ := Ordered.D6.barycentric h1 h2
  let hls : 0 < f s := knot_pos _ _ _ _
    ((Nat.mul_le_mul_left _ hs.le).trans_eq u.spec.2.2)
  let hrs : 0 < f (s+1) := knot_pos _ _ _ _
    ((Nat.mul_le_mul_left _ hs).trans_eq u.spec.2.2)
  ⟨_,_,make_table (Or.inl rfl) hls hrs hxx hyy hxy hr,h s hs⟩

theorem Staged.sound {g : ℕ} (h : Staged g)
    {X : Configuration} (hx : Admissible X) (hd : Geometric X) (hg : Realizes X g) :
    U < energy X :=
  let ⟨w,_,m,ha,hs⟩ := h
  let F := decode 5 w
  let ht := fun i j hij =>
    let ⟨_,hr⟩ := hs i j hij
    coarse_table hij hx hd hg hr
  let p := fun i j => if e : i < j then Classical.choose (ht i j e) else 0
  let q := fun i j => if e : i < j then Classical.choose (Classical.choose_spec (ht i j e)) else 0
  have ht' : ∀ i j, i < j → Nonempty (Table degree ‖X i-X j‖ (p i j) (q i j)) ∧
      ∀ k, m i j ≤ score (products F i j) (p i j k) (q i j k) :=
    fun i j hij => by
      simp only [p,q,dif_pos hij]
      exact Classical.choose_spec (Classical.choose_spec (ht i j hij))
  V05 degree F m p q hx (fun i j e => Classical.choice (ht' i j e).1)
    (fun i j e => (ht' i j e).2) ha

theorem staged_of_certificate {g : ℕ} (h : Certificate 5 g) : Staged g :=
  let ⟨w,hw,ha⟩ := h
  ⟨w,hw,_,ha,fun i j _ => ⟨.full, fun s hs r => by
    simpa only [coarse,Stage.step,one_mul,rowScore] using
      minimum_le g (decode 5 w) i j (⟨s,hs⟩,r)⟩⟩

def StagedChecks : Prop :=
  ∀ b ∈ census, b ∉ blocks0 → ∀ i, i < b.n → tag b i = 10 → Staged (key b i)

theorem staged_checks (h : StagedChecks) (dom : DomainConditions) : FactorChecks census 5 :=
  fun b hb i hi ht =>
    if h₀ : b ∈ blocks0 then Zonal.Lanes.Batch.block0_routes dom b h₀ i hi ht
    else fun X hx hg => hx.2.2.not_gt ((h b hb h₀ i hi ht).sound hx.1 (dom X hx) hg)

#print axioms staged_checks
end Thomson18.Whole.Factor

