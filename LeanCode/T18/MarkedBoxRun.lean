import T18.MarkedBoxCompact

/-! A compact root needs only one of three tests. The Gram projection
bound can rule out the entire box. A positive Bernstein hull needs no
guard. Otherwise check the paired tree using arrays generated on demand. -/
namespace Thomson18.Marked.Box12.Run
open CAP.Bernstein Thomson18.Crossing
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

def upper (p : Patch) : ℤ := p.lo + p.width

def possible (p q s : Patch) : Bool := decide (
  (0 ≤ p.lo + q.lo → (p.lo + q.lo)^2 ≤ 2000*(1000+upper s)) ∧
  (upper p + upper q ≤ 0 → (upper p + upper q)^2 ≤ 2000*(1000+upper s)))

theorem projection {u v w : ℝ} (hw : Interval w) (hd : 0 ≤ det u v w) :
    (u+v)^2 ≤ 2*(1+w) := by
  have h₁ : 0 < 1-w := by linarith only [hw.2]
  have h₂ := mul_nonneg (show 0 ≤ 1+w by linarith only [hw.1]) (sq_nonneg (u-v))
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ h₁
  unfold det at hd
  linear_combination 2*hd + h₂

theorem bounds (p : Patch) {x : ℝ} (hx : Bind.inside x) :
    (p.lo:ℝ) ≤ 1000*p.coord x ∧ 1000*p.coord x ≤ (upper p:ℝ) := by
  have h := mul_nonneg (show (0:ℝ) ≤ p.width from Nat.cast_nonneg _) hx.1
  have h' := mul_le_of_le_one_right (show (0:ℝ) ≤ p.width from Nat.cast_nonneg _) hx.2
  rw [Patch.coord,upper,Int.cast_add,Int.cast_natCast]
  constructor <;> linarith only [h,h']

theorem feasible {p q s : Patch} {x y z : ℝ}
    (hx : Bind.inside x) (hy : Bind.inside y) (hz : Bind.inside z)
    (hw : Interval (s.coord z)) (hd : 0 ≤ det (p.coord x) (q.coord y) (s.coord z)) :
    possible p q s = true := by
  let v := 1000*p.coord x + 1000*q.coord y
  have hl : ((p.lo+q.lo:ℤ):ℝ) ≤ v :=
    by rw [Int.cast_add]; exact add_le_add (bounds p hx).1 (bounds q hy).1
  have hr : v ≤ ((upper p+upper q:ℤ):ℝ) :=
    by rw [Int.cast_add]; exact add_le_add (bounds p hx).2 (bounds q hy).2
  have hs : v^2 ≤ 2000*(1000+(upper s:ℝ)) := by
    unfold v
    linear_combination 1000000 * projection hw hd + 2000 * (bounds s hz).2
  refine decide_eq_true ⟨?_,?_⟩
  · intro h
    have h0 : (0:ℝ) ≤ ((p.lo+q.lo:ℤ):ℝ) := by exact_mod_cast h
    exact_mod_cast (pow_le_pow_left₀ h0 hl 2).trans hs
  · intro h
    have h0 : ((upper p+upper q:ℤ):ℝ) ≤ 0 := by exact_mod_cast h
    have he := pow_le_pow_left₀ (neg_nonneg.mpr h0) (neg_le_neg hr) 2
    rw [neg_sq,neg_sq] at he
    exact_mod_cast he.trans hs

def plain (X d : ℕ) (p q s : Patch) (a : R) :=
  a.agreesR Cache.P (Cache.part a) a.den &&
    Merge.check Cache.P X (Cache.part a) (Cache.joined X d a)
      (stretch d a.den) (stretch a.den d) &&
    CAP.Bernstein.check (Cache.rect p q s) (Cache.joined X d a) .leaf

theorem span {p : Patch} (hp : Cache.patchOK p) {x : ℝ} (hx : Bind.inside x) :
    ((Cache.base p:ℝ)-((1000:ℕ):ℝ))/((1000:ℕ):ℝ) ≤ p.coord x ∧
    p.coord x ≤ ((Cache.base p:ℝ)+p.width-((1000:ℕ):ℝ))/((1000:ℕ):ℝ) := by
  have h := mul_nonneg (show (0:ℝ) ≤ p.width from Nat.cast_nonneg _) hx.1
  have h' := mul_le_of_le_one_right (show (0:ℝ) ≤ p.width from Nat.cast_nonneg _) hx.2
  have e := Cache.rect_coord hp x
  norm_num only [Nat.cast_ofNat] at e ⊢
  constructor <;> linarith only [e,h,h']

theorem plain_sound {X d : ℕ} {p q s : Patch} {a : R}
    (hd : 0 < d) (hp : Cache.patchOK p) (hq : Cache.patchOK q) (hs : Cache.patchOK s)
    (h : plain X d p q s a = true) {x y z : ℝ}
    (hx : Bind.inside x) (hy : Bind.inside y) (hz : Bind.inside z) :
    0 ≤ pEval Cache.P X (p.coord x) (q.coord y) (s.coord z) / d +
      a.val (p.coord x) (q.coord y) (s.coord z) := by
  simp only [plain,Bool.and_eq_true] at h
  obtain ⟨⟨hr,hm⟩,ho⟩ := h
  rw [R.agreesR_sound a.pos hr,← R.stretch_val hd a.pos,← Merge.sound hm]
  apply div_nonneg _ (by positivity)
  exact (CAP.Bernstein.check_sound _ _ _ ho _ _ _ (span hp hx).1 (span hp hx).2
    (span hq hy).1 (span hq hy).2 (span hs hz).1 (span hs hz).2).1

def check (D : Endpoint) (X d : ℕ) (p q s : Patch) (g : Option Compact.Proposal) : Bool :=
  if possible p q s then
    match g with
    | none => plain X d p q s (Cache.correction D p q s)
    | some t => Compact.test D X d p q s t
  else true

theorem lower {r : Fin 19} {X d : ℕ} {p q s : Patch} {g : Option Compact.Proposal}
    (hd : 0 < d) (hM : ∀ u v w, Code.Mixed r u v w = pEval Cache.P X u v w / d)
    (hp : Cache.patchOK p) (hq : Cache.patchOK q) (hs : Cache.patchOK s)
    (h : check (endpoint r) X d p q s g = true)
    {x y z : ℝ} (hx : Bind.inside x) (hy : Bind.inside y) (hz : Bind.inside z)
    (hw : Interval (s.coord z)) (hdet : 0 ≤ det (p.coord x) (q.coord y) (s.coord z)) :
    0 ≤ minor r (p.coord x) (q.coord y) (s.coord z) (p.sample x) (q.sample y) (s.sample z) := by
  rw [check.eq_def,if_pos (feasible hx hy hz hw hdet)] at h
  cases g with
  | none =>
    rw [← Cache.sum_val hp hq hs,hM]
    have he : plain X d p q s (Cache.correction (endpoint r) p q s) = true := h
    exact plain_sound hd hp hq hs he hx hy hz
  | some t =>
    let c := Compact.generate (endpoint r) X d p q s t
    have he : Compact.test (endpoint r) X d p q s t = true := h
    have ok : Tree.accepts c = true ∧ Layer.checked (endpoint r) X d p q s c = true :=
      Bool.and_eq_true_iff.mp he
    have ht := Bool.and_eq_true_iff.mp ok.2
    exact Cache.lower_bound hd hM hp hq hs ok.1 ht.1 ht.2 hx hy hz hdet

theorem ordinary {r : Fin 19} {X d : ℕ} {p : Fin 9 → Patch} {g : Fin 9 → Patch.Tests}
    {m : Model} {c : Fin 9 → Fin 9 → Fin 9 → Option Compact.Proposal}
    (hd : 0 < d)
    (hM : ∀ u v w, Code.Mixed r u v w = pEval Cache.P X u v w / d)
    (h : Cover.grid p) (hp : ∀ i, Cache.patchOK (p i))
    (hm : m.test (endpoint r) = true)
    (ht : ∀ i, Patch.signs m (p i) (g i) = true)
    (ha : ∀ i j k, k ≤ j → j ≤ i →
      check (endpoint r) X d (p i) (p j) (p k) (c i j k) = true) :
    Cover.EndpointTest r := by
  intro u v w eu ev ew hdet huv hvw
  obtain ⟨i,hi⟩ := Cover.select h eu
  obtain ⟨j,hj⟩ := Cover.select h ev
  obtain ⟨k,hk⟩ := Cover.select h ew
  have hkj := Cover.mono hj hk hvw
  have hji := Cover.mono hi hj huv
  obtain ⟨x,hx,ex⟩ := Cover.coord h eu hi
  obtain ⟨y,hy,ey⟩ := Cover.coord h ev hj
  obtain ⟨z,hz,ez⟩ := Cover.coord h ew hk
  have h₁ := Patch.valid hm (ht i) hx.1 hx.2
  have h₂ := Patch.valid hm (ht j) hy.1 hy.2
  have h₃ := Patch.valid hm (ht k) hz.1 hz.2
  have h₄ := lower hd hM (hp i) (hp j) (hp k) (ha i j k hkj hji) hx hy hz
  rw [ex] at h₁
  rw [ey] at h₂
  rw [ez] at h₃
  rw [ex,ey,ez] at h₄
  exact (h₄ ew hdet).trans (minor_le eu ev ew hdet h₁ h₂ h₃)

#print axioms ordinary
end
end Thomson18.Marked.Box12.Run
