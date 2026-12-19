import T18.MarkedRapid

/-! Horner evaluation of each certified univariate table in one coordinate.
A polynomial here has only one denominator. Neither this denominator nor
the numerator needs to be recomputed at every internal rational addition. -/
namespace Thomson18.Marked.Box12.Horner
open Thomson18.Crossing Thomson18.Crossing.Separation.Poly CAP.Bernstein
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 25000

def chain (f : ℕ → Expr) (v : Expr) : ℕ → Expr → Expr :=
  Nat.rec (motive := fun _ => Expr → Expr)
    (fun a => a) (fun j prev a => prev (f j + v*a))

theorem chain_val (f : ℕ → Expr) (v : Expr) (n : ℕ) (x y z : ℝ) (a : Expr) :
    (chain f v n a).value x y z =
      a.value x y z * (v.value x y z)^n +
        ∑ j ∈ Finset.range n, (f j).value x y z * (v.value x y z)^j := by
  induction n generalizing a with
  | zero => simp [chain]
  | succ n ih =>
    rw [show chain f v (n+1) a = chain f v n (f n + v*a) from rfl,ih,
      Expr.v_add,Expr.v_mul,Finset.sum_range_succ,pow_succ]
    ring

def axis (p : Uni.ProofData) (i : Fin 3) :=
  let f := fun j => Expr.lit (CAP.slot p.w p.data j) + -(Expr.lit (2^(p.w-1)))
  let u := chain f (.var i) p.n (f p.n)
  R.divide ⟨u,1,Nat.one_pos⟩ p.d

theorem axis_val (p : Uni.ProofData) (hd : 0 < p.d) (i : Fin 3) (x y z : ℝ) :
    (axis p i).val x y z = (p.poly (R.onevar i)).val x y z := by
  simp only [axis,R.val_div _ _ hd,Uni.poly_val _ hd,R.val_var]
  simp only [R.val,chain_val,Expr.v_lit,Expr.v_add,Expr.v_neg,Expr.v_var,
    Nat.cast_one,div_one,CAP.UniPos.pEvalG,CAP.UniPos.coefZG,Finset.sum_range_succ,
    Uni.ProofData.cfg,Int.cast_add,Int.cast_neg,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,
    Nat.cast_pow,Nat.cast_ofNat,sub_eq_add_neg,add_comm]

def correction (m : Model) (a b c : Rapid.Wire) :=
  let u := R.onevar 0
  let v := R.onevar 1
  let w := R.onevar 2
  let d := axis a.d 0
  let e := axis b.d 1
  let f := axis c.d 2
  let g := axis m.f 0
  let h := axis m.f 1
  let i := axis m.f 2
  axis a.t 0 + axis b.t 1 + axis c.t 2 -
    (Rapid.crossTerm u v w d e g h + Rapid.crossTerm u w v d f g i + Rapid.crossTerm v w u e f h i)

theorem matched_pos {D : Endpoint} {p : Patch} {w : Rapid.Wire}
    (h : Rapid.matched D p w = true) : 0 < w.t.d ∧ 0 < w.d.d := by
  simp only [Rapid.matched,Bool.and_eq_true,Nat.blt_eq] at h
  exact h.1.1

theorem correction_eq {D : Endpoint} {m : Model}
    {p q s : Patch} {a b c : Rapid.Wire} (hm : m.test D = true)
    (ha : Rapid.matched D p a = true) (hb : Rapid.matched D q b = true)
    (hc : Rapid.matched D s c = true) (x y z : ℝ) :
    (correction m a b c).val x y z = (Rapid.correction m a b c).val x y z := by
  simp only [Model.test,Bool.and_eq_true,Nat.blt_eq] at hm
  simp only [correction,Rapid.correction,Rapid.crossTerm,R.val_add,R.val_sub,R.val_mul,
    axis_val _ (matched_pos ha).1,axis_val _ (matched_pos ha).2,
    axis_val _ (matched_pos hb).1,axis_val _ (matched_pos hb).2,
    axis_val _ (matched_pos hc).1,axis_val _ (matched_pos hc).2,axis_val _ hm.1.1.1]

def test (X d : ℕ) (m : Model) (p : Fin 9 → Patch) (w : Fin 9 → Rapid.Wire)
    (l : Family.Plans) (v : Family.Triple) : Bool :=
  let i := v.1
  let j := v.2.1
  let k := v.2.2
  if Run.possible (p i) (p j) (p k) then
    Rapid.core X d (p i) (p j) (p k) (correction m (w i) (w j) (w k)) (Family.plan l i j k)
  else true

theorem finish {r : Fin 19} {X d : ℕ} {p : Fin 9 → Patch} {g : Fin 9 → Patch.Tests}
    {m : Model} {l : Family.Plans} {w : Fin 9 → Rapid.Wire}
    (hd : 0 < d)
    (hM : ∀ u v w, Code.Mixed r u v w = pEval Cache.P X u v w / d)
    (h : Cover.grid p) (hp : ∀ i, Cache.patchOK (p i))
    (hm : m.test (endpoint r) = true)
    (ht : ∀ i, Patch.signs m (p i) (g i) = true)
    (hw : ∀ i, Rapid.matched (endpoint r) (p i) (w i) = true)
    (ha : Family.triples.all (test X d m p w l) = true) :
    Cover.EndpointTest r := by
  intro u v t eu ev et hdet huv hvt
  obtain ⟨i,hi⟩ := Cover.select h eu
  obtain ⟨j,hj⟩ := Cover.select h ev
  obtain ⟨k,hk⟩ := Cover.select h et
  have hkj := Cover.mono hj hk hvt
  have hji := Cover.mono hi hj huv
  obtain ⟨x,hx,ex⟩ := Cover.coord h eu hi
  obtain ⟨y,hy,ey⟩ := Cover.coord h ev hj
  obtain ⟨z,hz,ez⟩ := Cover.coord h et hk
  have h₁ := Patch.valid hm (ht i) hx.1 hx.2
  have h₂ := Patch.valid hm (ht j) hy.1 hy.2
  have h₃ := Patch.valid hm (ht k) hz.1 hz.2
  have hc := List.all_eq_true.mp ha (i,j,k) (Family.listed hkj hji)
  have dt : 0 ≤ det ((p i).coord x) ((p j).coord y) ((p k).coord z) := by
    rw [ex,ey,ez]; exact hdet
  have ee : Interval ((p k).coord z) := by rw [ez]; exact et
  change (if Run.possible (p i) (p j) (p k) then
    Rapid.core X d (p i) (p j) (p k) (correction m (w i) (w j) (w k)) (Family.plan l i j k)
    else true) = true at hc
  rw [if_pos (Run.feasible hx hy hz ee dt)] at hc
  have hv := Rapid.core_sound hd (hp i) (hp j) (hp k) hc hx hy hz dt
  rw [correction_eq hm (hw i) (hw j) (hw k),← hM,
    Rapid.correction_val hm (hp i) (hp j) (hp k) (hw i) (hw j) (hw k)] at hv
  rw [ex] at h₁
  rw [ey] at h₂
  rw [ez] at h₃
  rw [ex,ey,ez] at hv
  exact hv.trans (minor_le eu ev et hdet h₁ h₂ h₃)

#print axioms finish
end
end Thomson18.Marked.Box12.Horner
