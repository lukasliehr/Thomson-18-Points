import T18.LabelledTripleSound

/-! Algebraic significance of a key. The slot dot product is linked to
the actual Gram columns before any permutation argument. -/
noncomputable section
namespace Thomson18.Labelled.K
open CAP.Wsos MvPolynomial

variable {P : Params}

def affR (e : Side) (x : RP) : RP :=
  C (((e.1:ℝ) / 10^9 - 1 + ((e.2:ℝ) / 10^9 - 1)) / 2) +
  C ((((e.2:ℝ) / 10^9 - 1) - ((e.1:ℝ) / 10^9 - 1)) / 2) * x

theorem poly_aff (e : Side) (x : E P) : (affine e x).poly = affR e x.poly := by
  rw [affine,poly_sub,poly_divide _ _ (by decide), poly_add, poly_add, poly_mul, poly_dif,
    poly_nat, poly_nat, poly_nat, affR]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [mul_add, ← C_add, ← C_mul, ← mul_assoc, ← C_mul, add_sub_right_comm, ← C_sub]
  congr 2 <;> ring

def shR (d : Shape) (p : ℕ) (x : RP) :=
  ∑ a : Fin d.ns, C (sg (CAP.slot 45 p a) / 2^d.es) * tV x a.val

@[simp] theorem poly_sh (d : Shape) (p : ℕ) (x : E P) : (sh d p x).poly = shR d p x.poly :=
  by simp only [sh,poly_sum, poly_mul,poly_scaled,poly_cheb,shR]

def amp (d : Shape) (f m : ℕ) (x : RP) (r : Fin d.nc) :=
  ∑ a : Fin (d.nk-m), C (sg (Dot.vec d.nc f (idx d m a) r) / 2^d.ea) * tV x a.val

theorem poly_dot {d : Shape} (hd : Valid d) (f g a b : ℕ) :
    (dotE d.nc d.ea (Dot.vec d.nc f a) (Dot.vec d.nc g b) : E P).poly =
      ∑ r : Fin d.nc, C (sg (Dot.vec d.nc f a r) / (2:ℝ)^d.ea) *
                       C (sg (Dot.vec d.nc g b r) / (2:ℝ)^d.ea) := by
  rw [dotE,poly_quot,Dot.cast_dot d.nc hd.pos hd.le _ _ (Dot.valid_vec _ _ _) (Dot.valid_vec _ _ _),
    Finset.sum_div, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [← C_mul, div_mul_div_comm]

def betaR (d : Shape) (f g m : ℕ) (x y : RP) :=
  ∑ r : Fin d.nc, amp d f m x r * amp d g m y r

theorem poly_beta {d : Shape} (hd : Valid d) (f g m : ℕ) (x y : E P) :
    (beta d f g m x y).poly = betaR d f g m x.poly y.poly := by
  simp only [beta,poly_sum,poly_mul,poly_dot hd,poly_cheb,betaR,amp,Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def rootR (d : Shape) (f g : ℕ) (u v w x y : RP) :=
  ∑ m : Fin d.nk, betaR d f g m x y * circle u v w m.val

theorem poly_root {d : Shape} (hd : Valid d) (f g : ℕ) (u v w x y : E P) :
    (root d f g u v w x y).poly = rootR d f g u.poly v.poly w.poly x.poly y.poly :=
  by simp only [root, poly_sum, poly_mul, poly_beta hd,poly_circ,rootR]

def keyPoly (d : Shape) (k : Key) : RP :=
  let u := affR k.x (X 0)
  let v := affR k.y (X 1)
  let w := affR k.z (X 2)
  shR d k.px (X 0) + shR d k.py (X 1) + shR d k.pz (X 2) -
    2 * (rootR d k.ix k.iy u v w (X 0) (X 1) + rootR d k.jx k.jz u w v (X 0) (X 2) +
      rootR d k.ky k.kz v w u (X 1) (X 2))

def keyDet (k : Key) : RP :=
  determinant (affR k.x (X 0)) (affR k.y (X 1)) (affR k.z (X 2))

def Claim (d : Shape) (k : Key) (fl : ℕ) : Prop :=
  ∃ W : Witness, keyPoly d k = W.expand (keyDet k) ∧
    (fl:ℝ) - 2^127 ≤ 10^30 * W.tail.floor

theorem claim {hP : Fit P} {d : Shape} (hd : Valid d) {k : Key} {fl : ℕ}
    {t : Bundle} {r : Rem} (h : test hP d k fl t r = true) : Claim d k fl :=
  have h₀ := sound h
  ⟨_, by simpa only [lhs,poly_sub,poly_add,poly_mul,poly_nat,poly_sh,poly_root hd,poly_aff,
    poly_X0,poly_X1,poly_X2,Nat.cast_ofNat,map_ofNat,detP,keyPoly,keyDet] using h₀.1,h₀.2⟩

def Key.flip23 (k : Key) : Key :=
  ⟨k.y,k.x,k.z,k.py,k.px,k.pz,k.iy,k.ix,k.ky,k.kz,k.jx,k.jz⟩
def Key.flip12 (k : Key) : Key :=
  ⟨k.x,k.z,k.y,k.px,k.pz,k.py,k.jx,k.jz,k.ix,k.iy,k.kz,k.ky⟩

theorem root_swap (d : Shape) (f g : ℕ) (u v w x y : RP) :
    rootR d f g u v w x y = rootR d g f v u w y x :=
  Finset.sum_congr rfl fun _ _ => congrArg₂ (· * ·)
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (circle_comm _ _ _ _)

theorem ren_root (σ : Fin 3 → Fin 3) (d : Shape) (f g : ℕ) (u v w x y : RP) :
    ren σ (rootR d f g u v w x y) =
      rootR d f g (ren σ u) (ren σ v) (ren σ w) (ren σ x) (ren σ y) :=
  by simp only [rootR,betaR,amp,map_sum,map_mul,ren_C,map_tV,ren_circle]

theorem ren_share (σ : Fin 3 → Fin 3) (d : Shape) (p : ℕ) (x : RP) :
    ren σ (shR d p x) = shR d p (ren σ x) :=
  by simp only [shR,map_sum,map_mul,ren_C,map_tV]

theorem ren_aff (σ : Fin 3 → Fin 3) (e : Side) (x : RP) :
    ren σ (affR e x) = affR e (ren σ x) := by simp only [affR,map_add,map_mul,ren_C]

theorem key_flip23 (d : Shape) (k : Key) : keyPoly d k.flip23 = ren s01 (keyPoly d k) := by
  simp only [keyPoly,Key.flip23,map_add,map_sub,map_mul,map_ofNat,ren_root,ren_share,ren_aff,
    ren_X,s01_0,s01_1,s01_2,root_swap d k.iy k.ix]
  ring

theorem key_flip12 (d : Shape) (k : Key) : keyPoly d k.flip12 = ren s12 (keyPoly d k) := by
  simp only [keyPoly,Key.flip12,map_add,map_sub,map_mul,map_ofNat,ren_root,ren_share,ren_aff,
    ren_X,s12_0,s12_1,s12_2,root_swap d k.kz k.ky]
  ring

theorem det_flip23 (k : Key) : keyDet k.flip23 = ren s01 (keyDet k) := by
  simp only [keyDet,Key.flip23,determinant,map_add,map_sub,map_mul,map_ofNat,map_pow,map_one,ren_aff,
    ren_X,s01_0,s01_1,s01_2]
  ring

theorem det_flip12 (k : Key) : keyDet k.flip12 = ren s12 (keyDet k) := by
  simp only [keyDet,Key.flip12,determinant,map_add,map_sub,map_mul,map_ofNat,map_pow,map_one,ren_aff,
    ren_X,s12_0,s12_1,s12_2]
  ring

theorem Claim.flip23 {d : Shape} {k : Key} {fl : ℕ} (h : Claim d k fl) : Claim d k.flip23 fl :=
  let ⟨W,hW,hf⟩ := h
  ⟨witMap s01 W, by rw [key_flip23, hW,det_flip23,witMap_expand ren_tensor01], hf⟩

theorem Claim.flip12 {d : Shape} {k : Key} {fl : ℕ} (h : Claim d k fl) : Claim d k.flip12 fl :=
  let ⟨W,hW,hf⟩ := h
  ⟨witMap s12 W, by rw [key_flip12, hW,det_flip12,witMap_expand ren_tensor12], hf⟩


structure Entry where
  key : Key
  fl : ℕ

def Entry.ok (d : Shape) (e : Entry) : Prop := Claim d e.key e.fl
def Classes (d : Shape) (L : List Entry) : Prop := ∀ e ∈ L, Entry.ok d e

theorem classes_cons {d : Shape} {k : Key} {fl : ℕ} {L : List Entry}
    (h : Claim d k fl) (hs : Classes d L) : Classes d (⟨k,fl⟩ :: L) :=
  fun e he => (List.mem_cons.mp he).elim (fun hh => hh.symm ▸ h) (hs e)

theorem classes_nil (d : Shape) : Classes d [] := fun _ h => nomatch h

theorem classes_append {d : Shape} {L M : List Entry}
    (h : Classes d L) (hs : Classes d M) : Classes d (L ++ M) :=
  fun e he => (List.mem_append.mp he).elim (h e) (hs e)

def Key.reorder (k : Key) : ℕ → Key
  | 0 => k
  | 1 => k.flip12
  | 2 => k.flip23
  | 3 => k.flip12.flip23
  | 4 => k.flip23.flip12
  | _ => k.flip12.flip23.flip12

theorem Claim.reorder {d : Shape} {k : Key} {fl : ℕ} (h : Claim d k fl) :
    ∀ n, Claim d (k.reorder n) fl
  | 0 => h
  | 1 => h.flip12
  | 2 => h.flip23
  | 3 => h.flip12.flip23
  | 4 => h.flip23.flip12
  | _+5 => h.flip12.flip23.flip12

theorem Claim.weaken {d : Shape} {k : Key} {fl f : ℕ} (h : Claim d k fl) (hf : f ≤ fl) :
    Claim d k f :=
  let ⟨W,hW,hfl⟩ := h
  ⟨W,hW,(sub_le_sub (Nat.cast_le.mpr hf) le_rfl).trans hfl⟩

end Thomson18.Labelled.K
