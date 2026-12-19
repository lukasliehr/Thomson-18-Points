import T18.DrawingEmbedBase

/- The rotation and fan arguments are adapted from the 17-site project,
   modules DrawSigns, DrawVolumes, DrawPred, DrawOrder. -/

/-! Boolean consequences of the alternating determinant identities. The
orientation of an edge is recorded from its first endpoint to its second. -/
noncomputable section
namespace Thomson18.Draw

def pos (x : ℝ) : Bool := decide (0 < x)
theorem pos_yes {x : ℝ} : pos x = true ↔ 0 < x := decide_eq_true_iff
theorem pos_no {x : ℝ} : pos x = false ↔ x ≤ 0 := by simp [pos]
theorem pos_neg {x : ℝ} (hx : x ≠ 0) : pos (-x) = !(pos x) := by
  rcases lt_or_gt_of_ne hx with h|h
  · simp [pos,h.not_gt, neg_pos.mpr h]
  · simp [pos,h,not_lt.mpr (neg_nonpos.mpr h.le)]

theorem pos_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    pos (x*y) = (pos x == pos y) := by
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with k|k
  · simp [pos,h.not_gt,k.not_gt,mul_pos_of_neg_of_neg h k]
  · simp [pos,h.not_gt,k,(mul_neg_of_neg_of_pos h k).not_gt]
  · simp [pos,h,k.not_gt,(mul_neg_of_pos_of_neg h k).not_gt]
  · simp [pos,h,k,mul_pos h k]

def mixed (a b c : Bool) := !((a==b) && (b==c))
theorem balance {x y z : ℝ} (hx : x ≠ 0) (_hy : y ≠ 0) (_hz : z ≠ 0)
    (he : x+y+z = 0) : mixed (pos x) (pos y) (pos z) := by
  simp only [mixed,pos,Bool.not_eq_true',Bool.and_eq_false_iff]
  grind

def before (a b c : Bool) := if a=b then c else !a
def sign (a : Bool) : ℤ := if a then 1 else -1
def tick (a : Bool) : ℤ := if a then 1 else 0
def corner (v d s : Bool) : ℤ := tick d - tick (before v d s)
def cone (d a b r : Bool) : ℤ := if (a=d ∧ b=d ∧ r=d) then sign d else 0
def spoke (v a c y : Bool) : ℤ := if (a=v ∧ c≠v ∧ y≠v) then -(sign v) else 0

theorem turntable : ∀ a b c d e f : Bool,
    mixed (a==e) (!(b==f)) (c==d) →
    ((before a b d → before b c e → before a c f) ∧
      (f → ((before a b d ∧ before b c e) ∨ (before b c e ∧ before c a (!f)) ∨
        (before c a (!f) ∧ before a b d)) → d ∧ e)) := by decide +kernel

theorem reverse_table : ∀ a b c : Bool, before a b c = !(before b a (!c)) := by
  decide +kernel
theorem cone_reverse : ∀ d a b r : Bool, cone (!d) (!b) (!a) (!r) = -cone d a b r := by
  decide +kernel
theorem spoke_reverse : ∀ v a c y : Bool, spoke (!v) c a (!y) = -spoke v a c y := by
  decide +kernel
theorem incident : ∀ v d c s : Bool,
    corner v d s - cone d c v (!s) = 0 - spoke v d c s := by decide +kernel

/- For four distinct endpoints, the fan count changes by the difference of
the two spoke counts, unless the two original arcs have a positive intersection. -/
set_option maxHeartbeats 3000000 in
theorem winding_table : ∀ d v a b c f r s x y : Bool,
    mixed (a==f) (!(b==c)) (!(d==v)) →
    mixed (b==s) (!(f==r)) (!(x==d)) →
    mixed (c==r) (!(a==s)) (!(y==d)) →
    mixed (a==x) (b==y) (v==r) →
    mixed (c==x) (f==y) (v==s) →
    ¬(r ≠ s ∧ r = y ∧ s = x) →
    cone d a b r - cone d c f s = spoke v (!b) (!f) x - spoke v a c y := by
  decide +kernel
end Thomson18.Draw

end

/-! Convert the signed determinant identities into exact Boolean tests. -/
noncomputable section
namespace Thomson18.Draw

theorem mix_minus {a b c d e f : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h : a*b-c*d-e*f = 0) :
    mixed (pos a == pos b) (!(pos c == pos d)) (!(pos e == pos f)) := by
  have hm := balance (mul_ne_zero ha hb) (neg_ne_zero.mpr (mul_ne_zero hc hd))
    (neg_ne_zero.mpr (mul_ne_zero he hf)) (by linarith)
  simpa only [pos_neg (mul_ne_zero hc hd),pos_neg (mul_ne_zero he hf),pos_mul ha hb,
    pos_mul hc hd,pos_mul he hf] using hm

theorem mix_mid {a b c d e f : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h : a*b-c*d+e*f = 0) :
    mixed (pos a == pos b) (!(pos c == pos d)) (pos e == pos f) := by
  have hm := balance (mul_ne_zero ha hb) (neg_ne_zero.mpr (mul_ne_zero hc hd))
    (mul_ne_zero he hf) (by linarith)
  simpa only [pos_neg (mul_ne_zero hc hd),pos_mul ha hb,pos_mul hc hd,pos_mul he hf] using hm

theorem mix_plus {a b c d e f : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h : a*b+c*d+e*f = 0) :
    mixed (pos a == pos b) (pos c == pos d) (pos e == pos f) := by
  have hm := balance (mul_ne_zero ha hb) (mul_ne_zero hc hd) (mul_ne_zero he hf) h
  simpa only [pos_mul ha hb,pos_mul hc hd,pos_mul he hf] using hm

theorem guard_winding (o x y a b : Point)
    (hD : vol o a b ≠ 0) (hV : vol o x y ≠ 0)
    (hA : vol o x b ≠ 0) (hB : vol o a x ≠ 0)
    (hC : vol o y b ≠ 0) (hF : vol o a y ≠ 0)
    (hR : vol x a b ≠ 0) (hS : vol y a b ≠ 0)
    (hX : vol a x y ≠ 0) (hY : vol b x y ≠ 0)
    (h : ¬(pos (vol x a b) ≠ pos (vol y a b) ∧
      pos (vol x a b) = pos (vol b x y) ∧ pos (vol y a b) = pos (vol a x y))) :
    cone (pos (vol o a b)) (pos (vol o x b)) (pos (vol o a x)) (pos (vol x a b)) -
      cone (pos (vol o a b)) (pos (vol o y b)) (pos (vol o a y)) (pos (vol y a b)) =
    spoke (pos (vol o x y)) (!(pos (vol o a x))) (!(pos (vol o a y))) (pos (vol a x y)) -
      spoke (pos (vol o x y)) (pos (vol o x b)) (pos (vol o y b)) (pos (vol b x y)) :=
  winding_table _ _ _ _ _ _ _ _ _ _
    (mix_minus hA hF hB hC hD hV (pluecker o x y a b))
    (mix_minus hB hS hF hR hX hD (dual₁ o x y a b))
    (mix_minus hC hR hA hS hY hD (dual₂ o x y a b))
    (mix_plus hA hX hB hY hV hR (dual₃ o x y a b))
    (mix_plus hC hX hF hY hV hS (dual₄ o x y a b))
    h

end Thomson18.Draw

end

namespace Thomson18.Draw
variable {n : ℕ}

def prv (i : Fin n) : Fin n := ⟨if i.val = 0 then n - 1 else i.val-1,by split <;> omega⟩
def nxt (i : Fin n) : Fin n := ⟨if i.val+1 = n then 0 else i.val+1,by split <;> omega⟩

def predPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := prv
  invFun := nxt
  left_inv i := by
    apply Fin.ext
    simp only [prv,nxt]
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    simp only [prv,nxt]
    by_cases h : i.val+1 = n <;> simp [h] <;> omega

theorem meet_lower (x y : Fin n) (h : y ≤ x) : ∃ k : ℕ, prv^[k] x = y := by
  induction e : x.val generalizing x with
  | zero => exact ⟨0, by simp; omega⟩
  | succ i ih =>
    by_cases he : x=y
    · exact ⟨0,he⟩
    · exact
        let ⟨n,hn⟩ := ih (prv x) (by simp only [prv,Fin.le_def]; split <;> omega)
          (by simp only [prv]; split <;> omega)
        ⟨n+1,by rw [Function.iterate_succ_apply]; exact hn⟩

theorem meet_all (x y : Fin n) : ∃ k : ℕ, prv^[k] x = y := by
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt x.isLt⟩
  exact
    let ⟨k,hk⟩ := meet_lower x z (Nat.zero_le _)
    let ⟨m,hm⟩ := meet_lower (prv z) y (by simp only [prv,z,Fin.le_def,if_true]; omega)
    ⟨m+1+k, by rw [Function.iterate_add_apply,hk,Function.iterate_succ_apply,hm]⟩

theorem turn_delta (x z : Fin n) :
    (if prv x < z then (1:ℤ) else 0) - (if x < z then (1:ℤ) else 0) =
      (if x=z then (1:ℤ) else 0) - (if x.val=0 then (1:ℤ) else 0) := by
  simp only [prv,Fin.lt_def,Fin.ext_iff]
  split_ifs <;> omega

theorem between (a x : Fin n) (ha : a ≠ x) (hne : prv x ≠ a) :
    (a < prv x ∧ prv x < x) ∨ (prv x < x ∧ x < a) ∨ (x < a ∧ a < prv x) := by
  have h₀ : (prv x).val ≠ a.val := fun h => hne (Fin.ext h)
  simp only [prv,Fin.lt_def] at h₀ ⊢
  split_ifs at h₀ ⊢ <;> omega
end Thomson18.Draw

/-! Cyclic order of rays, cut at the reference direction. -/
noncomputable section
open Thomson18.Drawing Thomson18.DrawingCounts
open scoped Classical
namespace Thomson18.Draw

abbrev Ray (Y : Configuration) (i : L) := ↥(neighbors Y i)

namespace Seed
variable {Y : Configuration} (s : Seed Y) {i j k l : L}

def side (i j : L) := pos (vol apex (s.Z i) (s.Z j))
def orient (i j k : L) := pos (vol (s.Z i) (s.Z j) (s.Z k))
def prior (i j k : L) := before (s.side i j) (s.side i k) (s.orient i j k)

theorem side_swap (h : i ≠ j) : s.side j i = !(s.side i j) := by
  rw [side,side,vol_swap,pos_neg (s.pair _ _ h)]

theorem rotate (i j k : L) : s.orient i j k = s.orient j k i :=
  congrArg pos (vol_cycle _ _ _)

theorem orient_swap (hi : i ≠ j) (hk : i ≠ k) (h : j ≠ k) :
    s.orient i k j = !(s.orient i j k) := by
  rw [orient,orient,vol_swap,pos_neg (s.triple _ _ _ hi hk h)]

theorem prior_swap (hi : i ≠ j) (hk : i ≠ k) (h : j ≠ k) :
    s.prior i j k = !(s.prior i k j) := by
  rw [prior,prior,s.orient_swap hi hk h,reverse_table]

theorem prior_self (i j : L) : s.prior i j j = false := by
  have hz := vol_swap (s.Z i) (s.Z j) (s.Z j)
  simp [prior,before,orient,pos,show vol (s.Z i) (s.Z j) (s.Z j) = 0 by linarith]

theorem position (hi : i ≠ j) (hk : i ≠ k) (hl : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (s.prior i j k → s.prior i k l → s.prior i j l) ∧
    (s.orient i j l →
      ((s.prior i j k ∧ s.prior i k l) ∨ (s.prior i k l ∧ s.prior i l j) ∨
       (s.prior i l j ∧ s.prior i j k)) →
        s.orient i j k ∧ s.orient i k l) := by
  have h := turntable _ _ _ _ _ _ (mix_mid (s.pair _ _ hi)
    (s.triple _ _ _ hk hl hkl) (s.pair _ _ hk) (s.triple _ _ _ hi hl hjl)
    (s.pair _ _ hl) (s.triple _ _ _ hi hk hjk)
    (tangent_relation apex (s.Z i) (s.Z j) (s.Z k) (s.Z l)))
  simp only [prior,s.orient_swap hi hl hjl]
  exact h

def earlier (i : L) (a b : Ray Y i) : Prop := s.prior i a b

theorem flip {a b : Ray Y i} (e : a ≠ b) :
    s.earlier i a b ↔ ¬s.earlier i b a := by
  have h := s.prior_swap (adj_ne a.property) (adj_ne b.property) (fun h => e (Subtype.ext h))
  simp [earlier,h]

theorem order (i : L) : IsStrictTotalOrder (Ray Y i) (s.earlier i) := by
  refine { trichotomous := ?_, irrefl := ?_, trans := ?_ }
  · exact fun a b e f => Classical.byContradiction fun h => e ((s.flip h).mpr f)
  · exact fun a => by simp [earlier,s.prior_self]
  · intro a b c hab hbc
    exact
      have ne {d e : Ray Y i} (h : s.earlier i d e) : d.val ≠ e.val :=
        fun eq => (by simpa [earlier,eq,s.prior_self] using h)
      have hc : a.val ≠ c.val := fun eq =>
        (s.flip (a := a) (b := b) (fun h => ne hab (congrArg Subtype.val h))).mp hab
          (by rw [Subtype.ext eq]; exact hbc)
      (s.position (adj_ne a.property) (adj_ne b.property)
        (adj_ne c.property) (ne hab) hc (ne hbc)).1 hab hbc

theorem mk_index (α : Type) [Fintype α] (r : α → α → Prop) [IsStrictTotalOrder α r] :
    ∃ e : α ≃ Fin (Fintype.card α), ∀ a b, e a < e b ↔ r a b := by
  let _ := linearOrderOfSTO r
  exact ⟨(Fintype.orderIsoFinOfCardEq α rfl).toEquiv.symm,
    fun _ _ => (Fintype.orderIsoFinOfCardEq α rfl).symm.lt_iff_lt⟩

theorem rank_exists (i : L) : ∃ e : Ray Y i ≃ Fin (Fintype.card (Ray Y i)),
    ∀ a b, e a < e b ↔ s.earlier i a b :=
  letI := s.order i
  mk_index _ (s.earlier i)

def index (i : L) : Ray Y i ≃ Fin (Fintype.card (Ray Y i)) := (s.rank_exists i).choose

theorem index_lt {a b : Ray Y i} :
    s.index i a < s.index i b ↔ s.prior i a b := (s.rank_exists i).choose_spec a b

end Seed
end Thomson18.Draw

end
