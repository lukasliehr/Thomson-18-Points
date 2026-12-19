import T18.LeafResult

/-! Packed box transport, specialized to the six-bit chord indices.
The lower and upper updates affect exactly one endpoint at one coordinate. -/
namespace Thomson18.Leaf.Block
open CAP _root_.Thomson18.Tree
noncomputable section

def setCut (x j k : Nat) : Nat :=
  x % 2^(6*j) + (k + (x / 2^(6*(j+1))) * 2^6) * 2^(6*j)

theorem slot_set (x i j k : ℕ) (hv : k < 2^6) :
    slot 6 (setCut x j k) i = if i = j then k else slot 6 x i :=
  let hr := Nat.mod_lt x (Nat.two_pow_pos (6*j))
  (lt_trichotomy i j).elim
    (fun hij => (slot_add_mul_lo 6 j _ _ i hr hij).trans
      ((slot_mod 6 x j i hij).trans (if_neg hij.ne).symm))
    (Or.rec
      (fun hij => by
        subst i
        exact (slot_add_mul_hi 6 j _ _ 0 hr).trans
          ((slot_cons_zero _ _ _ hv).trans (if_pos rfl).symm))
      (fun hji => by
        obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i from hji)
        rw [if_neg hji.ne', show i = j + (a+1) by omega, setCut,
          slot_add_mul_hi 6 j _ _ (a+1) hr, slot_cons_succ 6 _ _ a hv,
          slot_div, show j+(a+1) = j+1+a by omega]))

def initial := Nat.mul 2048 (ones 12 153)
theorem initial_ok : Encodes initial full := by
  unfold Encodes
  decide +kernel

def left (x p k : ℕ) := setCut x (2*p+1) k
def right (x p k : ℕ) := setCut x (2*p) k

theorem lower {b : Box} {x : ℕ} (h : Encodes x b) (p k : ℕ) (hk : k < 2^6) :
    Encodes (left x p k) (below b p k) := by
  intro j
  by_cases hj : j.val = p
  · subst p
    simp [below,left,h j,bounds,Nat.mul_eq,Nat.add_eq,slot_set x _ _ k hk]
  · simp [below,left,h j,bounds,Nat.mul_eq,Nat.add_eq,slot_set x _ _ k hk,hj,
      show 2*j.val ≠ 2*p+1 by omega,show 2*j.val+1 ≠ 2*p+1 by omega]

theorem upper {b : Box} {x : ℕ} (h : Encodes x b) (p k : ℕ) (hk : k < 2^6) :
    Encodes (right x p k) (above b p k) := by
  intro j
  by_cases hj : j.val = p
  · subst p
    simp [above,right,h j,bounds,Nat.mul_eq,Nat.add_eq,slot_set x _ _ k hk]
  · simp [above,right,h j,bounds,Nat.mul_eq,Nat.add_eq,slot_set x _ _ k hk,hj,
      show 2*j.val+1 ≠ 2*p by omega,show 2*j.val ≠ 2*p by omega]

def audit (boxes : ℕ → ℕ) (limit : ℕ) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ => false)
    (fun _ next n t x j =>
      if Nat.beq n 1 then Nat.blt j limit && Nat.beq (boxes j) x else
        Nat.blt (cut t) 64 &&
        (next (leftSize t) (leftCode t) (left x (axis t) (cut t)) j &&
         next (Nat.sub n (leftSize t)) (rightCode t) (right x (axis t) (cut t)) (j+leftSize t)))

theorem audit_sound {boxes : ℕ → ℕ} {limit d n t x j : ℕ} {b : Box}
    {P : Nat → Box → Prop}
    (hp : ∀ i, i < limit → ∀ c, Encodes (boxes i) c → P i c)
    (h : audit boxes limit d n t x j = true) (hb : Encodes x b) :
    Leaves P d n t b j := by
  induction d generalizing n t x j b
  case zero => exact nomatch h
  case succ d ih =>
    by_cases e : Nat.beq n 1 = true
    · simp only [audit,Leaves,if_pos e,Bool.and_eq_true,Nat.blt_eq] at h ⊢
      exact hp j h.1 b ((Nat.beq_eq.mp h.2).symm ▸ hb)
    · simp only [audit,Leaves,if_neg e,Bool.and_eq_true,Nat.blt_eq] at h ⊢
      exact ⟨ih h.2.1 (lower hb _ _ h.1), ih h.2.2 (upper hb _ _ h.1)⟩

end
end Thomson18.Leaf.Block

