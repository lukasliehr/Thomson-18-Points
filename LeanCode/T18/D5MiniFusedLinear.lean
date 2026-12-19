import T18.D5MiniFused
import Mathlib.Tactic.Ring

/-! A single trace residue and a class-specific constant term. The
coefficient identity is over the entire packed integer, so the minimum
comparison continues to check the identical 192 slots. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct.Mini.Fused
open CAP CAP.Enum Queue FamilyArithmetic
open FactorReplay (S6 bad)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 125000

private theorem forceOnce {α : Type} (x : ℕ) (f : ℕ → α) : frcN x f = f x := rfl

private theorem baseline : allBelow (fun k => Nat.ble (corr k) (initial k)) 15 = true := by
  decide +kernel

private theorem subtract (X Y P Q A B : ℕ) (h : Y ≤ X) (e : A + (Y+Q) = B + (X+P)) :
    Nat.sub (Nat.add (Nat.sub X Y) P) Q = Nat.sub A B := by
  simp only [Nat.sub_eq,Nat.add_eq]
  omega

private theorem linear (s : ℕ) (C : ℕ → ℕ) (a b c d e : ℕ)
    (h : Nat.mul 17179869184 (S6 (C 1) (C 2) (C 3) (C 4) (C 5) 0) ≤
      Nat.add (Nat.mul 27381885734412615680 s) (Nat.mul 1073741824 (C 0))) :
    Nat.sub
      (Nat.add
        (Nat.sub (Nat.add (Nat.mul 27381885734412615680 s) (Nat.mul 1073741824 (C 0)))
          (Nat.mul 17179869184 (S6 (C 1) (C 2) (C 3) (C 4) (C 5) 0)))
        (Nat.add (Nat.add (Nat.mul a (C 1)) (Nat.mul b (C 2)))
          (Nat.add (Nat.add (Nat.mul c (C 3)) (Nat.mul d (C 4))) (Nat.mul e (C 5)))))
      (Nat.mul (Nat.mul 268435456 (Nat.add (Nat.add (Nat.add a b) (Nat.add c d)) e)) s) =
    Nat.sub
      (Nat.add (Nat.add (Nat.mul 31993571752840003584 s) (Nat.mul 1073741824 (C 0)))
        (S6 (Nat.mul a (C 1)) (Nat.mul b (C 2)) (Nat.mul c (C 3))
          (Nat.mul d (C 4)) (Nat.mul e (C 5)) (Nat.mul 17179869184 (C 6))))
      (Nat.add (Nat.mul 17179869184 (S6 (C 1) (C 2) (C 3) (C 4) (C 5) (C 6)))
        (Nat.mul (Nat.mul 268435456 (S6 a b c d e 17179869184)) s)) := by
  apply subtract _ _ _ _ _ _ h
  simp only [S6,Nat.add_eq,Nat.mul_eq]
  ring

theorem fast_eq {k : ℕ} (hk : k < 15) (a b c d e : ℕ) :
    fast k a b c d e = FactorReplay.combine 192 (col k) a b c d e 17179869184 :=
  have h : corr k ≤ initial k := Nat.ble_eq.mp
    ((allBelow_iff (fun i => Nat.ble (corr i) (initial i)) 15).mp baseline k hk)
  by
    unfold fast const initial corr FactorReplay.combine
    exact linear unitWord (col k) a b c d e h

private theorem sample (w h : ℕ) :
    Nat.land (Nat.shiftRight w (Nat.mul 64 h)) 18446744073709551615 = slot 64 w h := rfl

theorem reduced_eq (w h : ℕ) : reduced w h = FactorReplay.bound 192 w h 0 := by
  simp only [reduced,FactorReplay.bound,forceOnce,Bool.cond_eq_ite,sample,flags,
    unitWord,Nat.sub_eq,Nat.sub_zero]

private theorem compare_base (p : Bool) (u z : ℕ) (f g A B : ℕ → ℕ)
    (hf : p = true → ∀ r, f r = g r) (hA : ∀ w, A w = B w) :
    cond p (frcN u fun r => frcN (f r) A) z =
    (if p then frcN u fun r => B (g r) else z) := by
  rw [Bool.cond_eq_ite]
  by_cases h : p = true
  · simp only [if_pos h,forceOnce,hf h,hA]
  · simp only [if_neg h]

private theorem compare_price (k a b c d e u h : ℕ) :
    cond (Nat.blt k 15)
      (frcN u fun r =>
        frcN (fast k (read a r) (read b r) (read c r) (read d r) (read e r)) fun w =>
        reduced w h) bad =
    (if Nat.blt k 15 then
       frcN u fun r => FactorReplay.bound 192
         (FactorReplay.combine 192 (col k) (read a r) (read b r) (read c r)
          (read d r) (read e r) 17179869184) h 0
     else bad) :=
  compare_base (Nat.blt k 15) u bad
    (fun r => fast k (read a r) (read b r) (read c r) (read d r) (read e r))
    (fun r => FactorReplay.combine 192 (col k) (read a r) (read b r) (read c r)
      (read d r) (read e r) 17179869184)
    (fun w => reduced w h) (fun w => FactorReplay.bound 192 w h 0)
    (fun hk r => fast_eq (k := k) (Nat.blt_eq.mp hk)
      (read a r) (read b r) (read c r) (read d r) (read e r))
    (fun w => reduced_eq w h)

theorem step_eq (T H a b c d e p : ℕ) :
    step T H a b c d e (gi p) (ti p) (Nat.mul 8 p) = Positive.price T H a b c d e p :=
  by
    unfold step Positive.price
    apply congrArg (frcN (getCode T (ti p)))
    exact funext fun k => compare_price k a b c d e (gi p) (hint H p)

theorem table_eq (T H a b c d e : ℕ) :
    table T H a b c d e = FactorFast.addUp 153 (Positive.price T H a b c d e) :=
  by
    unfold table
    exact congrArg (FactorFast.addUp 153) (funext (step_eq T H a b c d e))

#print axioms fast_eq
#print axioms table_eq
end Thomson18.Whole.Factor.Direct.Mini.Fused
