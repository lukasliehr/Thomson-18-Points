import T18.HistogramOctant

/-! For the two mixed contact patterns, sort the pair of coordinates
that have the same product domain, then propagate their order. -/
noncomputable section
namespace Thomson18.Histogram.Order
open CAP.Bernstein Crossing Crossing.Bern
open Mixed (thin side Failure sector)

def square (a b i j : ℕ) := next (next unit a i) b j

def Within (k a b X Y i j : ℕ) :=
  SafeOn k (square a b i j) (sector X a b i j) (sector Y a b i j)

structure Three (k a b X Y : ℕ) : Prop where
  h00 : Within k a b X Y 0 0
  h10 : Within k a b X Y 1 0
  h11 : Within k a b X Y 1 1

theorem Three.branch {k a b X Y : ℕ} (h : Three k a b X Y)
    {x y : ℝ} (hxy : x ≤ y) :
    Within k a b X Y (side (1-x) x) (side (1-y) y) :=
  if hx : 1-x ≤ x then
    have hy : 1-y ≤ y := by linarith
    by simpa only [side,hx,hy,if_true] using h.h00
  else if hy : 1-y ≤ y then
    by simpa only [side,if_neg hx,hy,if_true] using h.h10
  else by simpa only [side,if_neg hx,if_neg hy] using h.h11

theorem Three.start {k a b X Y : ℕ} (h : Three k a b X Y) (hab : a < b) (hb : b ≤ 2)
    (hord : ∀ x, sorted k x → x a ≤ x b) :
    SafeOn k unit X Y :=
  fun x hs u v hr hu hv hX hY =>
    let h₀ : Failure X Y u v := ⟨hu,hv,hX,hY⟩
    let ⟨_,_,h₁,r₁,p₁⟩ := down h₀ hr a (hab.le.trans hb)
    let ⟨_,_,h₂,r₂,_⟩ := down h₁ r₁ b hb
    let c := p₁ b hab.ne'
    have he (i : ℕ) : u i = 1-x i ∧ v i = x i := by
      have h' := hr i
      simp only [unit,Axis.valid,Axis.value,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,zero_add] at h'
      exact ⟨by linarith only [h'.1,h'.2],h'.2⟩
    have hit := h.branch (hord x hs)
    by
      have hF := h₂
      have hR := r₂
      rw [c.1,c.2,(he a).1,(he a).2,(he b).1,(he b).2] at hF hR
      exact hit x hs _ _ hR hF.hu hF.hv hF.slack hF.det

theorem Three.single_safe {X Y : ℕ} (h : Three 1 0 1 X Y) :
    SafeOn 1 unit X Y :=
  h.start (by decide) (by decide) (fun _ hs => hs.1 (by decide))

theorem Three.double_safe {X Y : ℕ} (h : Three 2 1 2 X Y) :
    SafeOn 2 unit X Y :=
  h.start (by decide) (by decide) (fun _ hs => hs.2 (by decide))

#print axioms Three.single_safe
#print axioms Three.double_safe
end Thomson18.Histogram.Order
