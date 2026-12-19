import T18.HistogramGeometry

/-! Mixed histogram certificates. A clean subtree checks only the slack.
Only multiplier leaves need to inspect the negative Gram array. -/
noncomputable section
namespace Thomson18.Histogram.Mixed
open CAP.Bernstein Crossing Crossing.Bern
open Shared (determinant)

def wide : Params := Plain.grid 24 448 330 (2^345)
def cfg (q : ℕ) : Compression := ⟨224,2^99,q,14⟩
def thin : Params := slim wide (cfg 1)

theorem pre : Pre thin := by unfold Pre; decide +kernel

def pack (d X x : ℕ) : Shared.Array :=
  ⟨24,448,330,2^345,cfg d,X,x⟩

theorem verified {q X x : ℕ} (hcap : budget wide (cfg q) = true)
    (hr : rootOk wide X = true) (he : dominates wide (cfg q) (rootX wide X) x = true) :
    (pack q X x).Verified := ⟨hr,capacity hcap,he⟩

inductive Piece where
  | clean (t : CAP.Bernstein.Tree)
  | pair (p q : ℕ)
  | branch (axis : ℕ) (l r : Piece)

/-- The second argument is deliberately unused when a whole subtree
is certified by the ordinary Bernstein predicate. -/
def pass : Piece → ℕ → ℕ → Bool :=
  Piece.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun t X _ => treeOk thin (offJ thin) t X)
    (fun p q X Y => leafOk thin p q X Y)
    (fun a _ _ l r X Y =>
      l (child thin a 0 X) (child thin a 0 Y) && r (child thin a 1 X) (child thin a 1 Y))

theorem clean_safe {X Y : ℕ} (h : Good thin X) : Safe thin X Y :=
  fun u v hu hv bad _ =>
    let ⟨f,hx,hf,_,hneg⟩ := bad
    (not_lt_of_ge (h f hx hf u v hu hv).1) (hneg rfl)

theorem sound : ∀ T X Y, pass T X Y = true → Safe thin X Y :=
  Piece.rec (motive := fun T => ∀ X Y, pass T X Y = true → Safe thin X Y)
    (fun t X _ h => clean_safe (tree_good thin pre t X h))
    (fun p q X Y h => leaf_sound thin pre p q X Y h)
    (fun a _ _ l r X Y h =>
      split_safe thin pre a X Y (l _ _ (Bool.and_eq_true_iff.mp h).1)
        (r _ _ (Bool.and_eq_true_iff.mp h).2))

/-- Pair a checked slack with the shared determinant root for its
domain, using independently chosen wide widths and scales. -/
theorem checked {r : Index} {a b c : Bool} {s q X x y : ℕ}
    (hgeom : Shared.Geometry a b c (determinant a b c) Shared.unitD)
    (hg : y = (determinant a b c).narrow)
    (hp : (pack q X x).Verified) (ht : Safe thin x y)
    (hs : 0 < s) (hi : (Code.program r a b c).agreesR wide X s = true) :
    TripleCheck r a b c :=
  Shared.paired (r:=r) (S:=pack q X x) (s:=s) hgeom hp rfl
    (show Safe thin x (determinant a b c).narrow from hg ▸ ht) hs hi

#print axioms sound
#print axioms checked
end Thomson18.Histogram.Mixed
