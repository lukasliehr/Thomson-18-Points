import T18.MarkedBoxRoot
import T18.MarkedBoxCode
import T18.GraphBoundsBernTransfer

/-! Bind each rounded Bernstein array to a rational circuit on the unit cube.
The data are computed by Kronecker substitution. The proof rechecks degree,
coefficient bounds, exact polynomial identity and the coefficientwise inequalities
before applying the smaller paired tree. No array prior to rounding is stored. -/
namespace Thomson18.Marked.Box12.Bind
open CAP CAP.Bernstein Thomson18.Crossing Thomson18.Crossing.Bern
noncomputable section
set_option maxHeartbeats 650000

/-- Wider slots during conversion from monomials. -/
def wide : Params := ⟨12,1024,890,0,2^915,0,1,0,1,0,1,0,1,0,1,0,1⟩

def freq (r : Tree.Cell) := Nat.div r.bias 128
def divisor (r : Tree.Cell) (a : R) := Nat.mul (freq r) a.den
def compression (r : Tree.Cell) (a : R) : Compression := ⟨r.width,r.bias,a.den,12⟩

def payload (r : Tree.Cell) (a : R) :=
  let v := a.num.unsigned (kpt wide.V (Nat.succ wide.n))
  Nat.sub (Nat.add (Nat.mul v.1 (freq r)) (Separation.Poly.bias wide)) (Nat.mul v.2 (freq r))

def tied (r : Tree.Cell) (a : R) (x : ℕ) :=
  let p := payload r a
  let d := divisor r a
  let c := compression r a
  Nat.blt 0 d && a.agreesR wide p d && rootOk wide p && budget wide c &&
    dominates wide c (rootX wide p) x

def inside (x : ℝ) := 0 ≤ x ∧ x ≤ 1
def point (x y z : ℝ) (i : ℕ) := if i = 0 then x else if i = 1 then y else z

theorem bounds {x y z : ℝ} (hx : inside x) (hy : inside y) (hz : inside z) (i : ℕ) :
    inside (point x y z i) := by
  unfold point
  split_ifs <;> assumption

theorem transfer {r : Tree.Cell} {a : R} {X : ℕ} (h : tied r a X = true)
    {x y z : ℝ} (hx : inside x) (hy : inside y) (hz : inside z)
    (s : Bool) (hw : a.val x y z ≤ 0) (hs : s = true → a.val x y z < 0) :
    Bad (Tree.base r) X (fun i => 1 - point x y z i) (point x y z) s := by
  obtain ⟨h,ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,ho⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp h
  have hp : 0 < divisor r a := Nat.blt_eq.mp hd
  have hp' : (0:ℝ) < divisor r a := by exact_mod_cast hp
  have ec := R.agreesR_sound hp he x y z
  rw [ec] at hw hs
  have hb : Bad wide (rootX wide (payload r a)) (fun i => 1 - point x y z i) (point x y z) s :=
    root_bad wide (payload r a) ho x y z x y z (by simp [wide])
      (by simp [wide]) (by simp [wide]) s (by simpa only [zero_mul] using (div_le_iff₀ hp').mp hw)
      (fun h' => by simpa only [zero_mul] using (div_lt_iff₀ hp').mp (hs h'))
  exact bad_slim (rootOk_eq wide (payload r a) ho).1 (capacity hc) ht
    (fun i => sub_nonneg.mpr (bounds hx hy hz i).2) (fun i => (bounds hx hy hz i).1) hb

theorem signed {r : Tree.Cell} {a b : R} (h : Tree.accepts r = true)
    (ha : tied r a r.X = true) (hb : tied r b r.Y = true)
    {x y z : ℝ} (hx : inside x) (hy : inside y) (hz : inside z)
    (hd : b.val x y z ≤ 0) : 0 ≤ a.val x y z :=
  let ⟨pre,pass⟩ := Bool.and_eq_true_iff.mp h
  let ⟨pre',_⟩ := Bool.and_eq_true_iff.mp pre
  let ⟨budgetOK,_⟩ := Bool.and_eq_true_iff.mp pre'
  have cap : Capacity (Tree.base r) (Tree.cfg r) := capacity budgetOK
  have safe := valid_safe _ cap.pre r.tree r.X r.Y pass
  le_of_not_gt fun hneg =>
    safe (fun i => 1 - point x y z i) (point x y z)
      (fun i => sub_nonneg.mpr (bounds hx hy hz i).2)
      (fun i => (bounds hx hy hz i).1)
      (transfer ha hx hy hz true hneg.le (fun _ => hneg))
      (transfer hb hx hy hz false hd (fun he => by contradiction))

#print axioms signed
end
end Thomson18.Marked.Box12.Bind
