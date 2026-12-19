import T18.OrderedBulkLinks
import T18.OrderedBulkRelabel
import T18.OrderedTinyXorProof
import T18.FactorTinyProof
import T18.D5MiniVector
import T18.OrderedBulkTrit0
import T18.OrderedBulkTrit1
import T18.OrderedBulkTrit2
import T18.OrderedBulkTrit3
import T18.OrderedBulkTrit4
import T18.OrderedBulkTrit5
import T18.OrderedBulkDirect0
import T18.OrderedBulkDirect1
import T18.OrderedBulkDirect2

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Block225
open CAP CAP.Enum
set_option Elab.async false
set_option maxRecDepth 44000
set_option maxHeartbeats 66000000

open Queue

theorem withTrit {rs : List ℕ} (f : ℕ → ℕ → ℕ → Bool)
    (hc : ∀ X, Competitive X → Cover.Constraints X)
    (p : ∀ g x y, f g x y = true → Tiny.run costs g x y = true)
    (check : allList (Tiny.Ordinary.testUsing f input) rs = true) :
    Covers input (rs.map Tiny.Ordinary.ordinal) := by
  intro i hi _ X hx hg
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
  have he := (allList_iff (Tiny.Ordinary.testUsing f input) rs).mp check r hr
  exact Tiny.sound (B := costs) (g := key input (Tiny.Ordinary.ordinal r))
    (n := Tiny.Ordinary.fst r) (m := Tiny.Ordinary.snd r)
    nonempty certified (p _ _ _ (Bool.and_eq_true_iff.mp he).2) hx (hc X hx) hg

theorem plain (g x y : ℕ) (h : Tiny.Ordinary.Roll.plain costs g x y = true) :
    Tiny.run costs g x y = true := by
  rw [Tiny.Ordinary.Roll.plain_eq] at h
  exact h

theorem combined (g x y : ℕ)
    (h : Tiny.Ordinary.Roll.trial costs expanded g x y = true) :
    Tiny.run costs g x y = true := by
  rw [Tiny.Ordinary.Roll.trial_eq] at h
  exact Tiny.Ordinary.Xor.sound (B := costs) (V := expanded) (g := g) (n := x) (m := y)
    nonempty exactView h

noncomputable def positions := (((((Offer0.rows.map position) ++ (Offer1.rows.map position)) ++ ((Offer2.rows.map position) ++ (Trit0.rows.map Tiny.Ordinary.ordinal))) ++ (((Trit1.rows.map Tiny.Ordinary.ordinal) ++ (Trit2.rows.map Tiny.Ordinary.ordinal)) ++ ((Trit3.rows.map Tiny.Ordinary.ordinal) ++ (Trit4.rows.map Tiny.Ordinary.ordinal)))) ++ (((Trit5.rows.map Tiny.Ordinary.ordinal) ++ (Direct0.rows.map Direct.pos)) ++ ((Direct1.rows.map Direct.pos) ++ (Direct2.rows.map Direct.pos))))

theorem union (hc : ∀ X, Competitive X → Cover.Constraints X) : Covers input positions :=
  (collect (collect (collect (collect (fast (b := input) (xs := Offer0.rows) (done_all (b := input) (xs := Offer0.rows) certP00 Offer0.checked))
    (fast (b := input) (xs := Offer1.rows) (done_all (b := input) (xs := Offer1.rows) certP01 Offer1.checked)))
    (collect (fast (b := input) (xs := Offer2.rows) (done_all (b := input) (xs := Offer2.rows) certP02 Offer2.checked))
    (withTrit (rs := Trit0.rows) (Tiny.Ordinary.Roll.plain costs) hc plain Trit0.checked)))
    (collect (collect (withTrit (rs := Trit1.rows) (Tiny.Ordinary.Roll.plain costs) hc plain Trit1.checked)
    (withTrit (rs := Trit2.rows) (Tiny.Ordinary.Roll.trial costs expanded) hc combined Trit2.checked))
    (collect (withTrit (rs := Trit3.rows) (Tiny.Ordinary.Roll.trial costs expanded) hc combined Trit3.checked)
    (withTrit (rs := Trit4.rows) (Tiny.Ordinary.Roll.plain costs) hc plain Trit4.checked))))
    (collect (collect (withTrit (rs := Trit5.rows) (Tiny.Ordinary.Roll.plain costs) hc plain Trit5.checked)
    (positiveDirect (b := input) (xs := Direct0.rows) Direct0.checked))
    (collect (positiveDirect (b := input) (xs := Direct1.rows) Direct1.checked)
    (positiveDirect (b := input) (xs := Direct2.rows) Direct2.checked))))

theorem count : positions.length = 3631 := by decide +kernel
theorem marks : allMarks input positions = true := by decide +kernel

theorem complete (hc : ∀ X, Competitive X → Cover.Constraints X) : Complete input :=
  indexed (union hc) marks

theorem ready (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready [input] :=
  chunk (complete hc)

#print axioms count
#print axioms complete
#print axioms ready
end Thomson18.Whole.Factor.Permute.Vector.Block225
