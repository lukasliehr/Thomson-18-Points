import T18.DeleteBatch

/-!
Check all 18 degrees, the two totals and the common lower bound once.
In the pair loop use four-bit slots from the verified degree word.
-/

noncomputable section
open Thomson18.Queue (Vertex edge allV allPairs allV_sound allPairs_sound)
open Thomson18.Generation (sumV)
namespace Thomson18.Deletion.Trail

structure Cache where
  digits : ℕ
  eta : ℕ
  four : ℕ
  bar : ℕ

namespace Cache
variable {b : Row} {c : Cache} {i j : Vertex}

def degree (c : Cache) (i : Vertex) : ℕ :=
  Nat.land 15 (Nat.shiftRight c.digits (4*i.val))

/-- Omitting the upper limit and the common count can only request
more replies. A passing fast row suffices for the original row. -/
def test (g : Graph) (d : Vertex → ℕ) (eta four bar : ℕ) (i j : Vertex) :=
  let a := d i - 1
  let b := d j - 1
  (edge g i j && Nat.ble bar (grade a b)) &&
    (Nat.ble 5 (d i) && Nat.ble 5 (d j)) &&
    (Nat.ble (four + low a + low b) 6 && Nat.ble eta (8 + high a + high b))

def page (b : Row) (d : Vertex → ℕ) (eta four bar : ℕ) : Bool :=
  Nat.blt 6 (d b.z) && allPairs fun i j =>
    !test b.g d eta four bar i j || b.cards.any fun w =>
      (joins w.del i j && two b.g w.reply) &&
        (Nat.blt (grade (d w.alt.1) (d w.alt.2)) (grade (d i - 1) (d j - 1)) &&
          Nat.beq (Rank.common b.g w.alt.1 w.alt.2) 2)

def fields (b : Row) (c : Cache) (d : Vertex → ℕ) :=
  Nat.beq c.eta (sumV fun i => d i - 6) &&
  Nat.beq c.four (sumV fun i => (d i == 4).toNat) &&
  Nat.beq c.bar (threshold (d b.z) c.eta c.four 5) &&
  page b d c.eta c.four c.bar

def accept (b : Row) (c : Cache) :=
  (allV fun i => Nat.beq (c.degree i) (Rank.degree b.g i)) && fields b c c.degree

theorem test_ok (h : b.guard i j = true) :
    test b.g (Rank.degree b.g) (total b.g) (Deletion.fours b.g) (lower b.g 5 b.z) i j = true :=
  have ⟨candidate,pay⟩ := Bool.and_eq_true_iff.mp h
  have ⟨cost,req⟩ := Bool.and_eq_true_iff.mp candidate
  have lowOk := (Bool.and_eq_true_iff.mp cost).1
  have req' := (Bool.and_eq_true_iff.mp req).1
  have ⟨front,right⟩ := Bool.and_eq_true_iff.mp req'
  have left := (Bool.and_eq_true_iff.mp front).2
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨lowOk,Bool.and_eq_true_iff.mpr ⟨left,right⟩⟩,pay⟩

theorem page_ok (ok : page b (Rank.degree b.g) (total b.g) (Deletion.fours b.g)
    (lower b.g 5 b.z) = true) : b.exclude = true :=
  have ⟨high,all⟩ := Bool.and_eq_true_iff.mp ok
  Bool.and_eq_true_iff.mpr ⟨high,Row.pairs fun i j =>
    Bool.or_eq_true_iff.mpr <|
      if e : b.guard i j = true then
        Or.inr ((Bool.or_eq_true_iff.mp (allPairs_sound all i j)).resolve_left (by simp [test_ok e]))
      else Or.inl (by simp [e])⟩

theorem accept_ok (h : accept b c = true) : b.exclude = true :=
  have ⟨all,hf⟩ := Bool.and_eq_true_iff.mp h
  have eq : c.degree = Rank.degree b.g := funext fun i => Nat.beq_eq.mp (allV_sound all i)
  have hf' : fields b c (Rank.degree b.g) = true := (congrArg (fields b c) eq).symm.trans hf
  have ⟨counts,proof⟩ := Bool.and_eq_true_iff.mp hf'
  have ⟨sums,lim⟩ := Bool.and_eq_true_iff.mp counts
  have ⟨eta,four⟩ := Bool.and_eq_true_iff.mp sums
  have he : c.eta = total b.g := Nat.beq_eq.mp eta
  have hn : c.four = Deletion.fours b.g := Nat.beq_eq.mp four
  have hl : c.bar = lower b.g 5 b.z :=
    (Nat.beq_eq.mp lim).trans (congrArg₂ (fun e f => threshold (Rank.degree b.g b.z) e f 5) he hn)
  page_ok (by simpa only [he,hn,hl] using proof)

def batch : List Row → List Cache → Bool
  | [],[] => true
  | b::bs,c::cs => accept b c && batch bs cs
  | _,_ => false

theorem batch_ok : ∀ bs cs, batch bs cs = true → checked bs = true
  | [],_,_ => rfl
  | _::_,[],h => False.elim (Bool.false_ne_true h)
  | b::bs,c::cs,h =>
    have ok : accept b c = true ∧ batch bs cs = true := Bool.and_eq_true_iff.mp h
    Bool.and_eq_true_iff.mpr ⟨accept_ok ok.1,batch_ok bs cs ok.2⟩

#print axioms batch_ok
end Cache
end Thomson18.Deletion.Trail
