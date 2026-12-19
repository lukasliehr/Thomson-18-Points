import T18.FamilyColumns
import T18.FamilyLink

/-! A 19-bit lane calculation checks all unordered pairs in one operation.
The output is compared against the same class mask used by the arithmetic. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyCheck.Parallel
open Queue CAP
set_option maxHeartbeats 1800000
set_option Elab.async false

def pick {α : Type} (b : Nat → Bool) (u : Nat → α) : α :=
  let hi := b 3 || b 4
  let c := b 1 || (b 2 || hi)
  let e := if c then u 2 else if b 0 then u 1 else u 0
  let t := fun k => if b 6 then u (k+5) else u k
  let n0 := if b 0 then u 4 else u 3
  let n1 := if b 0 then t 6 else t 5
  let n2 := if b 0 then t 8 else t 7
  let n3 := if b 0 then u 15 else t 9
  if b 5 then e else if hi then u 15 else
    if b 2 then (if b 1 then n3 else n2) else (if b 1 then n1 else n0)

theorem mux_bit (x a b q : ℕ) : (mux x a b).testBit q =
    if x.testBit q then a.testBit q else b.testBit q := by
  simp only [mux,Nat.xor_eq,Nat.land_eq,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit q <;> cases a.testBit q <;> cases b.testBit q <;> decide

theorem entry (X : ℕ) (u : ℕ → ℕ) (q : ℕ) :
    (circuit X u).testBit q = (u (pick (fun k => X.testBit (k+q)) id)).testBit q := by
  simp only [circuit,mux_bit,Nat.lor_eq,Nat.testBit_or,Nat.shiftRight_eq',
    Nat.testBit_shiftRight,pick,id_eq,zero_add,apply_ite u,ite_apply,apply_ite (fun x : ℕ => x.testBit q)]

theorem route_table : ∀ v : Fin 128,
    pick v.val.testBit id = slot 4 mapWord v.val := by decide +kernel

theorem pick_congr {u v : ℕ → Bool} (h : ∀ k, k < 7 → u k = v k) :
    pick u id = pick v id := by
  simp only [pick,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide)]

theorem lane (X : ℕ) (i j : Vertex) :
    (circuit X col).testBit (position i j) = (col (code X i j)).testBit (position i j) := by
  let p := 18*i.val+j.val
  let w := slot 19 X p
  have h : pick (fun k => X.testBit (k+position i j)) id = pick (w%2^7).testBit id := by
    apply pick_congr
    intro k hk
    rw [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and]
    unfold w
    rw [PriceMatrix.digit_bit _ _ _ _ (by omega),Nat.add_comm k]
    rfl
  have ht : pick (w%2^7).testBit id = slot 4 mapWord (w%2^7) :=
    route_table ⟨_,Nat.mod_lt _ (by decide)⟩
  have hc : code X i j = slot 4 mapWord (w%2^7) :=
    congrArg (slot 4 mapWord) (Nat.and_two_pow_sub_one_eq_mod w 7)
  rw [entry,h,ht,hc]

theorem all_ok {T : ℕ} (h : (triangle &&& circuit T col) = triangle)
    (i j : Vertex) (hij : i < j) : allows FamilyArithmetic.masks T i j = true := by
  have hp := allPairs_sound checked i j
  simp only [checkBits,if_pos hij,Bool.and_eq_true,Nat.beq_eq,bits_one_iff] at hp
  have he := congrArg (fun w : ℕ => w.testBit (position i j)) h
  simp only [Nat.testBit_and,hp.1,Bool.true_and,lane] at he
  have ht : code T i j < 16 := slot_lt 4 mapWord _
  have ha := (CAP.Enum.allBelow_iff _ _).mp hp.2 (code T i j) ht
  simpa only [Nat.beq_eq,bits_one_iff,he,if_true,allows] using ha

theorem fits {g : ℕ} (h : probe g = true) : InFamily FamilyArithmetic.masks g := by
  have f (x : ℕ) (g : ℕ → Bool) : frcN x g = g x := rfl
  apply admitted
  rw [probe,f,Nat.beq_eq] at h
  rw [admitGraph,f]
  unfold allPairs allV
  rw [CAP.Enum.allBelow_iff]
  intro i _
  rw [CAP.Enum.allBelow_iff]
  intro j _
  change (if vertex i < vertex j then
      allows FamilyArithmetic.masks (PriceMatrix.table g) (vertex i) (vertex j)
    else true) = true
  by_cases e : vertex i < vertex j
  · exact (if_pos e).trans (all_ok h _ _ e)
  · exact if_neg e

#print axioms fits
end Thomson18.Whole.Factor.FamilyCheck.Parallel
