import T18.D5Mini
import T18.D5Blocks
import T18.D5Repack
import T18.OrderedBase

/-! Correctness of the flattened 153-pair loop and its packed offsets.
This can be used without requiring the archival witness in a production check. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct.Mini
open CAP CAP.Enum Queue Finset FamilyArithmetic
open FactorReplay (force biasedGram G)
set_option Elab.async false
set_option maxRecDepth 2800
set_option maxHeartbeats 120000

theorem offsets {i j : Vertex} (h : i < j) :
    (gi (pairNo i j) = (i.val+19*j.val)*40 ∧ ti (pairNo i j) = (18*i.val+j.val)*19) ∧
    slot 27 both (pairNo i j) = (i.val+19*j.val)*40 + 16384*((18*i.val+j.val)*19) :=
  have ht := Nat.blt_eq.mpr (show i.val < j.val from h)
  by simpa only [addresses,if_pos ht,Bool.and_eq_true_iff,Nat.beq_eq] using
    allPairs_sound address_ok i j

theorem start_index {i j : Vertex} (h : i < j) : (Ordered.pos i j).val = pairNo i j :=
  have e := (Ordered.ends_spec (Ordered.pos i j)).2
  by simpa only [Ordered.pos_spec i j h] using e.symm

theorem reindex (p : Ordered.Pair) : Ordered.pos (Ordered.ends p).1 (Ordered.ends p).2 = p :=
  Fin.ext ((start_index (Ordered.ends_spec p).1).trans (Ordered.ends_spec p).2)

/-- A natural number sum over the upper triangle. -/
theorem index_sum (f : Nat → Nat) :
    FactorFast.addUp 153 f = Zonal.pairs (fun i j => f (Ordered.pos i j).val) :=
  calc
    _ = ∑ p : Ordered.Pair, f p.val :=
      (FactorReplay.addUp_eq _ _).trans (Fin.sum_univ_eq_sum_range f 153).symm
    _ = ∑ q ∈ (univ : Finset (Label × Label)).filter (fun q => q.1 < q.2),
           f (Ordered.pos q.1 q.2).val :=
      sum_bij' (fun p _ => Ordered.ends p) (fun q _ => Ordered.pos q.1 q.2)
        (fun p _ => mem_filter.mpr ⟨mem_univ _,(Ordered.ends_spec p).1⟩)
        (fun _ _ => mem_univ _)
        (fun p _ => reindex p)
        (fun q hq => Ordered.pos_spec _ _ (mem_filter.mp hq).2)
        (fun p _ => congrArg (fun q : Ordered.Pair => f q.val) (reindex p).symm)
    _ = _ := by rw [sum_filter,Fintype.sum_prod_type]; rfl

theorem sum_eq (f : Nat → Nat) (g : Vertex → Vertex → Nat)
    (h : ∀ i j, i < j → f (pairNo i j) = g i j) :
    FactorFast.addUp 153 f = FactorReplay.sum g :=
  calc
    _ = Zonal.pairs (fun i j => f (Ordered.pos i j).val) := index_sum f
    _ = Zonal.pairs g := sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      if hlt : i < j then by simp only [if_pos hlt,start_index hlt,h i j hlt]
      else by simp only [if_neg hlt]
    _ = _ := (FactorReplay.sum_spec g).symm

theorem read_correct (G : Nat) {i j : Vertex} (h : i < j) :
    read G (gi (pairNo i j)) = slot 40 G (i.val+19*j.val) := by
  rw [(offsets h).1.1,mul_comm] <;> rfl

theorem code_correct (T : Nat) {i j : Vertex} (h : i < j) :
    getCode T (ti (pairNo i j)) = FamilyCheck.code T i j := by
  rw [(offsets h).1.2,mul_comm]
  let x := T >>> (19 * (18*i.val+j.val))
  change slot 4 FamilyCheck.mapWord (x &&& 127) =
    slot 4 FamilyCheck.mapWord ((x &&& (mask 19)) &&& 127)
  rw [Nat.and_assoc] <;> rfl

abbrev Op := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

private theorem eval_pair (f : Op) (T H a b c d e : ℕ) (i j : Vertex) (hij : i < j) :
    let p := pairNo i j
    (frcN (getCode T (ti p)) fun k =>
      if Nat.blt k 15 then
        frcN (gi p) fun r => f k (read a r) (read b r) (read c r) (read d r) (read e r) (hint H p)
      else FactorReplay.bad) =
    (frcN (FamilyCheck.code T i j) fun k =>
      if Nat.blt k 15 then
        frcN (i.val+19*j.val) fun q => f k (slot 40 a q) (slot 40 b q) (slot 40 c q)
          (slot 40 d q) (slot 40 e q) (slot 8 H p)
      else FactorReplay.bad) := by
  simp only [force,code_correct T hij,read_correct _ hij] <;> rfl

theorem plain_eq (T H a b c d e : ℕ) (i j : Vertex) (hij : i < j) :
    plain T H a b c d e (pairNo i j) = atEdge T H a b c d e i j :=
  eval_pair (fun k x y z u v t =>
    FactorReplay.value 192 (col k) x y z u v 17179869184 t) T H a b c d e i j hij

def bill (T H a b c d e : ℕ) :=
  frcN (FactorFast.addUp 153 (plain T H a b c d e)) fun z =>
    FactorReplay.totalOK z (Nat.add (Kron.traces a b c d e) 309237645312)

theorem bill_eq (T H a b c d e : ℕ) :
    bill T H a b c d e = quoteSum T H a b c d e :=
  congrArg (fun n => frcN n fun z =>
      FactorReplay.totalOK z (Nat.add (Kron.traces a b c d e) 309237645312))
    (sum_eq (plain T H a b c d e) (atEdge T H a b c d e) (plain_eq T H a b c d e))

/-- Flattening changes neither the 192 lane tests nor their aggregate. -/
theorem matrix_eq (T H n : ℕ) : sumCheck plain T H n = matrix T H n :=
  calc
    _ = bill T H (G n 0) (G n 1) (G n 2) (G n 3) (G n 4) :=
      Kron.force_body (bill T H) (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)
    _ = quoteSum T H (G n 0) (G n 1) (G n 2) (G n 3) (G n 4) :=
      bill_eq _ _ _ _ _ _ _
    _ = _ := (Kron.force_body (quoteSum T H) (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)).symm

theorem staged {g H n : ℕ} (h : sumCheck plain (PriceMatrix.table g) H n = true) :
    Staged g :=
  let ⟨w,hw,he⟩ := Kron.exists_encoded n
  Direct.pass (g := g) (w := w) (H := H) (n := n) hw he
    ((matrix_eq (PriceMatrix.table g) H n).symm.trans h)

private theorem forced_true (p : ℕ → ℕ → ℕ → Bool) (n T H : ℕ)
    (h : (frcN n fun r => frcN T fun t => frcN H fun h => p t h r) = true) :
    p T H n = true := by simpa only [force] using h

theorem run_sound {b : Block} {x : ℕ} (h : run plain b x = true) :
    Staged (key b (pos x)) :=
  staged (g := key b (pos x)) (H := Nat.land (Nat.shiftRight x 6048) (mask 1224))
    (n := Kron.expand (Nat.land x (mask 6048)))
    (forced_true (sumCheck plain) (Kron.expand (Nat.land x (mask 6048)))
      (PriceMatrix.table (key b (pos x))) (Nat.land (Nat.shiftRight x 6048) (mask 1224)) h)

theorem from_slot {b : Block} {xs : List ℕ} (h : allList (run plain b) xs = true)
    {i : ℕ} (hi : i ∈ xs.map pos) : Staged (key b i) :=
  let ⟨x,hx,he⟩ := List.mem_map.mp hi
  he ▸ run_sound (b := b) (x := x) ((allList_iff (run plain b) xs).mp h x hx)

theorem checked {b : Block} {xs : List ℕ} (v : allList (run plain b) xs = true)
    (h : covers b xs = true) : Checked b :=
  fun i hi ht => from_slot v (covered h i hi ht)

#print axioms matrix_eq
#print axioms run_sound
#print axioms checked
end Thomson18.Whole.Factor.Direct.Mini
