import T18.D5Kernel
import T18.FamilyArithmeticKronScore
import T18.FamilyLink

/-! Transfer the packed minimum to the actual pair of endpoints, without a
separate column mask or price witness per graph. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct
open CAP CAP.Enum Queue FamilyArithmetic Zonal
open FactorReplay (force G)
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 72000

def cost (T H n : ℕ) :=
  atEdge T H (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)

def pay (T H n : ℕ) (i j : Label) : ℤ :=
  (cost T H n i j : ℤ) - FactorReplay.priceOffset

theorem packVec (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (a b c d e h : ℕ) :
    F a b c d e 17179869184 h =
      let v := Kron.vec a b c d e
      F (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) h := rfl

theorem scalar (k a b c d e h : ℕ) :
    FactorReplay.value 192 (col k) a b c d e 17179869184 h =
      FactorReplay.contribution 192 (col k) (Kron.vec a b c d e) h :=
  packVec (FactorReplay.value 192 (col k)) a b c d e h

theorem wrap (k p a b c d e h : ℕ) :
    (if Nat.blt k 15 then
      frcN p fun q => FactorReplay.value 192 (col k)
        (slot 40 a q) (slot 40 b q) (slot 40 c q) (slot 40 d q) (slot 40 e q)
        17179869184 h
    else FactorReplay.bad) =
    (if k < 15 then
      FactorReplay.contribution 192 (col k)
        (Kron.vec (slot 40 a p) (slot 40 b p) (slot 40 c p) (slot 40 d p) (slot 40 e p)) h
    else FactorReplay.bad) :=
  if_congr (Iff.of_eq Nat.blt_eq) ((force p
    (fun q => FactorReplay.value 192 (col k)
      (slot 40 a q) (slot 40 b q) (slot 40 c q) (slot 40 d q) (slot 40 e q) 17179869184 h)).trans
      (scalar k _ _ _ _ _ h)) rfl

theorem atEdge_eq (T H : ℕ) (f : Fin 6 → ℕ) (i j : Label) :
    atEdge T H (f 0) (f 1) (f 2) (f 3) (f 4) i j =
      if FamilyCheck.code T i j < 15 then
        FactorReplay.contribution 192 (col (FamilyCheck.code T i j))
          (Kron.vect fun k => slot 40 (f k) (i.val+19*j.val)) (slot 8 H (pairNo i j))
      else FactorReplay.bad := by
  unfold atEdge
  rw [force]
  exact wrap (FamilyCheck.code T i j) (Nat.add i.val (Nat.mul 19 j.val))
    (f 0) (f 1) (f 2) (f 3) (f 4) (slot 8 H (pairNo i j))

theorem price_eq (T H n : ℕ) (i j : Label) :
    cost T H n i j =
      if FamilyCheck.code T i j < 15 then
        FactorReplay.contribution 192 (col (FamilyCheck.code T i j))
          (Kron.vect (Kron.atPair n i j)) (slot 8 H (pairNo i j))
      else FactorReplay.bad :=
  atEdge_eq T H (G n) i j

theorem rows {w H n g : ℕ} (he : Kron.encoded w n = true)
    (i j : Label) (h : cost (PriceMatrix.table g) H n i j < FactorReplay.bad) :
    CoarseRows g i j .full (products (decode 5 w) i j) (pay (PriceMatrix.table g) H n i j) := by
  have hc : FamilyCheck.code (PriceMatrix.table g) i j < 15 := by
    by_contra hn
    rw [price_eq, if_neg hn] at h
    exact lt_irrefl _ h
  have e : cost (PriceMatrix.table g) H n i j =
      amount (FamilyCheck.code (PriceMatrix.table g) i j) (products (decode 5 w) i j)
        (slot 8 H (pairNo i j)) := by
    rw [price_eq, if_pos hc, Kron.vect_spec he]
    rfl
  have ht : test (FamilyCheck.code (PriceMatrix.table g) i j)
      (products (decode 5 w) i j) (pay (PriceMatrix.table g) H n i j)
      (slot 8 H (pairNo i j)) = true := by
    rw [test_eq, ← e]
    exact Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr h,decide_eq_true le_rfl⟩
  have hrows := test_sound hc (Kron.wide_spec he i j) ht
  intro s hs r
  have hz := hrows s hs r
  simpa only [coarse, Stage.step, one_mul, knot, FamilyCheck.endpoints_of hc,
    scale, if_true, familyKnot] using hz

theorem evaluated (T H n : ℕ) :
    matrix T H n = FactorReplay.totalOK (FactorReplay.sum (cost T H n))
      (Nat.add (Kron.trace n) 309237645312) :=
  (Kron.force_body (quoteSum T H) (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)).trans
    (force (FactorReplay.sum (cost T H n))
      (fun z => FactorReplay.totalOK z (Nat.add (Kron.trace n) 309237645312)))

theorem pass {w H n g : ℕ} (hw : w < capacity 5) (he : Kron.encoded w n = true)
    (h : matrix (PriceMatrix.table g) H n = true) : Staged g := by
  rw [evaluated] at h
  refine ⟨w, hw, pay (PriceMatrix.table g) H n, ?_, ?_⟩
  · unfold total pay
    rw [FactorReplay.pairs_price]
    apply FactorReplay.unpack_accept _ _ _ _ h
    rw [Nat.add_eq,Nat.cast_add,Kron.trace_eq he]
    unfold products
    ring
  · intro i j hij
    exact ⟨.full,rows he i j ((FactorReplay.entry_le _ i j hij).trans_lt
      (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1))⟩

theorem stage_input (a : Bool) (n t : ℕ) (f : ℕ → Bool) (q : ℕ → ℕ → Bool)
    (h : (a && (frcN n fun v => f v && (frcN t fun u => q u v))) = true) :
    a = true ∧ f n = true ∧ q t n = true := by
  simp only [force,Bool.and_eq_true] at h
  exact h

theorem unpack {g w H : ℕ} (h : check g w H = true) :
    Nat.blt w (1 <<< 6048) = true ∧ Kron.encoded w (Kron.expand w) = true ∧
      matrix (PriceMatrix.table g) H (Kron.expand w) = true :=
  stage_input (Nat.blt w (1 <<< 6048)) (Kron.expand w) (PriceMatrix.table g)
    (Kron.encoded w) (fun t n => matrix t H n) h

theorem bound5 {w : ℕ} (h : Nat.blt w (1 <<< 6048) = true) : w < capacity 5 :=
  (Nat.blt_eq.mp h).trans_eq (show 1 <<< 6048 = capacity 5 by decide +kernel)

theorem sound {g w H : ℕ} (h : check g w H = true) : Staged g :=
  let hh := unpack (g := g) (w := w) (H := H) h
  pass (g := g) (w := w) (H := H) (n := Kron.expand w) (bound5 hh.1) hh.2.1 hh.2.2

theorem run_sound {b : Block} {x : ℕ} (h : run b x = true) : Staged (key b (pos x)) :=
  sound (g := key b (pos x)) (w := Nat.land x (mask 6048))
    (H := Nat.land (Nat.shiftRight x 6048) (mask 1224)) h

theorem from_slot {b : Block} {xs : List ℕ} (h : Valid b xs)
    {i : ℕ} (hi : i ∈ xs.map pos) : Staged (key b i) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  have hv : run b x = true := (allList_iff (run b) xs).mp h x hx
  exact run_sound (b := b) (x := x) hv

#print axioms sound
#print axioms from_slot
end Thomson18.Whole.Factor.Direct
