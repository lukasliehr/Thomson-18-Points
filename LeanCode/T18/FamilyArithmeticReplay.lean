import T18.FamilyArithmeticKernel

/-! Generic soundness of packed pay words and minimum hints for a family. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyArithmetic
open CAP CAP.Enum Queue
set_option Elab.async false

def productTerm (w : ℕ) (i j : Label) (k : Fin 5) (r : ℕ) :=
  let q := (start k.val + r)*18
  signed w (q+i.val) * signed w (q+j.val)

def gram (w : ℕ) (i j : Label) (k : Fin 5) :=
  Zonal.Lanes.reduce (productTerm w i j k) (rank k.val)

theorem gram_eq (w : ℕ) (i j : Label) :
    gram w i j = products (decode 5 w) i j :=
  funext fun k =>
    let f := productTerm w i j k
    (Zonal.Lanes.reduce_spec f (rank k.val)).trans
      (Fin.sum_univ_eq_sum_range f (rank k.val)).symm

def price (u : ℕ) (i j : Label) : ℤ := (slot 64 u (pairNo i j):ℤ) - 2^62
def hint (h : ℕ) (i j : Label) (c : ℕ) := slot 8 h (15*pairNo i j+c)

def request (m : ℕ → ℕ) (w u h : ℕ) (i j : Label) : Bool :=
  if i < j then
    let z := gram w i j
    wide z && allBelow (fun c =>
      if (m (pairNo i j)).testBit c then test c z (price u i j) (hint h i j c) else true) 15
  else true

def check (m : ℕ → ℕ) (w u h : ℕ) : Bool := allPairs (request m w u h)

theorem price_rows {m : ℕ → ℕ} {w u h : ℕ} (hc : check m w u h = true)
    (i j : Label) (hij : i < j) (c : ℕ) (hcode : c < 15)
    (hbit : (m (pairNo i j)).testBit c = true) :
    FamilyRows c (products (decode 5 w) i j) (price u i j) :=
  have he : wide (gram w i j) = true ∧
      allBelow (fun b => if (m (pairNo i j)).testBit b then
        test b (gram w i j) (price u i j) (hint h i j b) else true) 15 = true := by
    simpa only [request, if_pos hij, Bool.and_eq_true_iff] using allPairs_sound hc i j
  have ht : test c (gram w i j) (price u i j) (hint h i j c) = true := by
    simpa only [if_pos hbit] using (allBelow_iff _ _).mp he.2 c hcode
  (gram_eq w i j) ▸ test_sound hcode he.1 ht

def aggregate (w u : ℕ) : ℤ :=
  (Zonal.Lanes.add fun i : Label =>
    Zonal.Lanes.add fun j : Label => if i < j then price u i j else 0) -
  2^26 * Zonal.Lanes.add (fun k : Fin 5 =>
    Zonal.Lanes.add fun i : Label => gram w i i k)

theorem aggregate_eq (w u : ℕ) :
    aggregate w u = Zonal.total (decode 5 w) (price u) := by
  simp only [aggregate, Zonal.Lanes.add_spec, gram_eq, products, Zonal.total, Zonal.pairs]

theorem checked {m : ℕ → ℕ} {w u h : ℕ} (hc : check m w u h = true)
    (ht : 120084467448 * 2^42 < aggregate w u / 2^14 * 10^9) :
    Bounds m w (price u) :=
  ⟨(aggregate_eq w u) ▸ (ht : Zonal.accept (aggregate w u)), price_rows hc⟩

end Thomson18.Whole.Factor.FamilyArithmetic

