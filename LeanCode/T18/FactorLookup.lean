import T18.FactorCost

/-! Validate the graph-dependent lookup against the shared price proof. -/
namespace Thomson18.Correction
open Queue Prices Zonal CAP CAP.Enum
open scoped RealInnerProductSpace Classical
noncomputable section

def full (g : ℕ) := Wires.run PriceCore.code g
def sparse (g : ℕ) := PriceCore.thin (full g)
def index (g : ℕ) (i j : Label) := PriceCore.index (full g) (sparse g) i.val j.val

theorem indices {g : ℕ} {X : Configuration} (hg : Realizes X g) :
    index g = bins true X :=
  have h : PriceScan.graph g = Contact X := funext fun i => funext fun j => propext (hg i j)
  let m : PriceScan.Masks := ⟨full g,sparse g⟩
  have eq : index g = PriceScan.code m :=
    funext fun i => funext fun j => PriceScan.Fast.index_eq (full g) (sparse g) i j
  eq.trans ((PriceScan.code_eq (PriceScan.Fast.masks_ok g)).trans
    ((congrArg (Cover.priceIndex true) h).trans (Cover.index_eq true X)))

structure Job where
  graph : ℕ
  a : Signs
  b : Signs
  prices : ℕ

def amount (q : Job) (i j : Label) : ℤ :=
  (slot 72 q.prices (pairNo i j):ℤ) - 2^71

def checkEntry (q : Job) (w : ℕ → Witness) (i j : Label) :=
  valid (columns 0) (index q.graph i j) (q.a.entry i j) (q.b.entry i j)
    (amount q i j) (w (pairNo i j))

def statement (q : Job) (i j : Label) : Prop :=
  Bound (columns 0) (index q.graph i j) (q.a.entry i j) (q.b.entry i j) (amount q i j)

def cell (q : Job) (w : ℕ → Witness) (l : Label) : Bool :=
  allV fun i => if i < l then checkEntry q w i l else true

theorem cell_ok {q : Job} {w : ℕ → Witness} {l : Label} (h : cell q w l = true) :
    ∀ i, i < l → statement q i l :=
  fun i hi => valid_bound (w := w (pairNo i l))
    (by simpa only [if_pos hi,checkEntry] using allV_sound h i)

def cost (v : Signs) := Zonal.Lanes.add fun i : Label => v.entry i i

def total (q : Job) : ℤ :=
  (columns 0).base + (Zonal.Lanes.add fun i : Label =>
    Zonal.Lanes.add fun j : Label => if i < j then amount q i j else 0) -
    2^38*(cost q.a + cost q.b)

theorem total_eq (q : Job) : total q = score (columns 0) q.a q.b (amount q) := by
  simp only [total, cost, Zonal.Lanes.add_spec, score, fee, pairs]

theorem accept {q : Job} (hs : 0 ≤ total q) (hp : ∀ j i, i < j → statement q i j)
    {X : Configuration} (hx : Competitive X) (hc : Cover.Constraints X)
    (hg : Realizes X q.graph) : False :=
  let hd := DrawingCounts.valid_degrees hc.valence.poles hx.2.2
  let ht := hc.separated.scene hx.1 hc.mixed hx.2.2
  let hb := hc.separated.geometric hx.1 hc.mixed hx.2.2
  have he := Prices.covered true hx.1 hd ht hb
  let ha : ∀ i j, i < j → Bound (columns 0) (bins true X i j)
      (q.a.entry i j) (q.b.entry i j) (amount q i j) :=
    fun i j hij => by rw [← indices hg]; exact hp j i hij
  hx.2.2.not_gt (reject hx.1 hc.trial he q.a q.b (amount q) 0 ha (hs.trans_eq (total_eq q)))

end
end Thomson18.Correction

