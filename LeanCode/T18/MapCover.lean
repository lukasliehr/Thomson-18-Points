import T18.PriceDomain
import T18.Search
import T18.Drawing
import T18.DrawingRows

/-! The analytic route from a competitor to one of the exact whole-box
records. The remaining traversal statement refers only to finite
objects and does not mention real point configurations. -/

noncomputable section
namespace Thomson18.Cover
open Drawing DrawingCounts Whole Queue Finset
open scoped Classical RealInnerProductSpace

abbrev Graph := Label → Label → Prop

def deg (A : Graph) (i : Label) := (univ.filter (A i)).card
def joint (A : Graph) (i j : Label) :=
  (univ.filter fun k => A i k ∧ A j k).card
def sparse (A : Graph) (i j : Label) := A i j ∧ joint A i j ≤ 1
def priceIndex (strong : Bool) (A : Graph) : Prices.Index :=
  fun i j =>
    let mode := if strong then (if 2 ≤ joint (sparse A) i j then 2 else 1) else 0
    Prices.idx (if A i j then 1 else 0) (deg A i + deg A j) (joint A i j) mode

theorem deg_eq (X : Configuration) (i : Label) : deg (Contact X) i = DrawingCounts.degree X i :=
  congrArg Finset.card <| Finset.ext fun j => by
    norm_num [Contact,DrawingCounts.mem_neighbors,ne_comm]

theorem index_eq (s : Bool) (X : Configuration) :
    priceIndex s (Contact X) = Prices.bins s X :=
  funext fun i => funext fun j => by
    simp only [priceIndex,Prices.bins,Prices.flag, Prices.group,Prices.deg,deg_eq,
      both,thinBoth,thin,sparse,joint]
    rfl

/-- Certificate that removing two vertices disconnects a graph. -/
def CutPair (A : Graph) : Prop :=
  ∃ (u v i j : Label) (P : Label → Prop), u ≠ v ∧ (i ≠ u ∧ i ≠ v) ∧
    (j ≠ u ∧ j ≠ v) ∧ P i ∧ ¬ P j ∧
    ∀ a b, (a ≠ u ∧ a ≠ v) → (b ≠ u ∧ b ≠ v) → A a b → P a → P b

theorem no_cut {X : Configuration} (h : Three X) : ¬ CutPair (Contact X) :=
  fun hc =>
    let ⟨u,v,i,j,P,huv,hi,hj,hpi,hpj,step⟩ := hc
    have follows : ∀ k, AvoidPair X u v i k → P k :=
      fun k hk => by
        induction hk with
        | refl => exact hpi
        | @tail x y _ e ih =>
          have hn := mem_neighbors.mp e.2.2
          exact step x y e.1 e.2.1 ⟨hn.1.symm, by rw [show (37/100:ℝ) = 0.37 by norm_num]; exact hn.2⟩ ih
    hpj (follows _ (h u v huv i j hi hj))

def Priced (s : Bool) (A : Graph) : Prop :=
  ∃ j : Fin 9, 0 ≤ Prices.score (Prices.columns j) (priceIndex s A)

def Matches (xs : List Block) (A : Graph) : Prop :=
  ∃ (σ : Equiv.Perm Label) (b : Block), b ∈ xs ∧
  ∃ i, i < b.n ∧ ∀ j k, Queue.edge (key b i) j k = true ↔ A (σ j) (σ k)

def Traversal (xs : List Block) : Prop :=
  ∀ T A : Atlas, ∀ d : ℕ, Seed T → d ≤ 5 → T.Reverse A d → A.Envelope 0 →
    (univ.filter fun i => A.degree i = 4).card ≤ 4 + d →
    Priced false A.edge ∨ Matches xs A.edge ∨ CutPair A.edge

/-- The drawing has one dart in each direction for every contact. -/
def Layout (X : Configuration) : Prop :=
  ∃ (e f : ℕ) (M : Drawing.Map (Fin e) (Fin f)), Contacts X M ∧ Nonempty (Fan M) ∧ Facial X M

def Affine (X : Configuration) : Prop :=
  ∀ (e f : ℕ) (M : Drawing.Map (Fin e) (Fin f)) (h : Contacts X M)
    (hd : Degrees X) (k : Fan M), CountSums (stats h hd k)

def Trial (X : Configuration) : Prop :=
  ∀ (s : Bool) (j : Fin 9),
    let c := Prices.columns j
    (c.base:ℝ) + (Prices.charge c (Prices.bins s X) X + 153 * (c.loss:ℝ)) <
      2^49*(energy X-U)

structure Constraints (X : Configuration) : Prop where
  separated : Queue.Marked X
  mixed : Crossing.MixedTest X
  valence : ValenceSums X
  trial : Trial X

theorem price_impossible {X : Configuration} (hx : Competitive X) (hc : Constraints X)
    {s : Bool} : ¬ Priced s (Contact X) :=
  fun h =>
    let ⟨j,hj⟩ := h
    let hd := valid_degrees hc.valence.poles hx.2.2
    let hs := hc.separated.scene hx.1 hc.mixed hx.2.2
    let hg := hc.separated.geometric hx.1 hc.mixed hx.2.2
    let hin := Prices.covered s hx.1 hd hs hg
    hx.2.2.not_gt (Prices.reject (j := j) hin (by rw [← index_eq]; exact hj) (hc.trial s j))

theorem maps_of {xs : List Block} (ht : Traversal xs)
    (hl : ∀ X, Competitive X → Layout X)
    (ha : ∀ X, Competitive X → Affine X)
    (h : ∀ X, Competitive X → Constraints X) : MapCover xs :=
  fun X hx =>
    let ⟨e,f,M,hm,⟨k⟩,hf⟩ := hl X hx
    let hc := h X hx
    let hp := hc.valence.poles
    let hc₀ := ha X hx e f M hm (valid_degrees hp hx.2.2) k
    let ⟨T,d,hT,hd,_,hr,htg⟩ :=
      reduce_from_certificates hm k hf hx.1 hx.2.2 hc.separated.cap hc.mixed hp
        (hc₀.tests hx.2.2)
    have eA : hm.atlas.edge = Contact X := funext fun i => funext fun j =>
      propext (htg.contact i j)
    have alts : Priced false (Contact X) ∨ Matches xs (Contact X) ∨ CutPair (Contact X) :=
      eA ▸ ht T hm.atlas d hT hd hr htg.budget htg.four
    let ⟨σ,b,hb,i,hi,he⟩ := (alts.resolve_left (price_impossible hx hc)).resolve_right
      (no_cut htg.connected)
    ⟨σ,b,hb,i,hi,fun j k => (he j k).trans (by simp [Contact, Function.comp_apply])⟩

def PriceAudit (xs : List Block) : Prop :=
  ∀ b ∈ xs, ∀ i, i < b.n → 1 ≤ tag b i → tag b i ≤ 9 →
    Priced true (fun j k => Queue.edge (key b i) j k = true)

theorem price_routes {xs : List Block} (hp : PriceAudit xs)
    (h : ∀ X, Competitive X → Constraints X) : PriceChecks xs :=
  fun b hb i hi h1 h2 X hx hg =>
    have e : (fun j k => Queue.edge (key b i) j k = true) = Contact X :=
      funext fun j => funext fun k => propext (hg j k)
    price_impossible (s := true) hx (h X hx) (e ▸ hp b hb i hi h1 h2)

#print axioms maps_of
#print axioms price_routes
end Thomson18.Cover
