import T18.QueueFinal
import T18.GraphBounds

/-! Proof of the localization implication from the strong domain and
the four disjoint classes of certificates. The competitor can be
relabelled before entering the queue. -/
noncomputable section
namespace Thomson18.Queue
open scoped RealInnerProductSpace

theorem fits_mono {x y : ℕ} (hc : contained x y = true) {Y : Configuration} (hx : Fits x Y) :
    Fits y Y :=
  fun i j hij =>
    let h := in_box hc hij
    let v := hx i j hij
    ⟨(Nat.cast_le.mpr h.1).trans v.1, v.2.trans (Nat.cast_le.mpr h.2)⟩

def Competitive (X : Configuration) : Prop :=
  Admissible X ∧ Gap.Stationary X ∧ energy X ≤ U

theorem competitive_perm {X : Configuration} (h : Competitive X) (σ : Equiv.Perm Label) :
    Competitive (X ∘ σ) :=
  ⟨perm_adm h.1 σ, fun i =>
    (Equiv.sum_comp σ (fun k => forceTerm (X (σ i)) (X k))).trans (h.2.1 (σ i)),
    (perm_energy X σ).trans_le h.2.2⟩

/-- Geometric separation and the high nonedge condition. -/
def DomainConditions : Prop := ∀ X, Competitive X → Geometric X

/-- Output of graph generation, pricing, the whole box scan, and the first subdivision. -/
def QueueCover : Prop :=
  ∀ X, Competitive X → ∃ (σ : Equiv.Perm Label) (g : ℕ), g ∈ queue ∧ Realizes (X ∘ σ) g

/-- The strong-domain exclusions on the fifty tree records. -/
def TreeExclusions : Prop :=
  ∀ r ∈ records, r.graph ∈ trees →
    ∀ Y, Admissible Y → Fits r.box Y → U < energy Y

/-- The two ordered reductions to the common flip certificate. -/
def OrderedRemainders : Prop :=
  ∀ r ∈ records, r.graph ∈ cuts →
    ∀ Y, Admissible Y → energy Y ≤ U → Fits r.box Y →
      ∃ σ : Equiv.Perm Label, Fits flipBox (Y ∘ σ)

def Excludes (box : ℕ) : Prop :=
  ∀ Y, Admissible Y → Fits box Y → U < energy Y

def PenalizedBound : Prop :=
  ∀ Y, Admissible Y → Fits deletionBox Y → B ≤ energy Y - penalty Y / 5000

structure FinalBounds : Prop where
  solo : ∀ p ∈ solos, Excludes p.2
  flip : Excludes flipBox
  last : PenalizedBound

theorem finish_row (ht : TreeExclusions) (ho : OrderedRemainders) (hf : FinalBounds)
    {r : Row} (hr : r ∈ records) {Y : Configuration} (hy : Admissible Y)
    (he : energy Y ≤ U) (hbox : Fits r.box Y) :
    B ≤ energy Y - penalty Y / 5000 := by
  cases e : r.route with
  | tree =>
    have hm : r.graph ∈ trees := by
      simpa only [routed, e, List.contains_iff_mem] using route_ok hr
    exact (he.not_gt (ht r hr hm Y hy hbox)).elim
  | direct =>
    obtain ⟨p,hp,_,hsub⟩ := direct_sub hr e
    exact (he.not_gt (hf.solo p hp Y hy (fits_mono hsub hbox))).elim
  | cut =>
    have hm : r.graph ∈ cuts := by
      simpa only [routed, e, List.contains_iff_mem] using route_ok hr
    obtain ⟨σ,hσ⟩ := ho r hr hm Y hy he hbox
    exact (((perm_energy Y σ).trans_le he).not_gt (hf.flip _ (perm_adm hy σ) hσ)).elim
  | common => exact hf.last Y hy (fits_mono (common_sub hr e) hbox)

theorem localization_of_queue (hd : DomainConditions) (hq : QueueCover)
    (ht : TreeExclusions) (ho : OrderedRemainders) (hf : FinalBounds) : Localization :=
  fun X ha hs he =>
    let hX : Competitive X := ⟨ha,hs,he⟩
    let ⟨σ,g,hg,hreal⟩ := hq X hX
    let hY := competitive_perm hX σ
    let ⟨r,hr,_,π,hfit⟩ := fits_of_graph hY.1 (hd _ hY) hg hreal
    let hZ := competitive_perm hY π
    let h := finish_row ht ho hf hr hZ.1 hZ.2.2 hfit
    let ec := (perm_energy (X ∘ σ) π).trans (perm_energy X σ)
    ⟨π.trans σ, h.trans_eq (congrArg (· - penalty ((X ∘ σ) ∘ π) / 5000) ec)⟩

#print axioms localization_of_queue
end Thomson18.Queue
