import T18.DrawingSize
import T18.DrawingMetric

/-!
# Structural reduction in Sections 4 and 5

The input carries the dart rotation, a fan certifying the incidence
identity, the facial-triangle property, and the metric four-neighbour
condition. The finite pole and affine tests remain explicit hypotheses.
The output describes the triangulation, at most five reverse moves,
and the precise target and seed budgets from the deletion algorithm.
-/

noncomputable section
open Finset Thomson18.DrawingCounts
open scoped RealInnerProductSpace
namespace Thomson18.Drawing

variable {E F : Type} {Y : Configuration} {M : Map E F}

theorem Contacts.corner_turn (h : Contacts Y M) {i j k : Label} (t : Triangle M i j k) :
    h.atlas.turn i j = k :=
  (h.tri t).a.next

/-- Each incident triangle must occupy one of the two sides of an edge. -/
theorem Contacts.edge_common (h : Contacts Y M) (hf : Facial Y M) : EdgeCommon Y :=
  fun i j hij =>
    have sub : neighbors Y i ∩ neighbors Y j ⊆ {h.atlas.turn i j, h.atlas.turn j i} :=
      fun k hk =>
        have sides := mem_inter.mp hk
        have tri := hf i j k hij sides.2 (h.reverse sides.1)
        tri.elim
          (fun t => mem_insert.mpr (Or.inl (h.corner_turn t).symm))
          (fun t => mem_insert.mpr (Or.inr (mem_singleton.mpr (h.corner_turn t.turn).symm)))
    (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

def Three (Y : Configuration) : Prop :=
  ∀ u v, u ≠ v → ∀ i j, (i ≠ u ∧ i ≠ v) → (j ≠ u ∧ j ≠ v) → AvoidPair Y u v i j

structure Seed (T : Atlas) : Prop where
  sphere : T.Sphere
  triangular : T.Pure
  budget : T.Envelope 5
  darts : (∑ i, T.degree i) = 96

structure Target (Y : Configuration) (A : Atlas) (d : ℕ) : Prop where
  contact : ∀ i j, A.edge i j ↔ i ≠ j ∧ 37/100 ≤ ⟪Y i,Y j⟫
  connected : Three Y
  degrees : Degrees Y
  budget : A.Envelope 0
  four : (univ.filter fun i => A.degree i = 4).card ≤ 4 + d

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem Contacts.seed_path (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (ht : CountTests (stats h hd K)) (hf : Facial Y M) (h4 : FourConnected Y) :
    ∃ (T : Atlas) (d : ℕ), Seed T ∧ d ≤ 5 ∧ d + Fintype.card E = 48 ∧
      T.Reverse h.atlas d ∧ Target Y h.atlas d :=
  have hr := DrawingCounts.reduce hd _ ht (h.edge_common hf)
  have ⟨T,d,hs,hp,he,hb,hcnt,hw⟩ := h.completed hd K hr hf
  have hsum := h.root_degree_sum hd K hr hf hw hp hs
  have hthree : Three Y := fun u v huv i j hi hj =>
    three_connected h hd K hr hf h4 u v huv hi hj
  have cut (i j : Label) : h.atlas.edge i j ↔ i ≠ j ∧ 37/100 ≤ ⟪Y i,Y j⟫ :=
    Iff.trans (mem_neighbors (Y := Y) (i := i) (j := j)) (by norm_num [ne_comm])
  have hn4 : nDeg Y 4 + Fintype.card E ≤ 52 := hr.sumFour
  have hn : (univ.filter fun i => h.atlas.degree i = 4).card ≤ 4 + d := by
    simp_rw [h.atlas_degree]
    exact (show nDeg Y 4 ≤ 4 + d by omega)
  ⟨T,d,⟨hs,hp,he,hsum⟩,hb,hcnt,hw,⟨cut,hthree,hd,h.envelope hd K hr 0,hn⟩⟩

theorem reduce_to_deletions (h : Contacts Y M) (K : Fan M)
    (hp : PoleTests Y) (hu : energy Y ≤ U)
    (ht : CountTests (stats h (valid_degrees hp hu) K))
    (hf : Facial Y M) (h4 : FourConnected Y) :
    ∃ (T : Atlas) (d : ℕ), Seed T ∧ d ≤ 5 ∧ d + Fintype.card E = 48 ∧
      T.Reverse h.atlas d ∧ Target Y h.atlas d :=
  h.seed_path (valid_degrees hp hu) K ht hf h4


theorem reduce_from_certificates (h : Contacts Y M) (K : Fan M)
    (hf : Facial Y M) (ha : Admissible Y) (hu : energy Y ≤ U)
    (cap : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ≤ 744/1000)
    (mixed : Crossing.MixedTest Y) (hp : PoleTests Y)
    (ht : CountTests (stats h (valid_degrees hp hu) K)) :
    ∃ (T : Atlas) (d : ℕ), Seed T ∧ d ≤ 5 ∧ d + Fintype.card E = 48 ∧
      T.Reverse h.atlas d ∧ Target Y h.atlas d :=
  reduce_to_deletions h K hp hu ht hf
    (four_connected ha cap (Crossing.noncrossing ha cap mixed hu))

end Thomson18.Drawing

