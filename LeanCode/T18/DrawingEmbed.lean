import T18.DrawingEmbedDisjoint
import T18.MapCover

/- The rotation and fan arguments are adapted from the 17-site project,
   modules DrawDarts, DrawMap. -/

/-! Number the edges and the face orbits, and transport the vertex cycles to darts. -/
noncomputable section
open Thomson18.Drawing Thomson18.DrawingCounts
open scoped Classical
namespace Thomson18.Draw

abbrev Link (Y : Configuration) := {p : L × L // p.1 < p.2 ∧ Adj Y p.1 p.2}
def nLinks (Y : Configuration) := Fintype.card (Link Y)
abbrev D (Y : Configuration) := Dart (Fin (nLinks Y))
abbrev RayPair (Y : Configuration) := Σ i, Ray Y i

variable {Y : Configuration}
def ends (e : Fin (nLinks Y)) := (Fintype.equivFin (Link Y)).symm e

def head (d : D Y) : L := if d.1 then (ends d.2).val.2 else (ends d.2).val.1

theorem endpoints_adj (d : D Y) : Adj Y (head d) (head (rev d)) := by
  rcases d with ⟨b,e⟩
  cases b <;> first | exact (ends e).property.2 | exact back (ends e).property.2

theorem head_simple (d e : D Y) (h₁ : head d = head e) (h₂ : head (rev d) = head (rev e)) :
    d = e := by
  rcases d with ⟨a,i⟩
  rcases e with ⟨b,j⟩
  have left := (ends i).property.1
  exact
    have right := (ends j).property.1
    have same (h : (ends i).val.1 = (ends j).val.1) (g : (ends i).val.2 = (ends j).val.2) :
        i = j := (Fintype.equivFin _).symm.injective (Subtype.ext (Prod.ext h g))
    have opp (h : (ends i).val.1 = (ends j).val.2) (g : (ends i).val.2 = (ends j).val.1) :
        False := right.not_ge (by rw [← h,← g]; exact left.le)
    by
      cases a <;> cases b <;> simp only [head,rev,Bool.not_true,Bool.not_false,
        Bool.false_eq_true, if_pos, if_neg,not_false_eq_true] at h₁ h₂ ⊢
      · exact congrArg (Prod.mk false) (same h₁ h₂)
      · exact (opp h₁ h₂).elim
      · exact (opp h₂ h₁).elim
      · exact congrArg (Prod.mk true) (same h₂ h₁)

theorem head_surj {i j : L} (h : Adj Y i j) :
    ∃ d : D Y, head d = i ∧ head (rev d) = j := by
  rcases lt_or_gt_of_ne (adj_ne h) with hij|hji
  · refine ⟨(false, Fintype.equivFin _ (⟨(i,j),hij,h⟩ : Link Y)),?_⟩
    simp [head,rev,ends]
  · refine ⟨(true, Fintype.equivFin _ (⟨(j,i),hji,back h⟩ : Link Y)),?_⟩
    simp [head,rev,ends]

def toRay (d : D Y) : RayPair Y :=
  ⟨head d, ⟨head (rev d), endpoints_adj d⟩⟩

def dst (p : RayPair Y) : L := p.2.val

theorem toRay_inj : Function.Injective (toRay : D Y → RayPair Y) :=
  fun d e h => head_simple d e (congrArg Sigma.fst h) (congrArg dst h)

theorem ext_ray {d : D Y} {i j : L} (h : Adj Y i j)
    (hi : head d = i) (hj : head (rev d) = j) : toRay d = ⟨i,⟨j,h⟩⟩ := by
  subst i
  subst j
  rfl

theorem toRay_onto : Function.Surjective (toRay : D Y → RayPair Y) := by
  rintro ⟨i,j,h⟩
  exact let ⟨d,a,b⟩ := head_surj (show Adj Y i j from h); ⟨d,ext_ray h a b⟩

def equivRay (Y : Configuration) : D Y ≃ RayPair Y :=
  Equiv.ofBijective toRay ⟨toRay_inj,toRay_onto⟩

def reverse (Y : Configuration) : Equiv.Perm (D Y) where
  toFun := rev
  invFun := rev
  left_inv := rev_rev
  right_inv := rev_rev

namespace Seed
variable (s : Seed Y)

def turnPerm : Equiv.Perm (D Y) :=
  (equivRay Y).trans ((Equiv.sigmaCongrRight s.predecessor).trans (equivRay Y).symm)

def step : Equiv.Perm (D Y) := (reverse Y).trans s.turnPerm

theorem turn_toRay (d : D Y) :
    toRay (s.turnPerm d) = ⟨head d,s.predecessor (head d) ⟨head (rev d),endpoints_adj d⟩⟩ := by
  change equivRay Y _ = _
  exact (equivRay Y).apply_symm_apply _

theorem step_head (d : D Y) : head (s.step d) = head (rev d) :=
  congrArg Sigma.fst (s.turn_toRay (rev d))

theorem step_target (d : D Y) :
    head (rev (s.step d)) = s.follow (head (rev d)) (head d) (back (endpoints_adj d)) := by
  have he := congrArg dst (s.turn_toRay (rev d))
  simpa only [dst,toRay, rev_rev, follow] using! he

theorem cycle_heads (d e : D Y) (he : head d = head e) :
    ∃ n : ℕ, (s.step ∘ rev)^[n] d = e := by
  have h : Function.Semiconj toRay (s.step ∘ rev) (Equiv.sigmaCongrRight s.predecessor) := by
    intro d
    simpa only [Function.comp_apply,step,Equiv.trans_apply,reverse,Equiv.coe_fn_mk,
      rev_rev] using! s.turn_toRay d
  exact
    have h' : ∀ x y : RayPair Y, x.1 = y.1 →
        ∃ n, (⇑(Equiv.sigmaCongrRight s.predecessor))^[n] x = y := by
      rintro ⟨i,a⟩ ⟨j,b⟩ (e : i = j)
      subst j
      exact
        have h' : Function.Semiconj (fun e : Ray Y i => (⟨i,e⟩ : RayPair Y))
            (s.predecessor i) (Equiv.sigmaCongrRight s.predecessor) :=
          fun _ => rfl
        let ⟨n,hn⟩ := s.iterate_pred a b
        ⟨n,((h'.iterate_right n) a).symm.trans (congrArg _ hn)⟩
    let ⟨n,hn⟩ := h' (toRay d) (toRay e) he
    ⟨n,toRay_inj (((h.iterate_right n) d).trans hn)⟩

abbrev Orbit (s : Seed Y) := Quotient (Equiv.Perm.SameCycle.setoid s.step)
def nFaces (s : Seed Y) := Nat.card s.Orbit

def orbitIndex (s : Seed Y) : s.Orbit ≃ Fin s.nFaces :=
  letI := Fintype.ofFinite s.Orbit
  Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)

def face (d : D Y) := s.orbitIndex (Quotient.mk _ d)

theorem face_step (d : D Y) : s.face (s.step d) = s.face d := by
  apply congrArg s.orbitIndex
  exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))

theorem cycle_faces (d e : D Y) (h : s.face d = s.face e) :
    ∃ n : ℕ, (⇑s.step)^[n] d = e := by
  have he : s.step.SameCycle d e := Quotient.eq.mp (s.orbitIndex.injective h)
  simpa only [Equiv.Perm.coe_pow] using he.exists_nat_pow_eq
end Seed
end Thomson18.Draw

end

/-! Build a contact map using angular rotation at every marked site. -/
noncomputable section
open Thomson18.Drawing Thomson18.DrawingCounts
open scoped Classical
namespace Thomson18.Draw.Seed
variable {Y : Configuration} (s : Seed Y) (d : Degrees Y)

def layout (s : Seed Y) (d : Degrees Y) :
    Map (Fin (nLinks Y)) (Fin s.nFaces) where
  src := head
  face := s.face
  step := s.step
  src_onto i :=
    let ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (neighbors Y i).card from
      Nat.lt_of_lt_of_le (by decide : 0 < 4) (d.lower i))
    let ⟨a,ha,_⟩ := head_surj (show Adj Y i j from hj)
    ⟨a,ha⟩
  face_onto := s.orbitIndex.surjective.comp Quotient.mk_surjective
  step_src := s.step_head
  step_face := s.face_step
  src_cycle := s.cycle_heads
  face_cycle := s.cycle_faces

theorem contact : Contacts Y (s.layout d) where
  simple := head_simple
  edges i j := ⟨fun h => head_surj (show Adj Y i j from h), fun ⟨a,h₁,h₂⟩ =>
    show Adj Y i j from h₁ ▸ h₂ ▸ endpoints_adj a⟩

def adjust (a : D Y) (x : L) : ℤ :=
  if a.1 then s.toll (head (rev a)) (head a) x else 0

def value (a : D Y) (k : Fin (nLinks Y)) : ℤ :=
  s.left (head a) (head (rev a)) (head (false,k)) (head (true,k)) +
    s.adjust a (head (false,k)) - s.adjust a (head (true,k))

theorem indicator (e k : Fin (nLinks Y)) :
    unitEdge (head (false,e)) (head (true,e)) (head (false,k)) (head (true,k)) =
      if k=e then 1 else 0 := by
  have h1 : head (false,e) = head (false,k) ∧ head (true,e) = head (true,k) ↔ k=e :=
    ⟨fun ⟨a,b⟩ => (congrArg Prod.snd (head_simple (false,e) (false,k) a b)).symm,
      fun he => by rw [he]; exact ⟨rfl,rfl⟩⟩
  exact
    have h2 : ¬ (head (false,e) = head (true,k) ∧ head (true,e) = head (false,k)) :=
      fun h => Bool.false_ne_true (congrArg Prod.fst
        (head_simple (false,e) (true,k) h.1 h.2))
    by simp only [unitEdge,h1,if_neg h2,sub_zero]

theorem jump (e k : Fin (nLinks Y)) :
    s.value (false,e) k - s.value (true,e) k = if k=e then 1 else 0 := by
  have h := s.jump_edge (endpoints_adj (false,e)) (endpoints_adj (false,k))
  simp only [value,adjust,rev,Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,if_neg,
    not_false_eq_true,indicator] at h ⊢
  linarith only [h]

def fan (s : Seed Y) (d : Degrees Y) : Fan (s.layout d) where
  K a k := s.value a k
  jump e k := by exact_mod_cast s.jump e k
  turn a := by
    refine ⟨fun k => ((s.flow (head a) (head (rev a)) k +
      s.adjust (s.step a) k - s.adjust a k : ℤ) : ℝ),fun k => ?_⟩
    have h := s.flow_rule (endpoints_adj a) (endpoints_adj (false,k))
    change (s.value (s.step a) k : ℝ) - s.value a k =
      ((s.flow (head a) (head (rev a)) (head (false,k)) +
          s.adjust (s.step a) (head (false,k)) - s.adjust a (head (false,k)) : ℤ) : ℝ) -
      ((s.flow (head a) (head (rev a)) (head (true,k)) +
          s.adjust (s.step a) (head (true,k)) - s.adjust a (head (true,k)) : ℤ) : ℝ)
    rw [← Int.cast_sub, ← Int.cast_sub, Int.cast_inj]
    simp only [value, s.step_head, s.step_target, show rev (false,k) = (true,k) by rfl] at h ⊢
    linarith only [h]

theorem read {a : D Y} {i j : L} (hi : head a = i) (hj : head (rev a) = j)
    (h : Adj Y j i) : head (rev (s.step a)) = s.follow j i h := by
  subst i
  subst j
  exact s.step_target _

theorem face_triangle {i j k : L} (hij : Adj Y i j) (hjk : Adj Y j k) (hki : Adj Y k i)
    (ho : s.orient i j k) : Triangle (s.layout d) i j k := by
  obtain ⟨a,ai,aj⟩ := head_surj hij
  have he := (s.read ai aj (back hij)).trans
    (s.consecutive hjk (back hij) hki ((s.rotate i j k) ▸ ho))
  exact
    have hj := (s.step_head a).trans aj
    have hk := (s.step_head (s.step a)).trans he
    have he' := (s.read hj he (back hjk)).trans (s.consecutive hki (back hjk) hij
      ((s.rotate k i j).trans ho))
    have he'' := (s.read hk he' (back hki)).trans (s.consecutive hij (back hki) hjk ho)
    ⟨a,ai,hj,hk,head_simple _ _ (((s.step_head _).trans he').trans ai.symm) (he''.trans aj.symm)⟩

theorem facial : Facial Y (s.layout d) := by
  intro i j k hij hjk hki
  by_cases h : s.orient i j k
  · exact Or.inl (s.face_triangle d hij hjk hki h)
  · exact Or.inr (s.face_triangle d (back hjk) (back hij) (back hki) (by
      rw [← s.rotate i k j,s.orient_swap (adj_ne hij) (adj_ne hki).symm (adj_ne hjk)]
      simpa using h))

end Thomson18.Draw.Seed

end

namespace Thomson18.Cover

open Drawing DrawingCounts

/-- The perturbation changes only the orientation data. All contacts
and all degree hypotheses refer to the original 18 labelled points. -/
theorem layout_of_scene {X : Configuration} (hs : Crossing.Scene X)
    (hd : Degrees X) : Layout X :=
  let ⟨s⟩ := Draw.perturbed hs
  ⟨Draw.nLinks X,s.nFaces,s.layout hd,s.contact hd,⟨s.fan hd⟩,s.facial hd⟩

theorem layout_of_constraints {X : Configuration} (hx : Queue.Competitive X)
    (hc : Constraints X) : Layout X :=
  layout_of_scene (hc.separated.scene hx.1 hc.mixed hx.2.2)
    (valid_degrees hc.valence.poles hx.2.2)


/-- The map-cover reduction requires no separate embedding hypothesis. -/
theorem maps_via_embedding {xs : List Whole.Block}
    (ht : Traversal xs) (ha : ∀ X, Queue.Competitive X → Affine X)
    (hc : ∀ X, Queue.Competitive X → Constraints X) : Whole.MapCover xs :=
  maps_of ht (fun X hx => layout_of_constraints hx (hc X hx)) ha hc

#print axioms maps_via_embedding

#print axioms layout_of_scene
#print axioms layout_of_constraints

end Thomson18.Cover

