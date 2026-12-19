import T18.GeometryFrame

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace Thomson18.Geometry

theorem motion_mem (a b : ℝ) (u : Code) : motion u ∈ Symmetries (rings a b) :=
  calc
    Set.image (motion u) (Set.range (rings a b)) =
        Set.range (motion u ∘ rings a b) := (Set.range_comp _ _).symm
    _ = Set.range (rings a b ∘ action u) := congrArg Set.range (funext (motion_apply a b u))
    _ = Set.range (rings a b) := (action u).surjective.range_comp _

theorem motion_inj {a b : ℝ} (ha : Admissible (rings a b)) :
    Function.Injective motion :=
  fun u v huv =>
    have he (i : Label) : action u i = action v i := ha.1 <|
      (motion_apply a b u i).symm.trans ((congrArg (fun Q : Orth => Q (rings a b i)) huv).trans
        (motion_apply a b v i))
    frame_unique u v (Prod.ext (he 0) (Prod.ext (he 2) (he 3)))

theorem orth_ext {Q R : Orth} (a b c : Point) (hd : 0 < det a b c)
    (ha : Q a = R a) (hb : Q b = R b) (hc : Q c = R c) : Q = R :=
  have step (T : Orth) (w x : Point) : ⟪T.symm w,x⟫ = ⟪w,T x⟫ :=
    T.symm.inner_map_eq_flip w x
  have eq {p : Point} (h : Q p = R p) (w : Point) :
      ⟪Q.symm w,p⟫ = ⟪R.symm w,p⟫ :=
    (step Q w p).trans ((congrArg (fun v : Point => ⟪w,v⟫) h).trans (step R w p).symm)
  LinearIsometryEquiv.ext fun x => ext_inner_left ℝ fun w =>
    calc
      ⟪w,Q x⟫ = ⟪Q.symm w,x⟫ := (step Q w x).symm
      _ = ⟪R.symm w,x⟫ := mul_left_cancel₀ hd.ne' <| by
        rw [cramer (Q.symm w) x a b c, cramer (R.symm w) x a b c, eq ha, eq hb, eq hc]
      _ = ⟪w,R x⟫ := step R w x

theorem maps_to_vertex {x : Configuration} {Q : Orth} (hQ : Q ∈ Symmetries x) (i : Label) :
    ∃ j, x j = Q (x i) :=
  have h : Q (x i) ∈ Set.image Q (Set.range x) :=
    Set.mem_image_of_mem Q (Set.mem_range_self i)
  (show Set.image Q (Set.range x) = Set.range x from hQ).le h

theorem maps_edge {x : Configuration} (hc : ∀ i, Cell (x i) (table i))
    (ha : Admissible x) {Q : Orth} {i j i' j' : Label}
    (hij : i ≠ j) (he : edge i j = true)
    (hi : x i' = Q (x i)) (hj : x j' = Q (x j)) : edge i' j' = true :=
  have hne : i' ≠ j' := fun e => hij (ha.1 <| Q.injective
    (hi.symm.trans ((congrArg x e).trans hj)))
  have h : ⟪x i',x j'⟫ = ⟪x i,x j⟫ := by rw [hi,hj,Q.inner_map_map]
  Bool.eq_true_of_not_eq_false fun hf =>
    have h₁ := ((pair_bounds hc i j hij).1 he).1
    have h₂ := (pair_bounds hc i' j' hne).2 hf
    by linarith only [h₁,h₂,h]

theorem maps_pole {a b : ℝ} (hc : ∀ i, Cell (rings a b i) (table i))
    {Q : Orth} {i j : Label}
    (hi : rings a b i = Q (rings a b 0)) (hj : rings a b j = Q (rings a b 1)) :
    i = 0 ∨ i = 1 :=
  have hp : ⟪rings a b 0,rings a b 1⟫ = -1 :=
    (inner_xyz _ _).trans (by norm_num : (0:ℝ)*0 + 0*0 + 1*(-1) = -1)
  have h : ⟪rings a b i,rings a b j⟫ = -1 := by rw [hi,hj,Q.inner_map_map,hp]
  have h₁ : (approx i j : ℝ) < -999990000000 :=
    by linarith only [(abs_le.mp (dot_bound hc i j)).1, h]
  pole_only i j (by exact_mod_cast h₁)

theorem resolve_symmetry {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90)
    {Q : Orth} (hQ : Q ∈ Symmetries (rings a b)) : Q ∈ Set.range motion :=
  have ⟨i,hi⟩ := maps_to_vertex hQ 0
  have ⟨l,hl⟩ := maps_to_vertex hQ 1
  have ⟨j,hj⟩ := maps_to_vertex hQ 2
  have ⟨k,hk⟩ := maps_to_vertex hQ 3
  have hc := cells ha hb
  have hu := rings_admissible ha hb
  have hij := maps_edge hc hu (by decide : (0 : Label) ≠ 2) (by decide +kernel) hi hj
  have hik := maps_edge hc hu (by decide : (0 : Label) ≠ 3) (by decide +kernel) hi hk
  have hjk := maps_edge hc hu (by decide : (2 : Label) ≠ 3) (by decide +kernel) hj hk
  have ⟨u,he⟩ := frame_match (maps_pole hc hi hl) hij hik hjk
  have he₀ : action u 0 = i := congrArg Prod.fst he
  have he₂ : action u 2 = j := congrArg (fun t : Triple => t.2.1) he
  have he₃ : action u 3 = k := congrArg (fun t : Triple => t.2.2) he
  ⟨u, orth_ext _ _ _ (det_pos hc 0 2 3 frame_det)
    ((motion_apply a b u 0).trans ((congrArg (rings a b) he₀).trans hi))
    ((motion_apply a b u 2).trans ((congrArg (rings a b) he₂).trans hj))
    ((motion_apply a b u 3).trans ((congrArg (rings a b) he₃).trans hk))⟩

end Thomson18.Geometry

namespace Thomson18

open _root_.Thomson18.Geometry

theorem rings_symmetries {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    (Symmetries (rings a b)).ncard = 16 :=
  have hr : Symmetries (rings a b) = Set.range motion :=
    Set.Subset.antisymm (fun _ hQ => resolve_symmetry ha hb hQ)
      (fun _ h => by obtain ⟨u,rfl⟩ := h; exact motion_mem a b u)
  calc
    _ = (Set.range motion).ncard := congrArg Set.ncard hr
    _ = Nat.card Code := Set.ncard_range_of_injective (motion_inj (rings_admissible ha hb))
    _ = 16 := by simp [Code, Nat.card_eq_fintype_card]

end Thomson18

