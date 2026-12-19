import T18.GeometrySupport

noncomputable section
namespace Thomson18

open _root_.Thomson18.Geometry

theorem rings_pair_faces {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    supportSets (rings a b) 2 = (pairFaces : Set (Finset Label)) :=
  Set.ext fun s => Iff.intro
    (fun hs =>
      have ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hs.1
      have hi : i ∈ s := by simp [he]
      have hj : j ∈ s := by simp [he]
      he.symm ▸ Finset.mem_coe.mpr (covers_pair i j (support_clique ha hb hs hi hj hij)))
    (fun hs =>
      have hmem : s ∈ (pairs.map pairFin).toFinset := hs
      have ⟨p,hp,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have h := good_pairs p hp
      e ▸ expose_pair (cells ha hb) (unit ha hb) p.1 p.2 h.1 h.2)

theorem rings_tri_faces {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    supportSets (rings a b) 3 = (triFaces : Set (Finset Label)) :=
  Set.ext fun s => Iff.intro
    (fun hs =>
      have ⟨i,j,k,hij,hik,hjk,he⟩ := Finset.card_eq_three.mp hs.1
      have hi : i ∈ s := by simp [he]
      have hj : j ∈ s := by simp [he]
      have hk : k ∈ s := by simp [he]
      have h₁ := support_clique ha hb hs hi hj hij
      have h₂ := support_clique ha hb hs hi hk hik
      have h₃ := support_clique ha hb hs hj hk hjk
      he.symm ▸ Finset.mem_coe.mpr (covers_tri i j k h₁ h₂ h₃))
    (fun hs =>
      have hmem : s ∈ (triples.map triFin).toFinset := hs
      have ⟨t,ht,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      e ▸ expose_tri (cells ha hb) t.1 t.2.1 t.2.2 (good_triples t ht) (faces_ok t ht))

theorem rings_large_faces {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90)
    (n : ℕ) (hn : 4 ≤ n) : supportSets (rings a b) n = ∅ :=
  Set.eq_empty_of_forall_notMem fun s hs =>
    have hcard : 3 < s.card := hs.1.symm ▸ hn
    have ⟨i,j,k,l,hi,hj,hk,hl,hij,hik,hil,hjk,hjl,hkl⟩ :=
      Finset.three_lt_card_iff.mp hcard
    four_impossible i j k l
      (support_clique ha hb hs hi hj hij) (support_clique ha hb hs hi hk hik)
      (support_clique ha hb hs hj hk hjk) (support_clique ha hb hs hi hl hil)
      (support_clique ha hb hs hj hl hjl) (support_clique ha hb hs hk hl hkl)

theorem rings_support {a b : ℝ}
    (ha : StrictDigits a 675147168450299624849663852419670019158890846107568140591326686466757355836231154481285087 90)
    (hb : StrictDigits b 203410424343164995954981158919754598129978946013988007288443337501338158472157597407654700 90) :
    (supportSets (rings a b) 2).ncard = 48 ∧
    (supportSets (rings a b) 3).ncard = 32 ∧
    (∀ n : ℕ, 4 ≤ n → supportSets (rings a b) n = ∅) :=
  ⟨by rw [rings_pair_faces ha hb, Set.ncard_coe_finset, count_pairs],
   by rw [rings_tri_faces ha hb, Set.ncard_coe_finset, count_triples],
   rings_large_faces ha hb⟩

end Thomson18

