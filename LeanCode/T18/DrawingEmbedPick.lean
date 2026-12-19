import T18.DrawingEmbedMesh

/- Ported for 18 labels from the 17-point proofs in MapOutside, MapSquare, MapSmall, MapPick, ContractOct. -/

/-! Every component outside a square meets every corner.
     This follows from deletion of one point from each link. -/
noncomputable section
open Thomson18.Queue (Vertex)
open Finset
open scoped Classical
namespace Thomson18.Generation

variable {G : AdjTable} {S : Finset Vertex}
variable {i j k x y a b : Vertex}

namespace Mesh

def OutsideOn (G : AdjTable) (S : Finset Vertex) (P : Vertex → Prop) (i : Vertex) :=
  ∀ k, G i k = true → k ∉ S → P k

variable (m : Mesh G)
include m

theorem on_cycle (r : RingSet G S) {P : Vertex → Prop}
    (cl : ClosedOn G (support G \ S) P) (hi : i ∈ S) (hj : j ∈ S)
    (ij : G i j = true) (out : OutsideOn G S P i) : OutsideOn G S P j := by
  have t := r.2.1 j hj
  obtain ⟨k,ik,eq⟩ : ∃ k, i ≠ k ∧ hood G j ∩ S = {i,k} := by
    obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp t
    have h : i ∈ hood G j ∩ S := mem_inter.mpr ⟨hood_mem.mpr (m.rev ij),hi⟩
    rw [eq,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨_,ab,eq⟩
    · exact ⟨_,ab.symm,eq.trans (pair_comm _ _)⟩
  have jk : k ∈ hood G j := (mem_inter.mp (show k ∈ hood G j ∩ S by simp [eq])).1
  have conn := m.erase_linked (m.link j) (fun _ e => m.link_reg e) jk
  have inv (z) (hz : z ∈ (hood G j).erase k) (ne : z ≠ i) : z ∈ support G \ S :=
    mem_sdiff.mpr ⟨m.vertex (m.rev (hood_mem.mp (mem_erase.mp hz).2)),fun e => by
      have t := mem_inter.mpr ⟨(mem_erase.mp hz).2,e⟩
      rw [eq,mem_insert,mem_singleton] at t
      exact (mem_erase.mp hz).1 (t.resolve_left ne)⟩
  let Q (z : Vertex) := z = i ∨ P z
  have stable : ClosedOn G ((hood G j).erase k) Q := by
    intro z w hz hw zw q
    by_cases wi : w = i
    · exact Or.inl wi
    have a := inv _ hw wi
    refine Or.inr ?_
    by_cases zi : z = i
    · exact out w (zi ▸ zw) (mem_sdiff.mp a).2
    exact cl z w (inv _ hz zi) a zw (q.resolve_left zi)
  intro z jz hz
  have ki : k ∈ S := (mem_inter.mp (show k ∈ hood G j ∩ S by simp [eq])).2
  have zk : z ≠ k := fun z' => hz (z'.symm ▸ ki)
  exact (conn Q stable i (mem_erase.mpr ⟨ik,hood_mem.mpr (m.rev ij)⟩) (Or.inl rfl)
    z (mem_erase.mpr ⟨zk,hood_mem.mpr jz⟩)).resolve_left (fun e => hz (e.symm ▸ hi))

theorem reach_out (reg : RingSet G S) (ring : Linked G S) (conn : Linked G (support G))
    (hi : i ∈ S) {P : Vertex → Prop} (cl : ClosedOn G (support G \ S) P)
    (out : OutsideOn G S P i) : ∀ y ∈ support G \ S, P y := by
  have all (j) (hj : j ∈ S) : OutsideOn G S P j :=
    ring _ (fun _ _ a b e t => m.on_cycle reg cl a b e t) i hi out j hj
  have valid (z) (hz : z ∈ S) : z ∈ support G := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (hood G z ∩ S).card by rw [reg.2.1 z hz]; decide)
    exact m.vertex (hood_mem.mp (mem_inter.mp hw).1)
  let Q := fun i => i ∈ S ∨ P i
  have stable : ClosedOn G (support G) Q := by
    intro z w hz hw zw h
    by_cases ws : w ∈ S
    · exact Or.inl ws
    refine Or.inr ?_
    by_cases zs : z ∈ S
    · exact all z zs w zw ws
    exact cl _ _ (mem_sdiff.mpr ⟨hz,zs⟩) (mem_sdiff.mpr ⟨hw,ws⟩) zw (h.resolve_left zs)
  intro y hy
  exact (conn _ stable _ (valid _ hi) (Or.inl hi) y (mem_sdiff.mp hy).1).resolve_left
    (mem_sdiff.mp hy).2

end Mesh
end Thomson18.Generation

end

/-! A four-cycle in a triangulated map. -/
noncomputable section
open Thomson18.Queue (Vertex)
open Finset
open scoped Classical
namespace Thomson18.Generation

variable {G : AdjTable} {x y z w : Vertex}

structure Square (G : AdjTable) (x y z w : Vertex) : Prop where
  a : G x y = true
  b : G y z = true
  c : G z w = true
  d : G w x = true
  ac : G x z = false
  bd : G y w = false
  xz : x ≠ z
  yw : y ≠ w

def four (x y z w : Vertex) : Finset Vertex := {x,y,z,w}

namespace Square
variable (q : Square G x y z w)
include q

theorem rot (m : Mesh G) : Square G y z w x :=
  ⟨q.b,q.c,q.d,q.a,q.bd,(m.sym _ _).trans q.ac,q.yw,q.xz.symm⟩

theorem rotate_set : four x y z w = four y z w x := by
  ext i; simp [four,or_assoc,or_comm,or_left_comm]

theorem size (m : Mesh G) : (four x y z w).card = 4 := by
  simp [four,m.distinct q.a,m.distinct q.b,m.distinct q.c,(m.distinct q.d).symm,q.xz,q.yw]

theorem inside (m : Mesh G) : hood G x ∩ four x y z w = {y,w} := by
  ext i
  simp only [mem_inter,hood_mem,four,mem_insert,mem_singleton]
  exact ⟨fun ⟨e,t⟩ => by
    rcases t with f|f|f|f
    · exact False.elim (m.distinct e f.symm)
    · exact Or.inl f
    · rw [f,q.ac] at e; contradiction
    · exact Or.inr f,
    fun e => by rcases e with rfl|rfl <;> simp [q.a,m.rev q.d]⟩

theorem neighbors (m : Mesh G) : (hood G x ∩ four x y z w).card = 2 := by
  rw [q.inside m];simp [q.yw]

theorem none (m : Mesh G) {i j : Vertex} (hi : i ∈ four x y z w) (hj : j ∈ four x y z w)
    (ix : G i x = true) (xj : G x j = true) : G j i = false := by
  have a := mem_inter.mpr ⟨hood_mem.mpr (m.rev ix),hi⟩
  have b := mem_inter.mpr ⟨hood_mem.mpr xj,hj⟩
  rw [q.inside m,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first
    | exact m.loop _
    | exact q.bd
    | exact (m.sym _ _).trans q.bd

theorem ring (m : Mesh G) : RingSet G (four x y z w) := by
  have h (a b c d : Vertex) (t : Square G a b c d) (i : Vertex) (hi : i ∈ four a b c d) :
      (hood G i ∩ four a b c d).card = 2 ∧
        ∀ j ∈ four a b c d, ∀ k ∈ four a b c d, G j i = true → G i k = true → G k j = false := by
    simp only [four,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨t.neighbors m,fun _ h₁ _ h₂ => t.none m h₁ h₂⟩
    · rw [t.rotate_set]
      exact ⟨(t.rot m).neighbors m,fun _ h₁ _ h₂ => (t.rot m).none m h₁ h₂⟩
    · rw [t.rotate_set,(t.rot m).rotate_set]
      exact ⟨((t.rot m).rot m).neighbors m,fun _ h₁ _ h₂ => ((t.rot m).rot m).none m h₁ h₂⟩
    · rw [t.rotate_set,(t.rot m).rotate_set,((t.rot m).rot m).rotate_set]
      have r := ((t.rot m).rot m).rot m
      exact ⟨r.neighbors m,fun _ h₁ _ h₂ => r.none m h₁ h₂⟩
  exact ⟨⟨x, by simp [four]⟩, fun i hi => (h _ _ _ _ q i hi).1,
    fun j hj i hi k hk => (h _ _ _ _ q i hi).2 _ hj _ hk⟩

theorem conn (_m : Mesh G) : Linked G (four x y z w) := by
  intro P cl i hi pi j hj
  have a := cl x y (by simp [four]) (by simp [four]) q.a
  have b := cl y z (by simp [four]) (by simp [four]) q.b
  have c := cl z w (by simp [four]) (by simp [four]) q.c
  have d := cl w x (by simp [four]) (by simp [four]) q.d
  simp only [four,mem_insert,mem_singleton] at hi hj
  have px : P x := by
    rcases hi with rfl|rfl|rfl|rfl
    · exact pi
    · exact d (c (b pi))
    · exact d (c pi)
    · exact d pi
  rcases hj with rfl|rfl|rfl|rfl
  · exact px
  · exact a px
  · exact b (a px)
  · exact c (b (a px))

theorem split_at (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G) :
    ∃ P, ClosedOn G (support G \ four x y z w) P ∧
      ∃ i ∈ hood G x \ four x y z w, ∃ j ∈ hood G x \ four x y z w, P i ∧ ¬P j := by
  have hn := sep _ (q.ring m)
  unfold Linked at hn
  push Not at hn
  obtain ⟨P,cl,i,hi,pi,j,hj,pj⟩ := hn
  have cl' : ClosedOn G (support G \ four x y z w) (fun k => ¬P k) :=
    fun a b ha hb e np bp => np (cl _ _ hb ha (m.rev e) bp)
  have t (Q : Vertex → Prop) (h : ClosedOn G (support G \ four x y z w) Q)
      (k) (hk : k ∈ support G \ four x y z w) (n : ¬Q k) :
      ∃ i ∈ hood G x \ four x y z w, ¬ Q i := by
    by_contra he
    have e : Mesh.OutsideOn G (four x y z w) Q x :=
      fun y xy hy => Classical.byContradiction fun ny =>
        he ⟨y,mem_sdiff.mpr ⟨hood_mem.mpr xy,hy⟩,ny⟩
    exact n (m.reach_out (q.ring m) (q.conn m) sup (by simp [four]) h e k hk)
  obtain ⟨a,ha,pa⟩ := t _ cl' i hi (not_not.mpr pi)
  obtain ⟨b,hb,pb⟩ := t _ cl j hj pj
  exact ⟨P,cl,a,ha,b,hb,not_not.mp pa,pb⟩

end Square
end Thomson18.Generation

end

/-! Choose a contractible edge at a minimum-degree vertex.  In a
    link of length four or five one side of a separating chord is a
    singleton.  Its spoke would complete a forbidden small wheel. -/

noncomputable section
open Thomson18.Queue (Vertex)
open Finset
open scoped Classical
namespace Thomson18.Generation
variable {G : AdjTable} {x y z w a b c : Vertex}

theorem square_exhausts {i} (m : Mesh G) (q : Square G x y z w)
    (sub : four x y z w ⊆ hood G i) : hood G i = four x y z w := by
  have cl : ClosedOn G (hood G i) (· ∈ four x y z w) := by
    intro j k hj hk jk js
    have eq : hood G j ∩ four x y z w = hood G j ∩ hood G i :=
      eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) sub)
        (by rw [m.link_reg hj,(q.ring m).2.1 _ js])
    exact (mem_inter.mp (eq.symm ▸ (show k ∈ hood G j ∩ hood G i from
      mem_inter.mpr ⟨hood_mem.mpr jk,hk⟩))).2
  have xs : x ∈ four x y z w := by simp [four]
  exact Subset.antisymm (fun k hk => m.link i _ cl _ (sub xs) xs _ hk) sub

theorem center_four (m : Mesh G) (q : Square G x y z w)
    (xa : G x a = true) (ya : G y a = true) (za : G z a = true) (wa : G w a = true) :
    hood G a = four x y z w := by
  apply square_exhausts m q
  intro i hi
  rw [hood_mem]
  simp only [four,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> exact m.rev (by assumption)

theorem singleton_cut {S : Finset Vertex} (size : S.card ≤ 3) (P : Vertex → Prop)
    (i) (hi : i ∈ S) (j) (hj : j ∈ S) (pi : P i) (pj : ¬P j) :
    ∃ a ∈ S, ∀ k ∈ S, (P k ↔ P a) → k = a := by
  by_cases a : ∀ k ∈ S, (P k ↔ P i) → k = i
  · exact ⟨i,hi,a⟩
  push Not at a
  obtain ⟨k,hk,t,ki⟩ := a
  have pk := t.mpr pi
  refine ⟨j,hj,fun l hl e => ?_⟩
  by_contra ne
  have pl : ¬P l := mt e.mp pj
  have ij : i ≠ j := fun r => pj (r ▸ pi)
  have il : i ≠ l := fun r => pl (r ▸ pi)
  have kj : k ≠ j := fun r => pj (r ▸ pk)
  have kl : k ≠ l := fun r => pl (r ▸ pk)
  have sub : ({i,k,j,l} : Finset Vertex) ⊆ S :=
    insert_subset hi (insert_subset hk (insert_subset hj (singleton_subset_iff.mpr hl)))
  have card : ({i,k,j,l} : Finset Vertex).card = 4 := by
    simp [ki.symm,ij,il,kj,kl,Ne.symm ne]
  have := card_le_card sub
  omega

namespace Square
variable (q : Square G x y z w)
include q

theorem spoke (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (deg : (hood G x).card ≤ 5) (bad : ∀ i, G x i = true → ¬Mesh.Good G x i) :
    ∃ a b, Square G x a z b ∧ G y a = true ∧ G w a = true ∧ b ≠ y ∧ b ≠ w := by
  obtain ⟨P,cl,i,hi,j,hj,pi,pj⟩ := q.split_at m sup sep
  let S := hood G x \ four x y z w
  have size : S.card ≤ 3 := by
    have ht := card_sdiff_add_card_inter (hood G x) (four x y z w)
    rw [q.neighbors m] at ht
    unfold S;omega
  obtain ⟨a,ha,uniq⟩ := singleton_cut size P _ hi _ hj pi pj
  have xa := hood_mem.mp (mem_sdiff.mp ha).1
  have as' := (mem_sdiff.mp ha).2
  have am : a ∈ support G \ four x y z w := mem_sdiff.mpr ⟨m.vertex (m.rev xa),as'⟩
  have sub : hood G a ∩ hood G x ⊆ hood G x ∩ four x y z w := by
    intro k hk
    have ak := hood_mem.mp (mem_inter.mp hk).1
    refine mem_inter.mpr ⟨(mem_inter.mp hk).2,?_⟩
    by_contra kn
    have hm : k ∈ support G \ four x y z w := mem_sdiff.mpr ⟨m.vertex (m.rev ak),kn⟩
    have eq : P k ↔ P a := ⟨cl k a hm am (m.rev ak),cl a k am hm ak⟩
    exact m.distinct ak (uniq k (mem_sdiff.mpr ⟨(mem_inter.mp hk).2,kn⟩) eq).symm
  have hx : hood G a ∩ hood G x = {y,w} := by
    exact (eq_of_subset_of_card_le sub (by rw [q.neighbors m,m.adj _ _ (m.rev xa)])).trans (q.inside m)
  have ya := m.rev (hood_mem.mp (mem_inter.mp (show y ∈ hood G a ∩ hood G x by simp [hx])).1)
  have wa := m.rev (hood_mem.mp (mem_inter.mp (show w ∈ hood G a ∩ hood G x by simp [hx])).1)
  have sq : ∃ u v, Square G x a u v := by
    have t := mt (fun p => (show Mesh.Good G x a from ⟨xa,p⟩)) (bad a xa)
    push Not at t
    obtain ⟨v,u,va,ux,xv,av,xu,au,vu⟩ := t
    exact ⟨u,v,xa,au,m.rev (Bool.eq_true_of_not_eq_false vu),m.rev xv,xu,av,ux.symm,va.symm⟩
  obtain ⟨c,b,r⟩ := sq
  have by' : b ≠ y := fun e => Bool.false_ne_true (r.bd.symm.trans (m.rev (e.symm ▸ ya)))
  have bw : b ≠ w := fun e => Bool.false_ne_true (r.bd.symm.trans (m.rev (e.symm ▸ wa)))
  have bs : b ∈ S := by
    refine mem_sdiff.mpr ⟨hood_mem.mpr (m.rev r.d),?_⟩
    have bz : b ≠ z := fun e => Bool.false_ne_true (q.ac.symm.trans (e ▸ m.rev r.d))
    simp [four,by',bw,bz,m.distinct r.d]
  have cz : c = z := by
    by_contra cn
    have cy : c ≠ y := fun e => Bool.false_ne_true (r.ac.symm.trans (e.symm ▸ q.a))
    have cw : c ≠ w := fun e => Bool.false_ne_true (r.ac.symm.trans (e.symm ▸ m.rev q.d))
    have cm : c ∈ support G \ four x y z w :=
      mem_sdiff.mpr ⟨m.vertex r.c,by simp [four,r.xz.symm,cy,cw,cn]⟩
    have bm := mem_sdiff.mpr ⟨m.vertex r.d,(mem_sdiff.mp bs).2⟩
    have eq : P b ↔ P a :=
      ⟨fun h => cl _ _ cm am (m.rev r.b) (cl _ _ bm cm (m.rev r.c) h),
       fun h => cl _ _ cm bm r.c (cl _ _ am cm r.b h)⟩
    exact r.yw (uniq _ bs eq).symm
  subst c
  exact ⟨a,b,r,ya,wa,by',bw⟩

end Square
end Thomson18.Generation

end

/-! In a mesh with more than six vertices a minimum-degree vertex
    of degree four or five has a contractible spoke. -/
noncomputable section
open Thomson18.Queue (Vertex)
open Finset
open scoped Classical
namespace Thomson18.Generation
variable {G : AdjTable} {x y z w a b : Vertex}

theorem orbit_six (m : Mesh G) (sup : Linked G (support G))
    (q : Square G x y z w) (r : Square G x a z b)
    (ya : G y a = true) (wa : G w a = true) (by' : b ≠ y) (bw : b ≠ w)
    (deg : (hood G x).card ≤ 4) : (support G).card ≤ 6 := by
  have ay := (m.distinct ya).symm
  have aw := (m.distinct wa).symm
  have eq : hood G x = four y a w b := by
    have sz : (four y a w b).card = 4 := by
      simp [four,ay.symm,q.yw,by'.symm,aw,r.yw,bw.symm]
    have sub : four y a w b ⊆ hood G x := by
      intro i hi
      rw [hood_mem];simp only [four,mem_insert,mem_singleton] at hi
      rcases hi with k|k|k|k
      · rw [k];exact q.a
      · rw [k];exact r.a
      · rw [k];exact m.rev q.d
      · rw [k];exact m.rev r.d
    exact (eq_of_subset_of_card_le sub (deg.trans sz.ge)).symm
  have hb : hood G b ∩ hood G x = {y,w} := by
    have sub : hood G b ∩ hood G x ⊆ {y,w} := by
      intro i hi
      obtain ⟨bi,xi⟩ := mem_inter.mp hi
      have ne := m.distinct (hood_mem.mp bi)
      have no : a ≠ i := fun e => Bool.false_ne_true (r.bd.symm.trans (e.symm ▸ m.rev (hood_mem.mp bi)))
      rw [eq] at xi
      simpa [four,Ne.symm ne,Ne.symm no] using xi
    exact eq_of_subset_of_card_le sub (by simp [m.adj _ _ r.d,q.yw])
  have by1 := hood_mem.mp (mem_inter.mp (show y ∈ hood G b ∩ hood G x by simp [hb])).1
  have bw1 := hood_mem.mp (mem_inter.mp (show w ∈ hood G b ∩ hood G x by simp [hb])).1
  have ring : Square G y a w b := ⟨ya,m.rev wa,m.rev bw1,by1,q.bd,r.bd,q.yw,r.yw⟩
  have ez := center_four m ring q.b r.b (m.rev q.c) (m.rev r.c)
  have ea := center_four m q r.a ya (m.rev r.b) wa
  have eb := center_four m q (m.rev r.d) (m.rev by1) r.c (m.rev bw1)
  have ey := center_four m r q.a (m.rev ya) (m.rev q.b) by1
  have ew := center_four m r (m.rev q.d) (m.rev wa) q.c bw1
  let S := insert x (insert z (four y a w b))
  have cl : ClosedOn G (support G) (· ∈ S) := by
    intro i j _ _ ij hi
    have ji := hood_mem.mpr ij
    simp only [S,four,mem_insert,mem_singleton] at hi ⊢
    rcases hi with f|f|f|f|f|f <;> rw [f] at ji <;>
      simp only [eq,ez,ea,eb,ey,ew,four,mem_insert,mem_singleton] at ji <;> tauto
  have sub : support G ⊆ S := fun j hj => sup _ cl x (m.vertex q.a) (by simp [S]) _ hj
  have ht := (card_le_card sub).trans (card_insert_le _ _)
  have he := card_insert_le z (four y a w b)
  rw [ring.size m] at he
  omega

theorem Mesh.contract (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ u v a b, Contractible G u v a b := by
  obtain ⟨x,hx,lo⟩ := exists_min_image (support G) (fun i => (hood G i).card)
    (card_pos.mp (by omega))
  have deg : (hood G x).card ≤ 5 := by
    by_contra h
    have le := sum_le_sum (s := support G)
      (fun i hi => show 6 ≤ (hood G i).card from le_trans (by omega) (lo i hi))
    rw [sum_const,smul_eq_mul] at le
    omega
  obtain ⟨y,xy⟩ := mem_support.mp hx
  by_contra hbad
  have bad (i) (e : G x i = true) : ¬ Mesh.Good G x i :=
    fun h => hbad ⟨_,_,m.contract_of_good h⟩
  have non : ¬(∀ i j, i ≠ y → j ≠ x → G x i = true → G y i = false →
      G x j = false → G y j = true → G i j = false) := fun k => bad y xy ⟨xy,k⟩
  push Not at non
  obtain ⟨w,z,wy,zx,xw,yw,xz,yz,nw⟩ := non
  have q : Square G x y z w :=
    ⟨xy,yz,m.rev (Bool.eq_true_of_not_eq_false nw),m.rev xw,xz,yw,zx.symm,wy.symm⟩
  obtain ⟨a,b,r,ya,wa,by',bw⟩ := q.spoke m sup sep deg bad
  have ea := center_four m q r.a ya (m.rev r.b) wa
  have dl := lo a (m.vertex r.b)
  rw [ea,q.size m] at dl
  exact (not_le.mpr hn) (orbit_six m sup q r ya wa by' bw dl)

end Thomson18.Generation

end

/-! Base of the split induction. A six-vertex graph with the given
degree sum is the complete graph minus a perfect matching. -/
noncomputable section
namespace Thomson18.Generation
open Thomson18.Queue (Vertex)
open Finset
open scoped Classical
namespace Base
variable {G : AdjTable}

def miss (G : AdjTable) (x : Vertex) := support G \ hood G x

structure Six (G : AdjTable) : Prop where
  graph : Mesh G
  size : (support G).card = 6
  deg : ∀ x ∈ support G, (hood G x).card = 4

theorem six_of_sum (m : Mesh G) (n : (support G).card = 6)
    (w : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) : Six G :=
  have h : (∑ _ ∈ support G, (4:ℕ)) = ∑ i ∈ support G, (hood G i).card := by
    rw [sum_const, smul_eq_mul]
    omega
  ⟨m, n, fun i hi => ((sum_eq_sum_iff_of_le m.min).mp h i hi).symm⟩

variable (m : Six G) {x y z : Vertex}
include m

theorem misses (hx : x ∈ support G) : (miss G x).card = 2 :=
  have hs : hood G x ⊆ support G :=
    fun _ hj => mem_support.mpr ⟨_,(m.graph.sym _ _).trans (hood_mem.mp hj)⟩
  by rw [miss,card_sdiff_of_subset hs,m.size,m.deg x hx]

theorem self_mem (hx : x ∈ support G) : x ∈ miss G x :=
  mem_sdiff.mpr ⟨hx, fun e => Bool.false_ne_true ((m.graph.loop _).symm.trans (hood_mem.mp e))⟩

theorem same (hx : x ∈ support G) (hy : y ∈ miss G x) : miss G y = miss G x :=
  have hs := (mem_sdiff.mp hy).1
  if e : x = y then by rw [e]
  else
    have f : x ∈ miss G y :=
      mem_sdiff.mpr ⟨hx, fun h => (mem_sdiff.mp hy).2
        (hood_mem.mpr ((m.graph.sym _ _).trans (hood_mem.mp h)))⟩
    have eq : ∀ S : Finset Vertex, S.card = 2 → x ∈ S → y ∈ S → S = {x,y} :=
      fun _ h hx hy => (eq_of_subset_of_card_le
        (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [h,e])).symm
    (eq _ (misses m hs) f (self_mem m hs)).trans
      (eq _ (misses m hx) (self_mem m hx) hy).symm

theorem disjoint_of_distinct (hx : x ∈ support G) (hy : y ∈ support G)
    (hn : y ∉ miss G x) : Disjoint (miss G x) (miss G y) :=
  Finset.disjoint_left.mpr fun _ ha hb => hn
    (((same m hy hb).symm.trans (same m hx ha)) ▸ self_mem m hy)

theorem centers : ∃ p : Fin 3 → Vertex, (∀ i, p i ∈ support G) ∧
    ∀ i j, i ≠ j → Disjoint (miss G (p i)) (miss G (p j)) :=
  let ⟨x,hx⟩ := card_pos.mp (show 0 < (support G).card by rw [m.size]; decide)
  let ⟨y,hy,hny⟩ := exists_mem_notMem_of_card_lt_card
    (show (miss G x).card < (support G).card by rw [misses m hx,m.size];decide)
  have hxy := disjoint_of_distinct m hx hy hny
  have h : (miss G x ∪ miss G y).card < (support G).card := by
    rw [card_union_of_disjoint hxy,misses m hx,misses m hy,m.size]
    decide
  let ⟨z,hz,hnz⟩ := exists_mem_notMem_of_card_lt_card h
  have hxz := disjoint_of_distinct m hx hz (fun e => hnz (mem_union_left _ e))
  have hyz := disjoint_of_distinct m hy hz (fun e => hnz (mem_union_right _ e))
  ⟨![x,y,z], by intro i; fin_cases i <;> assumption, by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy,hxy.symm,hxz,hxz.symm,hyz,hyz.symm]⟩


def active (p : Fin 3 × Bool) : Vertex := ⟨2*p.1.val + p.2.toNat,
  by have := p.1.isLt; cases p.2 <;> simp <;> omega⟩

omit m in
theorem inj_active : Function.Injective active :=
  show ∀ ⦃a b⦄, active a = active b → a = b by decide

omit m in
theorem active_lt (i : Fin 3 × Bool) : (active i).val < 6 :=
  (show ∀ j, (active j).val < 6 by decide) i

omit m in
theorem active_pairs (i j : Fin 3 × Bool) :
    octahedral (active i) (active j) = true ↔ i.1 ≠ j.1 :=
  (show ∀ i j, octahedral (active i) (active j) = true ↔ i.1 ≠ j.1 by decide) i j

theorem index_pair : ∃ f : Fin 3 × Bool → Vertex,
    Function.Injective f ∧ (∀ i, f i ∈ support G) ∧
    ∀ i j, G (f i) (f j) = true ↔ i.1 ≠ j.1 :=
  let ⟨p,hp,dis⟩ := centers m
  have choose : ∀ i, ∃ g : Bool → Vertex, Function.Injective g ∧ ∀ j, g j ∈ miss G (p i) :=
    fun i =>
      let ⟨x,y,ne,e⟩ := card_eq_two.mp (misses m (hp i))
      ⟨fun j => if j then x else y,
        fun a b => by cases a <;> cases b <;> simp [ne,ne.symm],
        fun j => by cases j <;> simp [e]⟩
  let f := fun a : Fin 3 × Bool => (choose a.1).choose a.2
  have hit (a : Fin 3 × Bool) : f a ∈ miss G (p a.1) := (choose a.1).choose_spec.2 a.2
  have fs (a) : f a ∈ support G := (mem_sdiff.mp (hit a)).1
  have eq (a b : Fin 3 × Bool) (e : f a = f b) : a.1 = b.1 :=
    Classical.byContradiction fun n =>
      (disjoint_left.mp (dis _ _ n)) (hit a) (e.symm ▸ hit b)
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have hi : i = j := eq _ _ e
    subst j
    exact congrArg (Prod.mk i) ((choose i).choose_spec.1 e)
  have iff (a b : Fin 3 × Bool) : f b ∈ miss G (f a) ↔ a.1 = b.1 :=
    (show f b ∈ miss G (f a) ↔ f b ∈ miss G (p a.1) by rw [same m (hp _) (hit a)]).trans
      ⟨fun h => Classical.byContradiction fun n => disjoint_left.mp (dis _ _ n) h (hit b),
       fun h => by rw [h]; exact hit b⟩
  ⟨f, inj, fs, fun a b => by
    simp only [miss, mem_sdiff, fs, true_and, hood_mem] at iff
    exact (not_not.symm.trans (not_congr (iff a b)))⟩


theorem identify : Same octahedral G :=
  let ⟨g,hg,hs,adj⟩ := index_pair m
  let ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair active g inj_active hg
  have im : univ.image g = support G :=
    eq_of_subset_of_card_le (fun _ hi => by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact hs j)
      (by rw [m.size,card_image_of_injective _ hg,card_univ];decide)
  have from_active (i : Vertex) (h : σ i ∈ support G) : ∃ j, active j = i :=
    let ⟨j,_,hj⟩ := mem_image.mp (show σ i ∈ univ.image g by rwa [im])
    ⟨j,σ.injective ((hσ j).trans hj)⟩
  have from_index (i : Vertex) (hi : i.val < 6) : ∃ j, active j = i :=
    (show ∀ k : Vertex, k.val < 6 → ∃ j, active j = k by decide) i hi
  have e (i j) : octahedral i j = G (σ i) (σ j) := by
    apply Bool.eq_iff_iff.mpr
    exact
      have both (ex : ∃ a, active a = i) (ey : ∃ b, active b = j) :
          octahedral i j = true ↔ G (σ i) (σ j) = true :=
        let ⟨a,ea⟩ := ex
        let ⟨b,eb⟩ := ey
        by rw [← ea, ← eb, hσ, hσ, active_pairs, adj]
      ⟨fun h =>
          have hv := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
          (both (from_index _ (Nat.blt_eq.mp hv.1)) (from_index _ (Nat.blt_eq.mp hv.2))).mp h,
        fun h => (both (from_active _ (mem_support.mpr ⟨_, h⟩))
          (from_active _ (mem_support.mpr ⟨_, (m.graph.sym _ _).trans h⟩))).mpr h⟩
  ⟨σ,e⟩

end Base
end Thomson18.Generation

end
