import T18.DrawingEmbedShort

/-!
# C07. A single exclusion for all splits of a link

Inspired by the shared masked projections in Lukas Liehr's
N16/Graph/Turbo/Prune.lean. The 18-site state is a contraction
predecessor. Only the two selected vertices, their degrees and their
neighbourhoods are needed to reject every inverse split at the pivot.
No hypothesis about a specific cyclic link order is used.
-/

noncomputable section
open Thomson18.Queue (Vertex)
open Finset
open scoped Classical
namespace Thomson18.Generation.Priority.Group

variable {G H : AdjTable} {u v a b w : Vertex}

def common (G : AdjTable) (u w : Vertex) :=
  sumV fun i => (G u i && G w i).toNat

def loss (G : AdjTable) (u : Vertex) (k : ℕ) :=
  localSum G (fun j => k - degree G j) u

/-- One 4-valent comparison vertex w and a lower price k for each of
three distinct neighbours of the contracted pivot. -/
def blocked (G : AdjTable) (u w : Vertex) (k : ℕ) : Bool :=
  (w != u) && !G u w && Nat.beq (degree G w) 4 &&
  Nat.blt (first G w + min 2 (common G u w) + loss G u k)
    (degree G u + 2 + 3*k)

theorem first_eq (G : AdjTable) (u : Vertex) :
    first G u = ∑ i ∈ hood G u, degree G i :=
  by rw [first,localSum,sumV_eq,hood,sum_filter]

theorem loss_eq (G : AdjTable) (u : Vertex) (k : ℕ) :
    loss G u k = ∑ i ∈ hood G u, (k - degree G i) :=
  by rw [loss,localSum,sumV_eq,hood,sum_filter]

theorem common_eq (G : AdjTable) (u w : Vertex) :
    common G u w = (hood G u ∩ hood G w).card := by
  have eq (i) : (G u i && G w i).toNat =
      if i ∈ hood G u ∩ hood G w then 1 else 0 :=
    by cases hu : G u i <;> cases hw : G w i <;> simp [hu,hw]
  rw [common,sumV_eq]
  exact (sum_congr rfl fun i _ => eq i).trans (by
    rw [sum_boole,Nat.cast_id]
    exact congrArg card (Finset.ext fun _ => by simp only [mem_filter,mem_univ,true_and]))

theorem threshold (G : AdjTable) (u : Vertex) (k : ℕ) {s : Finset Vertex}
    (hs : s ⊆ hood G u) (card : s.card = 3) :
    3*k ≤ (∑ i ∈ s, degree G i) + loss G u k :=
  calc
    _ = ∑ _i ∈ s, k := by simp [card]
    _ ≤ ∑ i ∈ s, (degree G i + (k - degree G i)) :=
      sum_le_sum fun _ _ => by omega
    _ ≤ _ := by
      rw [sum_add_distrib,loss_eq]
      exact Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)) _

theorem row_delta (c : Contractible H u v a b) {s : Finset Vertex}
    (hu : u ∉ s) (hv : v ∉ s) :
    (∑ i ∈ s, degree H i) = (∑ i ∈ s, degree (merge H u v) i) +
      (s.filter fun i => i = a ∨ i = b).card :=
  have eq (i) (hi : i ∈ s) : degree H i =
      degree (merge H u v) i + (if i = a ∨ i = b then 1 else 0) :=
    by
      rw [degree_eq,degree_eq]
      exact (c.row_size (fun e => hu (e ▸ hi)) (fun e => hv (e ▸ hi))).symm
  by simpa only [sum_add_distrib,sum_boole,Nat.cast_id] using sum_congr (s₁ := s) rfl eq

theorem pivot_bound (c : Contractible H u v a b) (du : degree H u = 4) (k : ℕ) :
    degree (merge H u v) u + 2 + 3*k ≤ first H u + loss (merge H u v) u k :=
  let s := (hood H u).erase v
  have hv : v ∈ hood H u := hood_mem.mpr c.edge
  have hu : u ∉ s := fun e => Bool.false_ne_true
    ((c.loop u).symm.trans (hood_mem.mp (mem_erase.mp e).2))
  have hs : s ⊆ hood (merge H u v) u :=
    by rw [c.merged_head]; exact subset_union_left
  have size : s.card = 3 := by simp [s,card_erase_of_mem hv,←degree_eq,du]
  have eq : (s.filter fun i => i = a ∨ i = b) = {a,b} := by
    ext j
    rw [mem_filter,mem_insert,mem_singleton]
    exact ⟨And.right,fun e =>
      have z := c.marker e
      ⟨mem_erase.mpr ⟨z.2.1,hood_mem.mpr z.2.2.1⟩,e⟩⟩
  have adjust := row_delta c hu (notMem_erase v _)
  have amount : first H u = degree H v + ∑ i ∈ s, degree H i :=
    by rw [first_eq,add_comm]; exact (sum_erase_add _ (degree H) hv).symm
  have deg : degree (merge H u v) u + 4 = degree H u + degree H v :=
    by simpa only [degree_eq] using c.head_size
  have cost := threshold (merge H u v) u k hs size
  by
    rw [eq,card_pair c.ab] at adjust
    omega

theorem fixed_row (c : Contractible H u v a b) (wu : w ≠ u)
    (dw : degree (merge H u v) w = 4) (out : merge H u v u w = false) :
    u ∉ hood H w ∧ v ∉ hood H w ∧ hood (merge H u v) w = hood H w :=
  have sup : w ∈ support (merge H u v) :=
    have ⟨i,hi⟩ := card_pos.mp (by rw [← degree_eq,dw];decide : 0 < (hood (merge H u v) w).card)
    mem_support.mpr ⟨i,hood_mem.mp hi⟩
  have wv : w ≠ v := fun e => Contractible.merged_deleted (e ▸ sup)
  have hn : ¬(H u w = true ∨ H v w = true) :=
    fun p => Bool.false_ne_true (out.symm.trans (c.merged_neighbor.mpr ⟨wu,wv,p⟩))
  have un : u ∉ hood H w := fun e => hn (Or.inl ((c.sym _ _).trans (hood_mem.mp e)))
  have vn : v ∉ hood H w := fun e => hn (Or.inr ((c.sym _ _).trans (hood_mem.mp e)))
  have ident (j) (hj : j ∈ hood H w) : fold u v j = id j := if_neg (show j ≠ v from fun e => vn (e ▸ hj))
  ⟨un,vn,(c.merged_row wu wv).trans ((image_congr ident).trans image_id)⟩

theorem witness_bound (c : Contractible H u v a b) (wu : w ≠ u)
    (dw : degree (merge H u v) w = 4) (out : merge H u v u w = false) :
    degree H w = 4 ∧ first H w ≤
      first (merge H u v) w + min 2 (common (merge H u v) u w) :=
  have ⟨un,vn,eq⟩ := fixed_row c wu dw out
  let t := (hood H w).filter fun i => i = a ∨ i = b
  have sub : t ⊆ {a,b} := fun _ hi => by simpa using (mem_filter.mp hi).2
  have sub' : t ⊆ hood (merge H u v) u ∩ hood (merge H u v) w :=
    fun j hj =>
      have ⟨hj',e⟩ := mem_filter.mp hj
      have h₁ : j ∈ hood (merge H u v) u :=
        e.elim (fun z => z.symm ▸ hood_mem.mpr c.mark_a) (fun z => z.symm ▸ hood_mem.mpr c.mark_b)
      mem_inter.mpr ⟨h₁,eq.symm ▸ hj'⟩
  have ha : t.card ≤ 2 := (card_le_card sub).trans_eq (card_pair c.ab)
  have hb := card_le_card sub'
  ⟨by rw [degree_eq,← eq,←degree_eq,dw],
   by
     rw [first_eq,first_eq,eq,row_delta c un vn,common_eq]
     exact Nat.add_le_add_left (le_min ha hb) _⟩

theorem excludes (m : Mesh H) (c : Contractible H u v a b) (best : Best false H u v)
    {k : ℕ} (bad : blocked (merge H u v) u w k = true) : False :=
  have ⟨⟨⟨ne,no⟩,dw⟩,lt⟩ := (show ((w ≠ u ∧ merge H u v u w = false) ∧
      degree (merge H u v) w = 4) ∧
      first (merge H u v) w + min 2 (common (merge H u v) u w) + loss (merge H u v) u k <
        degree (merge H u v) u + 2 + 3*k from by
    simpa only [blocked,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',Nat.beq_eq,Nat.blt_eq] using bad)
  have ⟨hw,bound⟩ := witness_bound c ne dw no
  have wactive : w ∈ support H :=
    have ⟨i,hi⟩ := card_pos.mp (by rw [← degree_eq,hw];decide : 0 < (hood H w).card)
    mem_support.mpr ⟨i,hood_mem.mp hi⟩
  have minU : 4 ≤ degree H u := by rw [degree_eq]; exact m.min u (m.vertex c.edge)
  have ⟨du,rate⟩ := best.1 w wactive
  have top : degree H u = 4 := by omega
  have hb := pivot_bound c top k
  (rate (top.trans hw.symm)).not_gt (primary_lt (by omega : degree H w ≤ 11) (by omega))

#print axioms excludes
end Thomson18.Generation.Priority.Group

