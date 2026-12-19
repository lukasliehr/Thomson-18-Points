import T18.DrawingEmbedGroups

/-!
Projection of a preferred inverse split onto a pivot neighbourhood.
A grant excludes a possible centre of its three old neighbours. Its
support consists of the centre and the two common neighbours of the
centre and pivot. One grant can be used for every covered centre.
-/

noncomputable section
open Thomson18.Queue (Vertex vertex allV allV_sound)
open Finset
open scoped Classical
namespace Thomson18.Generation.Priority.Projection
open Group (first_eq row_delta fixed_row)

variable {G H : AdjTable} {u v a b w z : Vertex}

def share (G : AdjTable) (i j : Vertex) (f : Vertex → ℕ) :=
  sumV fun k => if G i k && G j k then f k else 0

def hit (G : AdjTable) (i z w : Vertex) :=
  share G i z (fun k => (G w k).toNat)

def amount (G : AdjTable) (i z : Vertex) :=
  degree G i + 2 + degree G z + share G i z (degree G)

def grant (G : AdjTable) (i w z : Vertex) : Bool :=
  (w != i) && !G i w && Nat.beq (degree G w) 4 &&
  Nat.blt (first G w + hit G i z w) (amount G i z)

def group (G : AdjTable) (i : Vertex) (cards : List Vertex) : Bool :=
  allV fun z => !G i z || cards.any fun w => grant G i w z

theorem share_eq (G : AdjTable) (i j : Vertex) (f : Vertex → ℕ) :
    share G i j f = ∑ k ∈ hood G i ∩ hood G j, f k :=
  have e : hood G i ∩ hood G j = univ.filter (fun k => (G i k && G j k) = true) :=
    Finset.ext fun k => by simp
  by rw [share,sumV_eq,e,sum_filter]

theorem hit_eq (G : AdjTable) (i z w : Vertex) :
    hit G i z w = ((hood G w).filter fun j => j ∈ hood G i ∩ hood G z).card :=
  have h (k : Vertex) : (G w k).toNat = if k ∈ hood G w then 1 else 0 := by
    cases e : G w k <;> simp [e]
  calc
    _ = ∑ k ∈ hood G i ∩ hood G z, (G w k).toNat := share_eq _ _ _ _
    _ = ((hood G i ∩ hood G z).filter fun k => k ∈ hood G w).card := by
      simp only [h,sum_boole,Nat.cast_id]
    _ = _ := congrArg card (Finset.ext fun j => by simp only [mem_filter,and_comm])

/-- The three neighbours other than the contracting endpoint are the
two shared vertices and a unique exclusive vertex. -/
theorem three (c : Contractible H u v a b) (du : degree H u = 4)
    (zu : H u z = true) (zv : z ≠ v) (vz : H v z = false) :
    (hood H u).erase v = {z,a,b} :=
  have ne : ¬ (z = a ∨ z = b) :=
    fun e => Bool.false_ne_true (vz.symm.trans (c.marker e).2.2.2)
  have sz : ((hood H u).erase v).card = 3 := by
    rw [card_erase_of_mem (hood_mem.mpr c.edge),← degree_eq,du]
  have sub : ({z,a,b} : Finset Vertex) ⊆ (hood H u).erase v :=
    fun j hj => (mem_insert.mp hj).elim
      (fun e => e.symm ▸ mem_erase.mpr ⟨zv,hood_mem.mpr zu⟩)
      (fun e =>
        have t := c.marker ((show j = a ∨ j = b from by simpa using e))
        mem_erase.mpr ⟨t.2.1,hood_mem.mpr t.2.2.1⟩)
  (eq_of_subset_of_card_le sub (by simp [sz,(not_or.mp ne).1,(not_or.mp ne).2,c.ab])).symm

theorem old_common (m : Mesh H) (c : Contractible H u v a b) (du : degree H u = 4)
    (uz : H u z = true) (zv : z ≠ v) (vz : H v z = false) :
    hood H u ∩ hood H z = {a,b} :=
  have sub : hood H u ∩ hood H z ⊆ {a,b} := fun j hj =>
    have ⟨hu,hz⟩ := mem_inter.mp hj
    have jv : j ≠ v := fun e => Bool.false_ne_true (vz.symm.trans (m.rev (e ▸ hood_mem.mp hz)))
    have jz : j ≠ z := fun e => m.distinct (hood_mem.mp hz) e.symm
    have he : j ∈ ({z,a,b} : Finset Vertex) :=
      three c du uz zv vz ▸ mem_erase.mpr ⟨jv,hu⟩
    (mem_insert.mp he).resolve_left jz
  eq_of_subset_of_card_le sub (by rw [m.adj _ _ uz,card_pair c.ab])

theorem new_common (m : Mesh H) (c : Contractible H u v a b) (du : degree H u = 4)
    (uz : H u z = true) (zv : z ≠ v) (vz : H v z = false) :
    hood (merge H u v) u ∩ hood (merge H u v) z = {a,b} :=
  have zu : z ≠ u := (m.distinct uz).symm
  have eq := old_common m c du uz zv vz
  have keep (j : Vertex) (e : j = a ∨ j = b) : merge H u v z j = true :=
    have t := c.marker e
    have mem : j ∈ hood H u ∩ hood H z := by simpa [eq] using e
    (c.merge_off zu zv t.1 t.2.1).trans (hood_mem.mp (mem_inter.mp mem).2)
  (c.merge_mesh m).extension (c.merged_neighbor.mpr ⟨zu,zv,.inl uz⟩)
    c.mark_a (keep a (.inl rfl)) c.mark_b (keep b (.inr rfl)) c.ab

theorem pivot_eq (m : Mesh H) (c : Contractible H u v a b) (du : degree H u = 4)
    (uz : H u z = true) (zv : z ≠ v) (vz : H v z = false) :
    amount (merge H u v) u z = first H u :=
  have e := three c du uz zv vz
  have ne : z ∉ ({a,b} : Finset Vertex) := fun hz =>
    have h : z = a ∨ z = b := by simpa using hz
    Bool.false_ne_true (vz.symm.trans (c.marker h).2.2.2)
  have ef : ((hood H u).erase v).filter (fun j => j = a ∨ j = b) = {a,b} := by
    ext j
    simp only [mem_filter,mem_insert,mem_singleton]
    exact ⟨And.right,fun h =>
      have t := c.marker h
      ⟨mem_erase.mpr ⟨t.2.1,hood_mem.mpr t.2.2.1⟩,h⟩⟩
  have adj := row_delta c (s := (hood H u).erase v)
    (fun h => m.distinct (hood_mem.mp (mem_erase.mp h).2) rfl) (notMem_erase v _)
  have deg : degree (merge H u v) u + 4 = degree H u + degree H v :=
    by simpa only [degree_eq] using c.head_size
  have hv := sum_erase_add (hood H u) (degree H) (hood_mem.mpr c.edge)
  by
    rw [ef,card_pair c.ab,e,sum_insert ne,sum_insert ne] at adj
    rw [e,sum_insert ne] at hv
    rw [amount,share_eq,new_common m c du uz zv vz,first_eq]
    omega

theorem outside_eq (c : Contractible H u v a b) (wu : w ≠ u)
    (dw : degree (merge H u v) w = 4) (out : merge H u v u w = false)
    (hz : hood (merge H u v) u ∩ hood (merge H u v) z = {a,b}) :
    first (merge H u v) w + hit (merge H u v) u z w = first H w :=
  have ⟨un,vn,eq⟩ := fixed_row c wu dw out
  by
    rw [first_eq,first_eq,hit_eq,hz,eq,row_delta c un vn]
    simp only [mem_insert,mem_singleton]

theorem excludes (m : Mesh H) (c : Contractible H u v a b) (best : Best false H u v)
    (uz : H u z = true) (zv : z ≠ v) (vz : H v z = false)
    (bad : grant (merge H u v) u w z = true) : False :=
  have ⟨⟨⟨ne,no⟩,dw⟩,lt⟩ := (show ((w ≠ u ∧ merge H u v u w = false) ∧
      degree (merge H u v) w = 4) ∧
      first (merge H u v) w + hit (merge H u v) u z w < amount (merge H u v) u z from by
    simpa only [grant,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',Nat.beq_eq,Nat.blt_eq] using bad)
  have hw := (Group.witness_bound c ne dw no).1
  have wactive : w ∈ support H :=
    have ⟨i,hi⟩ := card_pos.mp (by rw [← degree_eq,hw];decide : 0 < (hood H w).card)
    mem_support.mpr ⟨i,hood_mem.mp hi⟩
  have minU : 4 ≤ degree H u := by rw [degree_eq]; exact m.min u (m.vertex c.edge)
  have ⟨du,rate⟩ := best.1 w wactive
  have top : degree H u = 4 := by omega
  have h₁ := pivot_eq m c top uz zv vz
  have h₂ := outside_eq c ne dw no (new_common m c top uz zv vz)
  (rate (top.trans hw.symm)).not_gt (primary_lt (by omega : degree H w ≤ 11) (by omega))

#print axioms excludes
end Thomson18.Generation.Priority.Projection

