import T18.DrawingEmbedBatches

/-!
Canonical vertex choice for inverse splits. The proof constructs a
contractible edge at *any* minimum-degree vertex. This allows a secondary
score on the whole neighbourhood, followed by a third comparison among
the contractible spokes at that vertex.
-/
noncomputable section
open Thomson18.Queue (Vertex allPairs allPairs_sound)
open Thomson18.Drawing Finset
open scoped Classical
namespace Thomson18.Generation.Priority

variable {G H : AdjTable} {u v x : Vertex}

def degree (G : AdjTable) (x : Vertex) : ℕ := sumV fun y => (G x y).toNat

theorem degree_eq (G : AdjTable) (x : Vertex) : degree G x = (hood G x).card := by
  rw [degree,sumV_eq]
  simpa [hood] using (show (∑ y, (G x y).toNat) =
      ∑ y, if G x y then 1 else 0 from
    sum_congr rfl fun y _ => by cases h : G x y <;> rfl)

def localSum (G : AdjTable) (f : Vertex → ℕ) (x : Vertex) : ℕ :=
  sumV fun y => if G x y then f y else 0

def first (G : AdjTable) := localSum G (degree G)

/-- Compare sum of adjacent degrees, sum of their squares, then a
second-neighbour sum. All three are transported exactly by a permutation. -/
def signature (G : AdjTable) (x : Vertex) : ℕ :=
  2^24 * first G x + 2^12 * localSum G (fun i => degree G i ^ 2) x +
    localSum G (first G) x

def rating (high : Bool) (G : AdjTable) (x : Vertex) : ℕ :=
  if high then 2^40 - signature G x else signature G x

def cost (high : Bool) (G : AdjTable) (x : Vertex) :=
  2^44 * degree G x + rating high G x

def Simple (high : Bool) (G : AdjTable) (x : Vertex) : Prop :=
  ∀ i ∈ support G, degree G x ≤ degree G i ∧
    (degree G x = degree G i → rating high G x ≤ rating high G i)

def Best (high : Bool) (G : AdjTable) (x y : Vertex) : Prop :=
  Simple high G x ∧
    ∀ z, Mesh.Good G x z → cost high G y ≤ cost high G z

theorem choose_min (high : Bool) (ne : (support G).Nonempty) :
    ∃ x ∈ support G, Simple high G x :=
  have ⟨a,ha,h⟩ := exists_min_image (support G) (degree G) ne
  let s := (support G).filter fun i => degree G i = degree G a
  have ha' : a ∈ s := mem_filter.mpr ⟨ha,rfl⟩
  have ⟨x,hx,hx'⟩ := exists_min_image s (rating high G) ⟨a,ha'⟩
  have e := (mem_filter.mp hx).2
  ⟨x,(mem_filter.mp hx).1,fun i hi =>
    ⟨e.trans_le (h i hi), fun he => hx' i (mem_filter.mpr ⟨hi,he.symm.trans e⟩)⟩⟩

theorem sum_transport {p : Equiv.Perm Vertex} (e : ∀ i j, G i j = H (p i) (p j))
    {f g : Vertex → ℕ} (h : ∀ j, f j = g (p j)) (i : Vertex) :
    localSum G f i = localSum H g (p i) := by
  rw [localSum,localSum,sumV_eq,sumV_eq,← Equiv.sum_comp p
    (fun j => if H (p i) j then g j else 0)]
  exact sum_congr rfl fun j _ => by rw [e,h]

theorem transport {p : Equiv.Perm Vertex} (e : ∀ i j, G i j = H (p i) (p j))
    {a b : Vertex} {high : Bool} (h : Best high H (p a) (p b)) :
    Best high G a b :=
  have d (i) : degree G i = degree H (p i) := by
    rw [degree,degree,sumV_eq,sumV_eq,← Equiv.sum_comp p (fun j => (H (p i) j).toNat)]
    exact sum_congr rfl fun j _ => by rw [e]
  have f (i) : first G i = first H (p i) := sum_transport e d i
  have r (i) : rating high G i = rating high H (p i) := by
    simp only [rating,signature,f,sum_transport e f,sum_transport e
      (f := fun j => degree G j ^ 2) (g := fun j => degree H j ^ 2)
      (fun j => by rw [d])]
  have lift (z : Vertex) (hz : Mesh.Good G a z) : Mesh.Good H (p a) (p z) :=
    ⟨(e _ _).symm.trans hz.1,
      fun i j hi hj e₁ e₂ e₃ e₄ =>
        have hi' : p.symm i ≠ z := fun eq => hi (by rw [← eq,p.apply_symm_apply])
        have hj' : p.symm j ≠ a := fun eq => hj (by rw [← eq,p.apply_symm_apply])
        have eh := hz.2 (p.symm i) (p.symm j) hi' hj'
          (by simpa [e] using e₁) (by simpa [e] using e₂)
          (by simpa [e] using e₃) (by simpa [e] using e₄)
        by simpa [e] using eh⟩
  ⟨fun i hi =>
    have ⟨j,hj⟩ := mem_support.mp hi
    have hh := h.1 (p i) (mem_support.mpr ⟨p j,(e i j).symm.trans hj⟩)
    by simpa only [d,r] using hh,
   fun z hz => by simpa only [cost,d,r] using h.2 _ (lift z hz)⟩

/-- A legal alternative spoke can be witnessed without a topology test. -/
def good (G : AdjTable) (u z : Vertex) : Bool :=
  G u z && allPairs fun i j =>
    !(i != z && j != u && G u i && !G z i && !G u j && G z j) || !G i j

theorem good_sound {z : Vertex} (h : good G u z = true) : Mesh.Good G u z :=
  have ⟨hz,ha⟩ := Bool.and_eq_true_iff.mp h
  ⟨hz,fun i j hi hj h₁ h₂ h₃ h₄ => by
    simpa [hi,hj,h₁,h₂,h₃,h₄] using allPairs_sound ha i j⟩

def cheaper (high : Bool) (G : AdjTable) (u v i z : Vertex) : Bool :=
  let d := degree G i
  (Nat.blt 0 d && (Nat.blt d (degree G u) ||
    (Nat.beq d (degree G u) && Nat.blt (rating high G i) (rating high G u)))) ||
  (Nat.blt (cost high G z) (cost high G v) && good G u z)

theorem not_cheaper {high : Bool} (h : Best high G u v) (i z : Vertex) :
    cheaper high G u v i z ≠ true := fun e =>
  have bad : (0 < degree G i ∧ (degree G i < degree G u ∨
      (degree G i = degree G u ∧ rating high G i < rating high G u))) ∨
      (cost high G z < cost high G v ∧ good G u z = true) :=
    by simpa only [cheaper,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] using e
  bad.elim
    (fun f =>
      have ⟨j,hj⟩ := card_pos.mp (f.1.trans_eq (degree_eq G i))
      have ⟨a,b⟩ := h.1 i (mem_support.mpr ⟨j,hood_mem.mp hj⟩)
      f.2.elim a.not_gt (fun k => (b k.1.symm).not_gt k.2))
    (fun f => (h.2 z (good_sound f.2)).not_gt f.1)

theorem find_spoke (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card)
    (x : Vertex) (hx : x ∈ support G)
    (lo : ∀ a ∈ support G, (hood G x).card ≤ (hood G a).card) :
    ∃ y, Mesh.Good G x y := by
  have deg : (hood G x).card ≤ 5 := by
    by_contra h
    have le := sum_le_sum (s := support G)
      (fun i hi => show 6 ≤ (hood G i).card from le_trans (by omega) (lo i hi))
    rw [sum_const,smul_eq_mul] at le
    omega
  obtain ⟨y,xy⟩ := mem_support.mp hx
  by_contra hbad
  have bad (i) (e : G x i = true) : ¬ Mesh.Good G x i :=
    fun h => hbad ⟨i,h⟩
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



theorem choose_edge (high : Bool) (m : Mesh G) (sup : Linked G (support G))
    (sep : Separates G) (hn : 6 < (support G).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ u v a b, Contractible G u v a b ∧ Best high G u v :=
  have ⟨x,hx,lo⟩ := choose_min high (card_pos.mp (by omega : 0 < (support G).card))
  have fr (a : Vertex) (ha : a ∈ support G) : (hood G x).card ≤ (hood G a).card :=
    by simpa only [degree_eq] using (lo a ha).1
  have ⟨y,hy⟩ := find_spoke m sup sep hn weight x hx fr
  let s := univ.filter (Mesh.Good G x)
  have sy : y ∈ s := mem_filter.mpr ⟨mem_univ _,hy⟩
  have ⟨v,hv,score⟩ := exists_min_image s (cost high G) ⟨y,sy⟩
  have ⟨a,b,c⟩ := m.contract_of_good (mem_filter.mp hv).2
  ⟨x,v,a,b,c,lo,fun z hz => score _ (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩

end Thomson18.Generation.Priority
#print axioms Thomson18.Generation.Priority.choose_edge

