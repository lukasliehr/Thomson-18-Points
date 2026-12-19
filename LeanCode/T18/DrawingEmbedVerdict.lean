import T18.DrawingEmbedDelete

/-!
Soundness of all possible replies at a graph in a deletion tree.
An image reply matches a concrete record in a whole-scan block.
A price reply uses the coarse column on the literal graph6 adjacency.
-/

noncomputable section
open CAP.Enum
open Thomson18.Queue (Vertex vertex edge allV allPairs allV_sound allPairs_sound Code)
open Thomson18.Drawing Finset
open Thomson18.Generation (sumV sumV_eq edge_sym)
open scoped Classical

namespace Thomson18.Deletion

def Outcome (xs : List Whole.Block) (A : Atlas) : Prop :=
  Cover.Priced false A.edge ∨ Cover.Matches xs A.edge ∨ Cover.CutPair A.edge

variable {g : Graph} {p : Equiv.Perm Vertex} {A : Atlas} {xs : List Whole.Block}

theorem Reads.fours_eq (h : Reads A g p) :
    fours g = (univ.filter fun i => A.degree i = 4).card := by
  rw [fours,sumV_eq]
  have eq (i) : (Rank.degree g i == 4).toNat = if A.degree (p i) = 4 then 1 else 0 := by
    rw [← h.degree]; by_cases e : Rank.degree g i = 4 <;> simp [e]
  simp_rw [eq]
  rw [Equiv.sum_comp p (fun t => if A.degree t = 4 then (1:ℕ) else 0),sum_boole,Nat.cast_id]

theorem Reads.index (h : Reads A g p) (i j : Vertex) :
    coarse g i j = Cover.priceIndex false A.edge (p i) (p j) :=
  have eq : A.nbr (p i) ∩ A.nbr (p j) =
      univ.filter fun k => A.edge (p i) k ∧ A.edge (p j) k := by
    ext k
    simp
  by
    simp only [coarse, Cover.priceIndex, Bool.false_eq_true, ↓reduceIte,
      h i j, h.degree, h.common, eq]; rfl

theorem coarse_symm (g : Graph) (i j : Vertex) : coarse g i j = coarse g j i :=
  have he : Rank.common g i j = Rank.common g j i := by
    simp only [Rank.common, Bool.and_comm]
  by rw [coarse,coarse,he,edge_sym g i j,add_comm]

theorem trace_int (f : Label → Label → ℤ) (hs : ∀ i j, f i j = f j i) :
    (∑ i, f i i) + 2 * Zonal.pairs f = ∑ i, ∑ j, f i j :=
  let g := fun i j => if i < j then f i j else 0
  have e (i j : Label) : (if i = j then f i j else 0) + (g i j + g j i) = f i j :=
    (lt_trichotomy i j).elim (fun h => by simp [g,h,h.not_gt,h.ne])
      (fun h => h.elim (fun hh => by simp [g,hh]) (fun h => by simp [g,h,h.not_gt,h.ne',hs j i]))
  have ec := sum_congr (s₁ := univ) rfl fun i _ => sum_congr (s₁ := univ) rfl fun j _ => e i j
  calc
    _ = (∑ i, f i i) + ((∑ i, ∑ j, g i j) + ∑ i, ∑ j, g j i) :=
      by rw [← sum_comm (s := univ) (t := univ) (f := g), two_mul]; rfl
    _ = _ := by simpa only [sum_add_distrib, sum_ite_eq, mem_univ, if_true] using ec

theorem Reads.score (h : Reads A g p) (c : Prices.Column) :
    Prices.score c (coarse g) = Prices.score c (Cover.priceIndex false A.edge) :=
  let f := fun i j => Prices.weight c (coarse g i j)
  let r := fun i j => Prices.weight c (Cover.priceIndex false A.edge i j)
  have e (i j) : f i j = r (p i) (p j) := congrArg (Prices.weight c) (h.index i j)
  have hs (i j) : f i j = f j i := congrArg (Prices.weight c) (coarse_symm g i j)
  have ht (i j) : r i j = r j i :=
    by simpa only [e, p.apply_symm_apply] using hs (p.symm i) (p.symm j)
  have diag : (∑ i, f i i) = ∑ i, r i i :=
    (sum_congr rfl fun i _ => e i i).trans (Equiv.sum_comp p (fun i => r i i))
  have rows (i) : (∑ j, f i j) = ∑ j, r (p i) j :=
    (sum_congr rfl fun j _ => e i j).trans (Equiv.sum_comp p (r (p i)))
  have total : (∑ i, ∑ j, f i j) = ∑ i, ∑ j, r i j :=
    (sum_congr rfl fun i _ => rows i).trans (Equiv.sum_comp p (fun i => ∑ j, r i j))
  have same : Zonal.pairs f = Zonal.pairs r :=
    by linarith only [trace_int f hs,trace_int r ht,diag,total]
  congrArg (c.base + ·) same

theorem Reads.image (h : Reads A g p) {b i : ℕ} {q : Code}
    (hc : targetMatch xs g b i q = true) : Cover.Matches xs A.edge := by
  obtain ⟨hp,hm⟩ := Bool.and_eq_true_iff.mp hc
  split at hm
  · contradiction
  · rename_i t he
    have ⟨hi,ht⟩ := Bool.and_eq_true_iff.mp hm
    exact ⟨(q.perm hp).trans p,t,List.mem_of_getElem? he,i,Nat.blt_eq.mp hi,fun j k =>
      (iff_of_eq (congrArg (· = true) (eq_of_beq (allPairs_sound ht j k)))).trans (h _ _)⟩

theorem Reads.cut (h : Reads A g p) {c : Cut} (hc : cutOK g c = true) :
    Cover.CutPair A.edge := by
  simp only [cutOK,Bool.and_eq_true,bne_iff_ne,apart_iff] at hc
  obtain ⟨⟨⟨⟨ne,ai⟩,aj⟩,ns⟩,hk⟩ := hc
  let P := fun x => side c.set (p.symm x) = side c.set c.i
  have step (a b) (ha : a ≠ p c.u ∧ a ≠ p c.v)
      (hb : b ≠ p c.u ∧ b ≠ p c.v) (e : A.edge a b) (z : P a) : P b :=
    have fa : apart c.u c.v (p.symm a) = true :=
      (apart_iff _ _ _).mpr (by simpa [Equiv.symm_apply_eq] using ha)
    have fb : apart c.u c.v (p.symm b) = true :=
      (apart_iff _ _ _).mpr (by simpa [Equiv.symm_apply_eq] using hb)
    have fe : edge g (p.symm a) (p.symm b) = true :=
      (h _ _).mpr (by simpa using e)
    have eq : side c.set (p.symm a) = side c.set (p.symm b) :=
      by simpa [fa,fb,fe] using allPairs_sound hk (p.symm a) (p.symm b)
    eq.symm.trans z
  exact ⟨p c.u,p c.v,p c.i,p c.j,P,p.injective.ne ne,
    ⟨p.injective.ne ai.1,p.injective.ne ai.2⟩, ⟨p.injective.ne aj.1,p.injective.ne aj.2⟩,
    by simp [P],by simpa [P] using Ne.symm ns,step⟩

theorem verdict {n : ℕ} (h : Reads A g p) (env : A.Envelope 0)
    (four : n + (univ.filter fun i => A.degree i = 4).card ≤ 9)
    (v : Verdict) (hv : v.check xs n g = true) : Outcome xs A :=
  match v with
  | .high i =>
    False.elim ((Nat.blt_eq.mp (show Nat.blt 6 (Rank.degree g i) = true from hv)).not_ge
      ((h.degree i).trans_le (env.1 _)))
  | .excess =>
    False.elim ((Nat.blt_eq.mp (show Nat.blt 9 (n + fours g) = true from hv)).not_ge
      (by rw [h.fours_eq]; exact four))
  | .price k =>
    .inl ⟨k,(of_decide_eq_true (show decide (0 ≤ Prices.score (Prices.columns k) (coarse g)) = true from hv)).trans_eq (h.score (Prices.columns k))⟩
  | .image _ _ _ => .inr (.inl (h.image hv))
  | .cut _ => .inr (.inr (h.cut hv))

theorem Checked.terminal {n : ℕ} (h : Checked xs n A p) (env : A.Envelope 0)
    (four : n + (univ.filter fun i => A.degree i = 4).card ≤ 9) : Outcome xs A :=
  let ⟨_,_,_,read,_,ok⟩ := h
  verdict read env four _ (check_here ok)

end Thomson18.Deletion

