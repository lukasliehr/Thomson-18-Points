import T18.DrawingEmbedPriority

/-! Transport the chosen directed contraction through the link split.
Only the old pivot and the new label can be the chosen minimum vertex,
and the contracting spoke is the edge joining them. -/
noncomputable section
open Thomson18.Queue (Vertex vertex edge applyCode)
open Thomson18.Drawing
open scoped Classical
namespace Thomson18.Generation

theorem Contractible.expand_exact {H : AdjTable} {u v a b : Vertex} {n : ℕ}
    (h : Contractible H u v a b) (hv : v.val = n) (c : Bool) (i j : Vertex) :
    detached (merge H u v) n u a b (H v) c i j =
      H (exchange u v c i) (exchange u v c j) := by
  unfold detached
  dsimp only
  have eq (z : Vertex) : (z.val == n) = true ↔ z = v := by
    rw [beq_iff_eq,← hv]; exact Fin.val_inj
  by_cases iv : i = v
  · rw [if_pos ((eq i).mpr iv),iv]
    exact h.near _ _
  rw [if_neg (mt (eq i).mp iv)]
  by_cases jv : j = v
  · rw [if_pos ((eq j).mpr jv),jv,h.sym]
    exact h.near _ _
  rw [if_neg (mt (eq j).mp jv)]
  by_cases iu : i = u
  · subst i
    by_cases ju : j = u
    · subst j; simp [merge,h.loop]
    simpa [show (j == u) = false by simp [ju]] using h.stays j jv c
  by_cases ju : j = u
  · subst j
    rw [h.merged_sym,h.sym]
    simpa [show (i == u) = false by simp [iu]] using h.stays i iv c
  rw [(h.outside iu iv).2,(h.outside ju jv).2]
  by_cases ij : i = j
  · subst j; simp [merge,h.loop]
  simp [merge,iv,jv,iu,ju,ij]

namespace Priority
variable {q : Graph} {n d : ℕ} {i u v a b : Vertex} {p : Equiv.Perm Vertex}
variable {C : Vertex → Bool} {R : Ring} {H : AdjTable} {high : Bool}

def Keeps (high : Bool) (i : Vertex) (n : ℕ) (G H : AdjTable) : Prop :=
  Same G H ∧ (Best high G i (vertex n) ∨ Best high G (vertex n) i)

def Split (high : Bool) (q : Graph) (n : ℕ) (H : AdjTable) : Prop :=
  ∃ (i u v : Vertex) (C : Vertex → Bool), i.val < n ∧ ActiveCut (edge q) i u v C ∧
    ∀ c, Keeps high i n (detached (edge q) n i u v C c) H

theorem inverse (h : Contractible H u v a b) (best : Best high H u v)
    (hn : n < 18) (size : (support (merge H u v)).card = n)
    (e : Same (edge q) (merge H u v)) (hq : Prefix n q) : Split high q n H := by
  obtain ⟨p,fresh,ep⟩ := hq.rename hn e size h.merged_sym Contractible.merged_deleted
  have c := h.rename p
  have t : Thomson18.Queue.edge q = merge (pull H p) (p.symm u) (p.symm v) := by
    rw [← pull_merge]
    exact funext fun i => funext fun j => ep i j
  have hv : (p.symm v).val = n :=
    have heq : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    by rw [heq]; exact Nat.mod_eq_of_lt hn
  have hl : (p.symm u).val < n := by
    rw [← hq.positions hn size ep, p.apply_symm_apply]
    exact mem_support.mpr ⟨a,h.mark_a⟩
  refine ⟨p.symm u,p.symm a,p.symm b,(pull H p) (p.symm v),hl,?_,fun k => ?_⟩
  · rw [t]; exact c.active
  · rw [t]
    let w := (exchange (p.symm u) (p.symm v) k).trans p
    have ec (i j : Vertex) : detached (merge (pull H p) (p.symm u) (p.symm v))
        n (p.symm u) (p.symm a) (p.symm b) (pull H p (p.symm v)) k i j = H (w i) (w j) :=
      c.expand_exact hv k i j
    have hv' : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    refine ⟨⟨w,ec⟩,?_⟩
    cases k
    · exact Or.inr (transport ec (by simpa [w,exchange,← hv'] using best))
    · exact Or.inl (transport ec (by simpa [w,exchange,← hv'] using best))

theorem convert_in_order (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val)
    (cut : ActiveCut (edge q) i u v C) (lt : (p.symm u).val < (p.symm v).val)
    (graphs : ∀ c, Keeps high i n (detached (edge q) n i u v C c) H) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ Keeps high i n (newEdge q n i R s r) H := by
  obtain ⟨le,ltd,non,bit,hb⟩ := choice_in_order (edge_sym q) link cut lt
  let s := (p.symm u).val
  let r := (p.symm v).val
  have sr : s < r := lt
  have ord (j : Vertex) : edge q i j = true ↔ pos R j < d := by
    rw [inv]; simpa using link.nbr (p.symm j)
  have js (j) : pos R j = s ↔ j = u := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have jr (j) : pos R j = r ↔ j = v := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have inside (j : Vertex) : (Nat.blt s (pos R j) && Nat.blt (pos R j) r) =
      innerArc (edge q) i u v C bit j := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Nat.blt_eq,innerArc,bne_iff_ne]
    have e (a : edge q i j = true) (ju : j ≠ u) (jv : j ≠ v) :
        s < pos R j ∧ pos R j < r ↔ (C j == bit) = true := by
      rw [← hb j ⟨a,ju,jv⟩,inv]
      simp [s,r,between,Nat.blt_eq]
    constructor
    · intro m
      have a := (ord j).mpr (m.2.trans ltd)
      have ju := mt (js j).mpr m.1.ne'
      have jv := mt (jr j).mpr m.2.ne
      exact ⟨⟨⟨a,ju⟩,jv⟩,(e a ju jv).mp m⟩
    · rintro ⟨⟨⟨a,ju⟩,jv⟩,he⟩
      exact (e a ju jv).mpr he

  have near (j : Vertex) : ((j == i) || (Nat.ble s (pos R j) && Nat.ble (pos R j) r)) =
      ((j == i) || (j == u) || (j == v) || innerArc (edge q) i u v C bit j) := by
    rw [← inside]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq,Nat.ble_eq,
      ← js j,← jr j]
    by_cases e : j = i <;> simp [e]; omega
  refine ⟨s,r,le,ltd,non,?_⟩
  have eq : newEdge q n i R s r = detached (edge q) n i u v C bit := by
    funext a b
    simp only [newEdge,detached,near,inside]
  rw [eq]
  exact graphs bit

theorem convert_cut (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val) (cut : ActiveCut (edge q) i u v C)
    (graphs : ∀ c, Keeps high i n (detached (edge q) n i u v C c) H) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ Keeps high i n (newEdge q n i R s r) H := by
  have ne : (p.symm u).val ≠ (p.symm v).val := fun e => cut.2.2.1 (p.symm.injective (Fin.ext e))
  rcases lt_or_gt_of_ne ne with f|f
  · exact convert_in_order link inv cut f graphs
  · exact convert_in_order link inv (cut.swap (edge_sym q)) f
      (fun c => by rw [detached_swap]; exact graphs c)



end Priority
end Thomson18.Generation
#print axioms Thomson18.Generation.Priority.inverse

