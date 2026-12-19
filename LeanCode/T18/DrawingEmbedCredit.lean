import T18.DrawingEmbedTriple
import CAP.Core.Force

/-!
Shared centre masks, adapted to N18 from the credit and subset principle
in N16/Graph/Tail/Fast.lean. The low 18 bits of a credit word are
prospective centres on the pivot link. Every set bit is justified by
at least one independently checked comparison vertex.
-/
noncomputable section
open CAP Finset
open Thomson18.Queue (Vertex vertex edge)
open scoped Classical
namespace Thomson18.Generation.Priority.Projection

def maskFor (f : Vertex → Bool) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun k a =>
    if f (vertex k) then Nat.lor a (Nat.shiftLeft 1 k) else a

theorem mark_bit {f : Vertex → Bool} {n : ℕ} (z : Vertex) :
    (maskFor f n).testBit z.val = true ↔ z.val < n ∧ f z = true := by
  induction n with
  | zero => simp [maskFor]
  | succ n ih =>
    change (if f (vertex n) then (maskFor f n ||| (1 <<< n)) else maskFor f n).testBit z.val = true ↔ _
    by_cases e : n = z.val
    · subst n
      rw [show vertex z.val = z from Fin.ext (Nat.mod_eq_of_lt z.isLt)]
      cases h : f z
      · simpa [h] using ih
      · simp [Nat.testBit_or,Nat.one_shiftLeft]
    · have hl : z.val < n+1 ↔ z.val < n := by omega
      split <;> simp [Nat.testBit_or,Nat.one_shiftLeft,e,ih,hl]

def credit (G : AdjTable) (i w : Vertex) : ℕ :=
  if (w != i) && !G i w && Nat.beq (degree G w) 4 then
    frcN (first G w) fun base =>
      frcN (degree G i) fun d =>
        maskFor (fun z => G i z && Nat.blt (base + hit G i z w)
          (d + 2 + degree G z + share G i z (degree G))) 18
  else 0

def total (G : AdjTable) (i : Vertex) : List Vertex → ℕ
  | [] => 0
  | w :: rest => Nat.lor (credit G i w) (total G i rest)

def shared (G : AdjTable) (i : Vertex) (cards : List Vertex) : Bool :=
  frcN (maskFor (G i) 18) fun required =>
    Nat.beq (Nat.land required (total G i cards)) required

variable {G H : AdjTable} {i w z : Vertex} {cards : List Vertex}

theorem credit_ok (h : (credit G i w).testBit z.val = true) : grant G i w z = true := by
  unfold credit at h
  split at h
  · rename_i base
    have ht : (maskFor (fun j => G i j && Nat.blt (first G w + hit G i j w)
        (amount G i j)) 18).testBit z.val = true := h
    exact Bool.and_eq_true_iff.mpr
      ⟨base,(Bool.and_eq_true_iff.mp ((mark_bit z).mp ht).2).2⟩
  · simp at h

theorem has_credit (h : (total G i cards).testBit z.val = true) :
    ∃ w ∈ cards, grant G i w z = true := by
  induction cards with
  | nil => simp [total] at h
  | cons w t ih =>
    change (credit G i w ||| total G i t).testBit z.val = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (fun a => ⟨w,List.mem_cons_self,credit_ok a⟩)
      (fun a => let ⟨j,hj,good⟩ := ih a; ⟨j,List.mem_cons_of_mem _ hj,good⟩)

theorem covers (ok : shared G i cards = true) (hz : G i z = true) :
    ∃ w ∈ cards, grant G i w z = true :=
  let need := maskFor (G i) 18
  have eq : need &&& total G i cards = need := Nat.eq_of_beq_eq_true ok
  have bit : need.testBit z.val = true := (mark_bit z).mpr ⟨z.isLt,hz⟩
  have hold := (congrArg (fun m : ℕ => m.testBit z.val) eq).trans bit
  by
    rw [Nat.testBit_and,Bool.and_eq_true] at hold
    exact has_credit hold.2

theorem transfer {p : Equiv.Perm Vertex} (e : ∀ i j, G i j = H (p i) (p j)) (i w z : Vertex) :
    grant G i w z = grant H (p i) (p w) (p z) :=
  have d (i) : degree G i = degree H (p i) := by
    rw [degree,degree,sumV_eq,sumV_eq,← Equiv.sum_comp p (fun j => (H (p i) j).toNat)]
    exact sum_congr rfl fun j _ => by rw [e]
  have f : first G w = first H (p w) := sum_transport e d w
  have shares {a b : Vertex → ℕ} (ab : ∀ j, a j = b (p j)) :
      share G i z a = share H (p i) (p z) b := by
    rw [share,share,sumV_eq,sumV_eq,← Equiv.sum_comp p
      (fun j => if H (p i) j && H (p z) j then b j else 0)]
    exact sum_congr rfl fun j _ => by rw [e,e,ab]
  have count : hit G i z w = hit H (p i) (p z) (p w) :=
    shares (a := fun j => (G w j).toNat) (b := fun j => (H (p w) j).toNat)
      (fun j => by rw [e])
  have diff : (p w != p i) = (w != i) := by
    apply Bool.eq_iff_iff.mpr
    simp [p.injective.eq_iff]
  by rw [grant,grant,e,d,diff,f,count,amount,amount,d,d,shares d]

theorem impossible {p : Equiv.Perm Vertex} {u v a b : Vertex}
    (m : Mesh H) (c : Contractible H u v a b) (best : Best false H u v)
    (e : ∀ i j, G i j = merge H u v (p i) (p j))
    (ok : shared G (p.symm u) cards = true) : False :=
  have ⟨z,zv,uz,vz⟩ := c.left
  have zu := (m.distinct uz).symm
  have here : G (p.symm u) (p.symm z) = true := by
    rw [e,p.apply_symm_apply,p.apply_symm_apply]
    exact c.merged_neighbor.mpr ⟨zu,zv,Or.inl uz⟩
  have ⟨w,_,grantOK⟩ := covers ok here
  have bad : grant (merge H u v) u (p w) z = true :=
    by simpa only [p.apply_symm_apply] using (transfer e _ _ _).symm.trans grantOK
  excludes m c best uz zv vz bad

#print axioms impossible
end Thomson18.Generation.Priority.Projection
