import T18.PermKernel
import T18.FamilyArithmeticKronScore
import T18.FamilyLink

/-! The dual matrix may be reused after a graph-dependent permutation.
Only the total for the actual graph is compared with the threshold. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute
open CAP CAP.Enum Queue FamilyArithmetic Zonal
open scoped Classical
set_option maxHeartbeats 160000
set_option maxRecDepth 4800
set_option Elab.async false

def Closes (g : ℕ) : Prop :=
  ∀ {X : Configuration}, Admissible X → Geometric X → Realizes X g → U < energy X

theorem lt_order (p : Queue.Code) (h : p.valid = true) {i j : Label} (e : i < j) :
    lo p i j < hi p i j := by
  have hne : p.fn i ≠ p.fn j := fun a => e.ne ((p.perm h).injective a)
  rcases lt_or_gt_of_ne hne with a | a
  · simpa only [lo,hi,if_pos a] using a
  · simpa only [lo,hi,if_neg (not_lt_of_gt a)] using a

theorem norm_order (p : Queue.Code) (hp : p.valid = true) (X : Configuration) (i j : Label) :
    ‖(X ∘ p.perm hp) i - (X ∘ p.perm hp) j‖ = ‖X (lo p i j) - X (hi p i j)‖ := by
  change ‖X (p.fn i) - X (p.fn j)‖ = _
  by_cases h : p.fn i < p.fn j
  · simp only [lo,hi,if_pos h]
  · simp only [lo,hi,if_neg h]
    exact norm_sub_rev _ _

theorem transfer {g w : ℕ} {p : Queue.Code} (hp : p.valid = true)
    {m : Label → Label → ℤ} (ha : accept (total (decode 5 w) m))
    (hs : ∀ i j, i < j → CoarseRows g (lo p i j) (hi p i j) .full
      (products (decode 5 w) i j) (m i j)) : Closes g := by
  intro X hx hd hg
  let F := decode 5 w
  let ht := fun i j hij => coarse_table (lt_order p hp hij) hx hd hg (hs i j hij)
  let P := fun i j => if e : i < j then Classical.choose (ht i j e) else 0
  let Q := fun i j => if e : i < j then Classical.choose (Classical.choose_spec (ht i j e)) else 0
  let σ := p.perm hp
  have ht' : ∀ i j, i < j → Nonempty (Table degree ‖(X ∘ σ) i-(X ∘ σ) j‖ (P i j) (Q i j)) ∧
      ∀ k, m i j ≤ score (products F i j) (P i j k) (Q i j k) := by
    intro i j hij
    rw [show ‖(X ∘ σ) i-(X ∘ σ) j‖ = _ from norm_order p hp X i j]
    simp only [P,Q,dif_pos hij]
    exact Classical.choose_spec (Classical.choose_spec (ht i j hij))
  exact (V05 degree F m P Q (perm_adm hx σ) (fun i j e => Classical.choice (ht' i j e).1)
    (fun i j e => (ht' i j e).2) ha).trans_eq (perm_energy X σ)

def TablePrices (w : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ c, c < 15 → ∀ i j : Label, i < j →
    FamilyRows c (products (decode 5 w) i j) (FamilyArithmetic.price (B c) i j)

def cost (B : ℕ → ℕ) (T : ℕ) (p : Queue.Code) (i j : Label) : ℤ :=
  (entry B T p i j : ℤ) - 2^62

theorem usable (f : ℕ → ℕ) (c : ℕ)
    (h : (frcN c fun v => if Nat.blt v 15 then f v else FactorReplay.bad) < FactorReplay.bad) :
    c < 15 ∧ (frcN c fun v => if Nat.blt v 15 then f v else FactorReplay.bad) = f c := by
  simp only [FactorReplay.force,Nat.blt_eq] at h ⊢
  by_cases hc : c < 15
  · exact ⟨hc,if_pos hc⟩
  · rw [if_neg hc] at h
    exact (lt_irrefl _ h).elim

theorem inherited {g c : ℕ} {i j : Label} {z : Fin 5 → ℤ} {m : ℤ}
    (h : endpoints g i j = familyEnds c) (r : FamilyRows c z m) : CoarseRows g i j .full z m := by
  intro s hs a
  have v := r s hs a
  simpa only [coarse,Stage.step,one_mul,knot,h,scale,if_true,familyKnot] using v

theorem billed {B : ℕ → ℕ} {w : ℕ} {p : Queue.Code} {T : ℕ}
    (hb : TablePrices w B) {i j : Label} (hij : i < j) (h : entry B T p i j < FactorReplay.bad) :
    selectClass T p i j < 15 ∧
    FamilyRows (selectClass T p i j) (products (decode 5 w) i j) (cost B T p i j) := by
  have hh := usable (fun c => slot 64 (B c) (pairNo i j)) (selectClass T p i j) h
  have e : entry B T p i j = slot 64 (B (selectClass T p i j)) (pairNo i j) := hh.2
  refine ⟨hh.1,?_⟩
  unfold cost
  rw [e]
  exact hb _ hh.1 i j hij

theorem paid {B : ℕ → ℕ} {w : ℕ} {p : Queue.Code} {g : ℕ}
    (hb : TablePrices w B) {i j : Label} (hij : i < j)
    (h : entry B (PriceMatrix.table g) p i j < FactorReplay.bad) :
    CoarseRows g (lo p i j) (hi p i j) .full
      (products (decode 5 w) i j) (cost B (PriceMatrix.table g) p i j) :=
  let v := billed (p := p) (T := PriceMatrix.table g) hb hij h
  inherited (FamilyCheck.endpoints_of (i := lo p i j) (j := hi p i j) (g := g) v.1) v.2

theorem guarded (a : Bool) (u : ℕ) (f : ℕ → ℕ) (q : ℕ → Bool)
    (h : (a && (frcN u fun t => frcN (f t) q)) = true) :
    a = true ∧ q (f u) = true := by
  simpa only [FactorReplay.force,Bool.and_eq_true] using h

theorem sound {B : ℕ → ℕ} {w t g : ℕ} {p : Queue.Code}
    (hw : Kron.encoded w (Kron.expand w) = true) (hb : TablePrices w B)
    (ht : t = tr w) (v : verify B t g p = true) : Closes g := by
  have hv := guarded p.valid (PriceMatrix.table g)
    (fun T => FactorReplay.sum (entry B T p))
    (fun S => Nat.blt S FactorReplay.bad && Kron.above S t) v
  have h := Bool.and_eq_true_iff.mp hv.2
  apply transfer (w := w) (m := cost B (PriceMatrix.table g) p) hv.1
  · have e : t = Kron.trace (Kron.expand w) := ht
    exact Kron.threshold _ t _ _ (Kron.sub_bias (entry B (PriceMatrix.table g) p))
      ((congrArg Nat.cast e).trans (Kron.trace_eq hw)) h.2
  · intro i j hij
    exact paid (p := p) (g := g) hb hij
      ((FactorReplay.entry_le _ i j hij).trans_lt (Nat.blt_eq.mp h.1))

def keys (b : Block) (xs : List ℕ) := xs.map fun x => key b (pos x)

theorem all {B : ℕ → ℕ} {w t : ℕ} {b : Block} {xs : List ℕ}
    (hw : Kron.encoded w (Kron.expand w) = true) (hb : TablePrices w B)
    (ht : t = tr w) (h : allList (run B t b) xs = true) :
    ∀ g ∈ keys b xs, Closes g := by
  intro g hg
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
  exact sound (g := key b (pos x)) (p := rename x) hw hb ht
    (Bool.and_eq_true_iff.mp ((allList_iff _ _).mp h x hx)).2

#print axioms transfer
#print axioms sound
#print axioms all
end Thomson18.Whole.Factor.Permute
