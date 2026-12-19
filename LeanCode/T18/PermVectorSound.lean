import T18.PermPick
import T18.PermTotal
import T18.PermRelabel
import T18.PermVectorSum

/-! Each record proves an exclusion in the original labels. Its only
graph-specific witness consists of a position, a relabelled graph and
a sequence of switches. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector
open CAP CAP.Enum Queue FamilyArithmetic
open FamilyCheck.Parallel (triangle circuit)
open FactorReplay (force)
set_option maxRecDepth 6000
set_option maxHeartbeats 175000
set_option Elab.async false

theorem under_mask (x : ℕ) : restricted x &&& (524287 * triangle) = restricted x := by
  simp only [restricted,Nat.land_eq,Nat.mul_eq,Nat.and_assoc,Nat.and_self]

theorem sum_le {p q : Label → Label → ℕ}
    (h : ∀ i j : Label, i < j → p i j = q i j) :
    FactorReplay.sum p = FactorReplay.sum q := by
  rw [FactorReplay.sum_spec,FactorReplay.sum_spec]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases e : i < j
  · simp only [if_pos e,h i j e]
  · simp only [if_neg e]

theorem conservative (T : ℕ) (V : ℕ → ℕ) :
    total (restricted (pick T V)) ≤ FactorReplay.sum (credit V T) := by
  let q := restricted (pick T V)
  have lower := total_lower q (under_mask (pick T V))
  have same := sum_le (p := fun i j => slot 19 q (18*i.val+j.val))
    (q := credit V T) (fun i j hij => selected T V i j hij)
  exact lower.trans_eq same

theorem extract {x u y : ℕ} {f : ℕ → Bool}
    (h : (Nat.beq x u && frcN y f) = true) : x = u ∧ f y = true :=
  have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  ⟨Nat.beq_eq.mp a,(force y f).symm.trans b⟩

theorem select_ok {T : ℕ} {V : ℕ → ℕ} {base t : ℕ}
    (h : amount V base t T = true) :
    Recognized T ∧ Kron.above (Nat.add base
      (Nat.shiftLeft (total (restricted (pick T V))) 39)) t = true :=
  let e := extract (x := Nat.land triangle (circuit T allowed)) (u := triangle)
      (y := pick T V) (f := fun x =>
        Kron.above (Nat.add base (Nat.shiftLeft (total (restricted x)) 39)) t) h
  ⟨fun i j hij => recognized (T := T) e.1 i j hij,e.2⟩

theorem proved {B V : ℕ → ℕ} {w L base t k : ℕ}
    (hb : BankOK B V w L base t) (h : amount V base t (PriceMatrix.table k) = true) :
    Staged k :=
  let z := select_ok (T := PriceMatrix.table k) (V := V) (base := base) (t := t) h
  staged (g := k) hb z.1 (conservative (PriceMatrix.table k) V) z.2

theorem expose (n k r : ℕ) (a : ℕ → Bool) (w : ℕ → ℕ → ℕ → Bool)
    (f : ℕ → ℕ) (c : ℕ → Bool)
    (h : (frcN n fun i => frcN k fun j => frcN r fun p =>
      a i && w i j p && frcN (f j) c) = true) :
    w n k r = true ∧ c (f k) = true := by
  simp only [force,Bool.and_eq_true] at h
  exact ⟨h.1.2,h.2⟩

theorem read_shot (b : Block) (V : ℕ → ℕ) (base t x : ℕ) (h : shot b V base t x = true) :
    wires (key b (position x)) (image x) (ticket x) = true ∧
    amount V base t (PriceMatrix.table (image x)) = true :=
  expose (position x) (image x) (ticket x)
    (fun i => Nat.blt i b.n && Nat.beq (tag b i) 10) (fun n k r => wires (key b n) k r)
    PriceMatrix.table (amount V base t) h

theorem reject {B V : ℕ → ℕ} {w L base t x : ℕ} {b : Block}
    (hb : BankOK B V w L base t) (h : shot b V base t x = true)
    (dom : DomainConditions) : Rejects (key b (position x)) := by
  intro X hx hg
  have he := read_shot b V base t x h
  obtain ⟨σ,hs⟩ := relabel (g := key b (position x)) (k := image x) (r := ticket x) he.1 hg
  have hy := competitive_perm hx σ
  exact hy.2.2.not_gt ((proved (k := image x) hb he.2).sound hy.1 (dom _ hy) hs)

def tickets (b : Block) (xs : List ℕ) := xs.map (fun x => key b (position x))
def Done (keys : List ℕ) : Prop := ∀ g ∈ keys, DomainConditions → Rejects g

theorem done_all {B V : ℕ → ℕ} {w L base t : ℕ} {b : Block} {xs : List ℕ}
    (hb : BankOK B V w L base t)
    (h : allList (shot b V base t) xs = true) : Done (tickets b xs) := by
  intro g hg
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
  exact reject (b := b) (x := x) hb ((allList_iff (shot b V base t) xs).mp h x hx)

theorem together {xs ys : List ℕ} (p : Done xs) (q : Done ys) : Done (xs ++ ys) :=
  fun g hg => (List.mem_append.mp hg).elim (p g) (q g)

#print axioms conservative
#print axioms reject
#print axioms done_all
end Thomson18.Whole.Factor.Permute.Vector
