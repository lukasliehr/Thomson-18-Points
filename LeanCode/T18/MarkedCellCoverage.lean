import T18.MarkedCellMixed
import T18.MarkedCellData

/-! # Verified positive-volume subdomains of both C03 comparisons -/
namespace Thomson18.Marked.Cell
noncomputable section
open scoped Classical

def Covers (boxes : List Box) (x y z : ℝ) : Prop :=
  ∃ b ∈ boxes, In b.x b.width x ∧ In b.y b.width y ∧ In b.z b.width z

def neighbor (i : Fin 19) : Fin 19 := ⟨(i.val+1)%19,Nat.mod_lt _ (by decide)⟩

theorem next_eq {m : ℕ} {i j : Fin 19} (h : Adjacent m i j) : neighbor i = j :=
  Fin.ext (show (i.val+1)%19 = j.val from by rw [h.next, Nat.mod_eq_of_lt j.isLt])

theorem checked_plain (r : Fin 19) :
    (plainCells r.val).all (ordinaryBox (endpoint r)) = true := by
  fin_cases r <;> [exact passOrd0; exact passOrd1; exact passOrd2; exact passOrd3; exact passOrd4; exact passOrd5; exact passOrd6; exact passOrd7; exact passOrd8; exact passOrd9; exact passOrd10; exact passOrd11; exact passOrd12; exact passOrd13; exact passOrd14; exact passOrd15; exact passOrd16; exact passOrd17; exact passOrd18]

theorem checked_other (r : Fin 19) :
    (otherCells r.val).all (markedBox (endpoint r) (endpoint (neighbor r)) false) = true := by
  fin_cases r <;> [exact passOther0; exact passOther1; exact passOther2; exact passOther3; exact passOther4; exact passOther5; exact passOther6; exact passOther7; exact passOther8; exact passOther9; exact passOther10; exact passOther11; exact passOther12; exact passOther13; exact passOther14; exact passOther15; exact passOther16; exact passOther17; exact passOther18]

theorem checked_both (r : Fin 19) :
    (bothCells r.val).all (markedBox (endpoint r) (endpoint (neighbor r)) true) = true := by
  fin_cases r <;> [exact passBoth0; exact passBoth1; exact passBoth2; exact passBoth3; exact passBoth4; exact passBoth5; exact passBoth6; exact passBoth7; exact passBoth8; exact passBoth9; exact passBoth10; exact passBoth11; exact passBoth12; exact passBoth13; exact passBoth14; exact passBoth15; exact passBoth16; exact passBoth17; exact passBoth18]

theorem ordinary {r : Fin 19} {x y z : ℝ} (h : Covers (plainCells r.val) x y z) :
    0 ≤ 2^52 * Poly.ordinary r x y z :=
  let ⟨b,hm,hx,hy,hz⟩ := h
  plain_positive r hx hy hz (List.all_eq_true.mp (checked_plain r) b hm)

def signedCells (r : Fin 19) (e : ℝ) : List Box :=
  if e = 1 then bothCells r.val else otherCells r.val

theorem marked {n : ℕ} {i j : Fin 19} (hij : Adjacent n i j) {x y z σ e : ℝ}
    (hc : Cases n (Poly.dot y) (Poly.dot z) σ e)
    (hk : Covers (signedCells i e) x y z) :
    0 ≤ Poly.left i j x y z e + Poly.right i j x y z σ *
      Real.sqrt (det (Poly.dot y) (Poly.dot z) (Poly.dot x)) :=
  hc.elim (fun h =>
    let ⟨b,hm,hx,hy,hz⟩ := hk
    have h1 : b ∈ bothCells i.val := by simpa [signedCells,h.2.1] using hm
    have ho : (bothCells i.val).all (markedBox (endpoint i) (endpoint j) true) = true :=
      by rw [← next_eq hij]; exact checked_both i
    have he : E (k 1) e := h.2.1.symm ▸ e1
    have hs : E (k 1) σ := h.2.2.2.2.symm ▸ e1
    pass (eSigned i j b.root (eRadius hx) (eRadius hy) (eRadius hz) hs he)
      (List.all_eq_true.mp ho b h1))
  (fun h =>
    let ⟨b,hm,hx,hy,hz⟩ := hk
    have h1 : b ∈ otherCells i.val := by simpa [signedCells,h.1] using hm
    have ho : (otherCells i.val).all (markedBox (endpoint i) (endpoint j) false) = true :=
      by rw [← next_eq hij]; exact checked_other i
    have he : E (k 0) e := h.1.symm ▸ e0
    have hs : E (radius 0 100) σ :=
      eRadius (h.2.2.elim (fun h' => by norm_num [In,h']) (fun h' => by norm_num [In,h']))
    pass (eSigned i j b.root (eRadius hx) (eRadius hy) (eRadius hz) hs he)
      (List.all_eq_true.mp ho b h1))

/-- Remaining ordinary triples. Domain hypotheses match Poly.OrdinaryChecks. -/
def OrdinaryRemaining : Prop :=
  ∀ r : Fin 19, ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → x ≤ y → y ≤ z →
    Plain.prod x ≤ 744/1000 → 0 ≤ det (Plain.prod x) (Plain.prod y) (Plain.prod z) →
    ¬ Covers (plainCells r.val) (Plain.radius x) (Plain.radius y) (Plain.radius z) →
    0 ≤ 2^52 * Poly.ordinary r (Plain.radius x) (Plain.radius y) (Plain.radius z)

/-- Remaining marked triples. Noncommon boxes cover both signs. -/
def MarkedRemaining : Prop :=
  ∀ n i j, Adjacent n i j → ∀ x y z σ e : ℝ, 0 < x → 0 < y → 0 < z →
    t₀ i ≤ Poly.dot x → Poly.dot x ≤ t₀ j → Interval (Poly.dot y) → Interval (Poly.dot z) →
    0 ≤ det (Poly.dot y) (Poly.dot z) (Poly.dot x) → Cases n (Poly.dot y) (Poly.dot z) σ e →
    ¬ Covers (signedCells i e) x y z →
    0 ≤ Poly.left i j x y z e + Poly.right i j x y z σ *
      Real.sqrt (det (Poly.dot y) (Poly.dot z) (Poly.dot x))

theorem ordinaryChecks (h : OrdinaryRemaining) : Poly.OrdinaryChecks :=
  fun r x y z hx hy hz hxy hyz hu hd =>
    if hk : Covers (plainCells r.val) (Plain.radius x) (Plain.radius y) (Plain.radius z) then
      ordinary (r := r) hk
    else h r x y z hx hy hz hxy hyz hu hd hk

theorem markedChecks (h : MarkedRemaining) : Poly.MarkedChecks :=
  fun n i j hij x y z σ e hx hy hz hl hu hv hw hd hc =>
    if hk : Covers (signedCells i e) x y z then marked hij hc hk
    else h n i j hij x y z σ e hx hy hz hl hu hv hw hd hc hk

#print axioms ordinary
#print axioms marked
#print axioms ordinaryChecks
#print axioms markedChecks
end
end Thomson18.Marked.Cell

