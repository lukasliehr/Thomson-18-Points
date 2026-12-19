import T18.MarkedCellSound
import T18.MarkedCellSigned

/-! # Enclosure soundness for both signs of the marked determinant -/
namespace Thomson18.Marked.Cell
open CAP.Interval
noncomputable section
variable (r : Fin 19) (b : Fin 13)
variable {x y z c l : I} {u v w δ e : ℝ}

theorem eReal (i : Ix b) : E (rWeight b i) (rslot b i) := by
  simp only [rWeight, Nat.beq_eq, Nat.sub_eq, rslot, extra]
  split_ifs <;> simp <;> first | exact e0 | simpa using eS e0 e1

theorem eImag (i : Ix b) : E (iWeight b i) (islot b i) := by
  simp only [iWeight, Nat.beq_eq, Nat.sub_eq, islot, extra]
  split_ifs <;> simp <;> first | exact e0 | simpa using eS e0 e1 | omega

theorem eRC (h : E x u) : E (rc (endpoint r) b x) (RC r b u) :=
  eForm r b (eReal b) (eBasis b h)
theorem eIC (h : E x u) : E (ic (endpoint r) b x) (IC r b u) :=
  eForm r b (eImag b) (eBasis b h)
theorem eTail : E (tailB (endpoint r) b) (tail r b) :=
  eA (eForm r b (eReal b) (eReal b)) (eForm r b (eImag b) (eImag b))

theorem eDet (h : E x u) (g : E y v) (f : E z w) : E (determinant x y z) (det u v w) :=
  eS (eS (eS (eA e1 (eM (eM (eM e2 h) g) f)) (eSq h)) (eSq g)) (eSq f)

theorem eSlope : E (scale (endpoint r)) (d₀ r) := by
  simpa only [d₀, scale, show (10:ℝ)^15 = 1000000000000000 from by norm_num] using
    eD (ek (endpoint r).slope) e1000000000000000

theorem ePowers (h : E x u) (hd : E l δ) : ∀ n,
    E (powersB x l n).1 (powers u δ n).1 ∧ E (powersB x l n).2 (powers u δ n).2
  | 0 => ⟨e1,e0⟩
  | n+1 =>
    let p := ePowers h hd n
    ⟨eS (eM h p.1) (eM hd p.2), eA p.1 (eM h p.2)⟩

theorem eRt (h : E x u) (g : E y v) (f : E z w) (hd : E l δ) :
    E (realTerm (endpoint r) x y z l b) (ReTerm r u v w δ b) :=
  eM (eRC r b g) (eM (ePow (eSlope r) b) (ePowers (eS f (eM h g)) hd b).1)
theorem eIt (h : E x u) (g : E y v) (f : E z w) (hd : E l δ) :
    E (imagTerm (endpoint r) x y z l b) (ImTerm r u v w δ b) :=
  eM (eIC r b g) (eM (ePow (eSlope r) b) (ePowers (eS f (eM h g)) hd b).2)

theorem eMutual (h : E x u) : E (mutualB (endpoint r) x) (mutualCost r u) :=
  let p := eS e1 (eSq h)
  eD (eA (eM e4 (eSum _ _ fun j : Fin 13 => eM (eRC r j h) (ePow (eM (eSlope r) p) j)))
    (eM e2 (eSum _ _ fun j : Fin 13 =>
      eM (eTail r j) (ePow (eM (eSq (eSlope r)) p) j)))) e16

theorem eP (h : E x u) (g : E y v) (f : E z w) (hc : E c e) :
    E (P (endpoint r) x y z c) (Poly.P r u v w e) :=
  let t := eDot h
  let U := eDot g
  let V := eDot f
  let S := eCb (eM (eM h g) f)
  let D := eDet U V t
  let p := eM (eSplit (endpoint r).opening)
    (eA (eA (eM (eCb (eM h f)) (eS V (eM t U))) (eM (eCb (eM h g)) (eS U (eM t V))))
      (eD (eM (eM (eA e1 t) (eSq h)) (eCb (eM g f))) e16))
  let l := eM (eM S (eSplit (endpoint r).charge)) (eS hc (eD (ek (endpoint r).common) e16))
  let a := eA (eA (eA (ePlain r h g f) (eD (eM S (eM e816 (eSplit (endpoint r).tau))) e16)) p) l
  eS (eS (eS a (eM (eM e2 S) (eSum _ _ fun j : Fin 13 => eRt r j t U V D)))
    (eM (eM e2 S) (eSum _ _ fun j : Fin 13 => eRt r j t V U D))) (eM S (eMutual r t))

theorem eQB (h : E x u) (g : E y v) (f : E z w) :
    E (Q (endpoint r) x y z) (Poly.Q r u v w) :=
  let t := eDot h
  let U := eDot g
  let V := eDot f
  let S := eCb (eM (eM h g) f)
  let D := eDet U V t
  let a := eM (eM (eSplit (endpoint r).normal) (eSlope r))
    (eA (eCb (eM h f)) (eCb (eM h g)))
  eS (eS a (eM (eM e2 S) (eSum _ _ fun j : Fin 13 => eIt r j t U V D)))
    (eM (eM e2 S) (eSum _ _ fun j : Fin 13 => eIt r j t V U D))

theorem eKnot : E (knot (endpoint r)) (t₀ r) := eD (eInt _) e100

theorem eMix (j : Fin 19) (h : E x u) (g : E y v) (f : E z w) :
    E (mix (endpoint r) (endpoint j) x y z) (blend r j u v w) :=
  eD (eA (eM (eS (eKnot j) h) g) (eM (eS h (eKnot r)) f)) (eS (eKnot j) (eKnot r))

theorem eSigned (j : Fin 19) (n : ℕ) (h : E x u) (g : E y v) (f : E z w)
    (hs : E l δ) (hc : E c e) :
    E (signed (endpoint r) (endpoint j) x y z l c n)
      (Poly.left r j u v w e + Poly.right r j u v w δ *
        Real.sqrt (det (Poly.dot v) (Poly.dot w) (Poly.dot u))) :=
  eA (eMix r j (eDot h) (eP r h g f hc) (eP j h g f hc))
    (eM (eM hs (eMix r j (eDot h) (eQB r h g f) (eQB j h g f)))
      (fsqrt_sound (t := n) (eDet (eDot g) (eDot f) (eDot h))))

#print axioms eSigned
end
end Thomson18.Marked.Cell

