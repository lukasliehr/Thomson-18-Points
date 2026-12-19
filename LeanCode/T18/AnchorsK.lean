/-!
# Kernel side of the reflective polynomial checks (`Init` only)

Sparse polynomials in three variables with rational coefficients, as lists of terms, and a
mirror of the marked-pair test polynomial of `AnchorsHomogeneous`, `AnchorsPoly` and
`AnchorsTaylor`.  This file imports nothing, so that a module that only evaluates these
functions in the kernel stays small.  The real evaluation and all soundness proofs are in
`T18/AnchorsReflCore.lean`, `T18/AnchorsReflRecord.lean` and `T18/AnchorsReflHorner.lean`.

No operation assumes that its inputs are sorted.  Sorted inputs (descending in `(k,j,i)`)
only make the kernel combine equal monomials.
-/
namespace Thomson18.Anchors.Refl

structure Tm where
  i : Nat
  j : Nat
  k : Nat
  c : Rat

abbrev Pol := List Tm

noncomputable def Tm.same (a b : Tm) : Bool :=
  Nat.beq a.i b.i && (Nat.beq a.j b.j && Nat.beq a.k b.k)

/-- Descending order in `(k,j,i)`. -/
noncomputable def Tm.before (a b : Tm) : Bool :=
  Nat.blt b.k a.k || (Nat.beq a.k b.k && (Nat.blt b.j a.j || (Nat.beq a.j b.j && Nat.blt b.i a.i)))

noncomputable def mergeAux (x : Tm) (rest : Pol → Pol) : Pol → Pol
  | [] => x :: rest []
  | y :: ys =>
    bif x.same y then ⟨x.i, x.j, x.k, x.c + y.c⟩ :: rest ys
    else bif x.before y then x :: rest (y :: ys)
    else y :: mergeAux x rest ys

noncomputable def add : Pol → Pol → Pol
  | [] => fun q => q
  | x :: xs => mergeAux x (add xs)

noncomputable def smul (q : Rat) (p : Pol) : Pol := p.map fun a => ⟨a.i, a.j, a.k, q * a.c⟩

noncomputable def mulTm (x : Tm) (p : Pol) : Pol :=
  p.map fun a => ⟨Nat.add x.i a.i, Nat.add x.j a.j, Nat.add x.k a.k, x.c * a.c⟩

/-- Iterates over the first factor. Put the shorter list first. -/
noncomputable def mul : Pol → Pol → Pol
  | [], _ => []
  | x :: xs, q => add (mulTm x q) (mul xs q)

noncomputable def sub (p q : Pol) : Pol := add p (smul (-1) q)

noncomputable def con (q : Rat) : Pol := [⟨0,0,0,q⟩]
noncomputable def vR : Pol := [⟨1,0,0,1⟩]
noncomputable def vS : Pol := [⟨0,1,0,1⟩]
noncomputable def vT : Pol := [⟨0,0,1,1⟩]

noncomputable def pow (p : Pol) : Nat → Pol
  | 0 => con 1
  | n+1 => mul p (pow p n)

noncomputable def sumRange (f : Nat → Pol) : Nat → Pol
  | 0 => []
  | n+1 => add (sumRange f n) (f n)

noncomputable def sumList : List Pol → Pol
  | [] => []
  | p :: ps => add p (sumList ps)

noncomputable def isZero (p : Pol) : Bool := p.all fun a => decide (a.c = 0)
noncomputable def nonneg (p : Pol) : Bool := p.all fun a => decide (0 ≤ a.c)

theorem andI {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

/-! ## Sorting (merge sort with fuel; correct for any fuel) -/

noncomputable def mergePairs : List Pol → List Pol
  | [] => []
  | [a] => [a]
  | a :: b :: rest => add a b :: mergePairs rest

noncomputable def mergeAll : Nat → List Pol → Pol
  | 0, l => sumList l
  | n+1, l => mergeAll n (mergePairs l)

noncomputable def sortPol (p : Pol) : Pol := mergeAll 14 (p.map fun a => [a])

/-! ## Slices and Horner's rule -/

/-- No term contains the third variable. -/
noncomputable def flat (p : Pol) : Bool := p.all fun a => Nat.beq a.k 0

noncomputable def flatAll (l : List Pol) : Bool := l.all flat

/-- Horner's rule in a polynomial `τ` that replaces the third variable. -/
noncomputable def horner (τ : Pol) : List Pol → Pol
  | [] => []
  | q :: qs => add q (mul τ (horner τ qs))

/-! ## The record polynomial -/

noncomputable def μQ (n k : Nat) : Rat := ((n:Rat) - (k:Rat)) * ((n:Rat) + (k:Rat) + 1)

noncomputable def prodRange (f : Nat → Rat) : Nat → Rat
  | 0 => 1
  | n+1 => prodRange f n * f n

noncomputable def sumQ (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sumQ f n + f n

noncomputable def coefQ (n k : Nat) : Rat := prodRange (fun j => (μQ n j)⁻¹) k
noncomputable def topQ (n k : Nat) : Rat := prodRange (fun j => μQ n j / (2 * ((j:Rat) + 1))) k
noncomputable def wtFQ (n k : Nat) : Rat := if k = 0 then 1 else 2 * coefQ n k

structure Data where
  d : Nat
  b : Rat
  c : Rat
  h : Nat → Rat
  ws : Nat → Nat → Rat

noncomputable def liftPair (z p : Pol) (n : Nat) : Nat → Pol × Pol
  | 0 => (con (topQ n n), [])
  | j+1 =>
    let x := liftPair z p n j
    let k := n - (j+1)
    (smul (μQ n k)⁻¹ (sub (smul (2*((k:Rat)+1)) (mul z x.1)) (mul (sub p (mul z z)) x.2)), x.1)

noncomputable def liftP (z p : Pol) (n k : Nat) : Pol := (liftPair z p n (n-k)).1

noncomputable def cosPair (a b : Pol) : Nat → Pol × Pol
  | 0 => (a, con 1)
  | n+1 =>
    let x := cosPair a b n
    (sub (smul 2 (mul a x.1)) (mul b x.2), x.1)

noncomputable def angleW (u p q : Pol) : Pol := mul q (sub p (mul u u))

noncomputable def angleP (u v p q : Pol) (m : Nat) : Pol :=
  (cosPair (sub (smul 2 (mul p (mul v v))) (angleW u p q))
    (mul (angleW u p q) (angleW u p q)) m).2

noncomputable def termP (D : Data) (u v p q : Pol) (n k : Nat) : Pol :=
  if k % 2 = 0 then
    if D.ws n k = 0 then [] else
      smul (D.ws n k) (mul (liftP u p (n+1) k) (angleP u v p q (k/2)))
  else []

noncomputable def linP (D : Data) (u v p q : Pol) : Pol :=
  sumRange (fun n => sumRange (fun k => termP D u v p q n k) (n+2)) D.d

noncomputable def costTermP (D : Data) (p q : Pol) (n k : Nat) : Pol :=
  if k % 2 = 0 then
    if D.ws n k = 0 then [] else
      smul (D.ws n k * D.ws n k / (2*(D.h n * wtFQ (n+1) k))) (mul (pow p (n+1)) (pow q k))
  else []

noncomputable def costP (D : Data) (p q : Pol) : Pol :=
  sub (con (120*D.b - 8*(sumQ D.h D.d)))
    (sumRange (fun n => sumRange (fun k => costTermP D p q n k) (n+2)) D.d)

noncomputable def cubicP (z : Pol) : Pol :=
  add (add (add (con 1) (smul (1/2) z)) (smul (3/8) (mul z z))) (smul (5/16) (mul z (mul z z)))

noncomputable def taylorP (d a : Rat) (τ : Pol) : Pol :=
  smul a (cubicP (smul (1/(1-d)) (sub τ (con d))))

noncomputable def uP : Pol := sub (con 1) (smul (1/2) (mul vR vR))
noncomputable def vP : Pol := sub (con 1) (smul (1/2) (mul vS vS))

/-- The four arguments of the linear part. -/
noncomputable def argU : Pol := smul (1/2) (add uP vP)
noncomputable def argV : Pol := smul (1/2) (sub uP vP)
noncomputable def argP (τ : Pol) : Pol := smul (1/2) (add (con 1) τ)
noncomputable def argQ (τ : Pol) : Pol := smul (1/2) (sub (con 1) τ)

/-- One degree of the linear part. -/
noncomputable def layerP (D : Data) (τ : Pol) (n : Nat) : Pol :=
  sumRange (fun k => termP D argU argV (argP τ) (argQ τ) n k) (n+2)

/-- The part of `Record.raw` that is independent of the Taylor data, for a given linear part. -/
noncomputable def coreWith (D : Data) (τ : Pol) (lin : Pol) : Pol :=
  add (mul (mul (pow vR 3) (pow vS 3))
        (add (sub (costP D (argP τ) (argQ τ)) (con (12008446745/100000000))) (smul 16 lin)))
      (smul 16 (add (add (mul (pow vR 2) (pow vS 3)) (mul (pow vS 2) (pow vR 3)))
        (smul D.c (add (mul (pow vS 3) (sub vP (mul τ uP)))
                       (mul (pow vR 3) (sub uP (mul τ vP)))))))

noncomputable def coreP (D : Data) (τ : Pol) : Pol :=
  coreWith D τ (sumRange (layerP D τ) D.d)

noncomputable def headP (c d a : Rat) (τ : Pol) : Pol :=
  mul (mul (pow vR 3) (pow vS 3)) (mul (add (con 1) (smul c (add (con 1) τ))) (taylorP d a τ))

noncomputable def rawP (D : Data) (d a : Rat) (τ : Pol) : Pol :=
  add (headP D.c d a τ) (coreP D τ)

/-- The stored layers agree with the computed ones, starting at degree `n`. -/
noncomputable def layersOk (D : Data) (τ : Pol) : Nat → List Pol → Bool
  | _, [] => true
  | n, l :: ls => isZero (sub (layerP D τ n) l) && layersOk D τ (n+1) ls

/-- The interpolated polynomial of a band from stored Taylor-free parts, minus a margin. -/
noncomputable def rowP (cD cE : Rat) (CD CE : List Pol) (lo hi z eps : Rat) (τ : Pol) : Pol :=
  sub (add (mul (sub (con hi) τ) (add (headP cD lo z τ) (horner τ CD)))
           (mul (sub τ (con lo)) (add (headP cE lo z τ) (horner τ CE)))) (con eps)

/-- Minus the product of the two Cauchy margins of a triple. -/
noncomputable def guardP (τ : Pol) : Pol :=
  smul (-1) (mul (sub (add (con 2) (smul 2 τ)) (pow (add uP vP) 2))
                 (sub (sub (con 2) (smul 2 τ)) (pow (sub uP vP) 2)))

/-- `(s^2 - r^2)/2` and the Cauchy penalty of the last cap band. -/
noncomputable def gapP : Pol := smul (1/2) (sub (mul vS vS) (mul vR vR))

noncomputable def extraP : Pol :=
  smul (1/300) (mul (pow gapP 10) (add (sub (mul gapP gapP) (con 2)) (smul 2 vT)))

end Thomson18.Anchors.Refl
