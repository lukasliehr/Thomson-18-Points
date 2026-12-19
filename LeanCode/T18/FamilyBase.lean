import T18.GlobalStaged

/-! One robust degree-five inequality can serve many different graph words.
The masks use lexicographic pair numbers. Every admitted class gets the same
lower bound for that pair, even when other pairs vary independently. -/
noncomputable section
namespace Thomson18.Whole.Factor
open Queue Zonal

def familyEnds : ℕ → ℕ × ℕ
  | 0 => (894427190,715541752)
  | 1 => (1048808848,715541752)
  | 2 => (1122497216,715541752)
  | 3 => (2000000000,1536229149)
  | 4 => (1858063508,1224744871)
  | 5 => (1836305625,1131370849)
  | 6 => (1827487513,1131370849)
  | 7 => (1822711504,1131370849)
  | 8 => (1819716518,1131370849)
  | 9 => (1817662868,1131370849)
  | 10 => (1836305625,1122497216)
  | 11 => (1827487513,1122497216)
  | 12 => (1822711504,1122497216)
  | 13 => (1819716518,1122497216)
  | 14 => (1817662868,1122497216)

  | _ => (0,0)

def familyKnot (c s : ℕ) : ℤ :=
  let u := familyEnds c
  (16 - (s:ℤ))*u.2 + (s:ℤ)*((u.1:ℤ)+1)

def FamilyRows (c : ℕ) (z : Fin 5 → ℤ) (m : ℤ) : Prop :=
  ∀ s : ℕ, s < 16 → ∀ r : Index 5,
    let a := familyKnot c s
    let b := familyKnot c (s+1)
    m ≤ score z (prices 5 a b r) (constant 5 a b r)

def Bounds (m : ℕ → ℕ) (w : ℕ) (pay : Label → Label → ℤ) : Prop :=
  accept (total (decode 5 w) pay) ∧
  ∀ i j, i < j → ∀ c : ℕ, c < 15 → (m (Queue.pairNo i j)).testBit c = true →
    FamilyRows c (products (decode 5 w) i j) (pay i j)

def InFamily (m : ℕ → ℕ) (g : ℕ) : Prop :=
  ∀ i j : Label, i < j → ∃ c : ℕ, c < 15 ∧ (m (Queue.pairNo i j)).testBit c = true ∧
    endpoints g i j = familyEnds c

theorem shared_staged {m : ℕ → ℕ} {w g : ℕ} {pay : Label → Label → ℤ}
    (hw : w < capacity 5) (hs : Bounds m w pay) (ha : InFamily m g) :
    Staged g := by
  refine ⟨w,hw,pay,hs.1,?_⟩
  intro i j hij
  obtain ⟨c,hc,hm,he⟩ := ha i j hij
  refine ⟨.full,?_⟩
  intro t ht r
  have h := hs.2 i j hij c hc hm t ht r
  simpa only [coarse,Stage.step,one_mul,knot,he,scale,if_true,familyKnot] using h

#print axioms shared_staged
end Thomson18.Whole.Factor
