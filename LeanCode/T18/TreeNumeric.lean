import T18.TreeCover
import T18.OrderedNumerical

/-! Integer formulation for the C09 energy leaves. The rational grid
endpoints are converted to their exact integer square-root floors by
the two defining inequalities. -/
namespace Thomson18.Tree
noncomputable section

def edgeD (f : Family) (c : Nat) : Nat :=
  if f = .transfer then (if c = 0 then 938083151 else 1122497216)
  else if c = 0 then 894427190 else if c = 1 then 1048808848 else 1122497216

def nonedgeD (f : Family) (c d : Nat) : Nat :=
  if f = .transfer then (if c = 0 then 1469693845 else 1122497216)
  else if c = 0 then 1536229149 else if c = 1 then 1224744871 else if 2 ≤ d then 1122497216
  else if f = .strong then 1140175425 else 1131370849

def commonD : Nat → Nat
  | 0 => 2000000000
  | 1 => 1858063508
  | 2 => 1836305625
  | 3 => 1827487513
  | 4 => 1822711504
  | 5 => 1819716518
  | 6 => 1817662868
  | 7 => 1816167025
  | 8 => 1815028896
  | 9 => 1814133871
  | 10 => 1813411574
  | 11 => 1812816404
  | 12 => 1812317514
  | 13 => 1811893289
  | 14 => 1811528134
  | 15 => 1811210515
  | 16 => 1810931717
  | 17 => 1810685032
  | 18 => 1810465213
  | _ => 0

def floors (s : Ticket) (i j : Label) : Nat × Nat :=
  let c := (commonSet s.source i j).card
  if Queue.edge s.source i j then (edgeD s.family c,715541752)
  else (commonD c, nonedgeD s.family c (sparseSet s.source i j).card)

def intGrid (s : Ticket) : Ordered.D6.Grid := fun p k =>
  let ij := Ordered.ends p
  let u := floors s ij.1 ij.2
  ((32 - (k:ℤ))*u.2 + k*((u.1:ℤ)+1))

theorem rdr_eq {x : ℝ} {q : ℕ} (hx : 0 ≤ 2-2*x)
    (hl : (q:ℝ)^2 ≤ 10^18 * (2-2*x)) (hu : 10^18 * (2-2*x) < ((q:ℝ)+1)^2) :
    rdr x = (q:ℝ) := by
  have hsq : (10^9*Real.sqrt (2-2*x))^2 = 10^18 * (2-2*x) := by
    rw [mul_pow,Real.sq_sqrt hx]
    ring
  exact congrArg (Nat.cast : ℕ → ℝ) ((Nat.floor_eq_iff
    (show 0 ≤ (10:ℝ)^9*Real.sqrt (2-2*x) by positivity)).mpr
      ⟨(sq_le_sq₀ (Nat.cast_nonneg q) (by positivity)).mp (hl.trans_eq hsq.symm),
        (sq_lt_sq₀ (by positivity) (by positivity)).mp (hsq.trans_lt hu)⟩)

theorem edgeD_exact (f : Family) (c : ℕ) :
    rdr (edgeLow f c) = (edgeD f c : ℝ) := by
  simp only [edgeD,edgeLow]
  split_ifs <;> apply rdr_eq <;> norm_num

theorem nonedgeD_exact (f : Family) (c d : ℕ) :
    rdr (nonedgeHigh f c d) = (nonedgeD f c d : ℝ) := by
  simp only [nonedgeD,nonedgeHigh]
  split_ifs <;> apply rdr_eq <;> norm_num

theorem commonD_exact (c : ℕ) (hc : c ≤ 18) :
    rdr (commonLow c) = (commonD c : ℝ) := by
  interval_cases c <;> apply rdr_eq <;> norm_num [commonD, commonLow]

theorem floors_exact (s : Ticket) (i j : Label) :
    rdr (interval s i j).1 = ((floors s i j).1 : ℝ) ∧
    rdr (interval s i j).2 = ((floors s i j).2 : ℝ) :=
  have hc : (commonSet s.source i j).card ≤ 18 :=
    (Finset.card_le_univ _).trans_eq (by simp [Queue.Vertex])
  if he : Queue.edge s.source i j = true then
    by simpa only [interval,floors,if_pos he] using
      And.intro (edgeD_exact s.family (commonSet s.source i j).card)
        (show rdr (744/1000) = (↑(715541752:ℕ):ℝ) from rdr_eq (by norm_num) (by norm_num) (by norm_num))
  else
    by simpa only [interval,floors,if_neg he] using
      And.intro (commonD_exact _ hc)
        (nonedgeD_exact s.family (commonSet s.source i j).card (sparseSet s.source i j).card)

theorem intGrid_eq (s : Ticket) : Ordered.D6.realGrid (intGrid s) = grid s := by
  funext p k
  simp [Ordered.D6.realGrid, intGrid, grid, (floors_exact s (Ordered.ends p).1 (Ordered.ends p).2).1,
    (floors_exact s (Ordered.ends p).1 (Ordered.ends p).2).2]
  norm_num

theorem leaf_mono {P Q : Nat → Box → Prop} (imp : ∀ j b, P j b → Q j b)
    {d n t start : Nat} {b : Box} (h : Leaves P d n t b start) : Leaves Q d n t b start := by
  induction d generalizing n t b start
  · exact False.elim h
  case succ d ih =>
    by_cases e : Nat.beq n 1 = true
    · simp only [Leaves, if_pos e] at h ⊢
      exact imp _ _ h
    · simp only [Leaves, if_neg e] at h ⊢
      exact ⟨ih h.1, ih h.2⟩

def IntegerPrices : Prop := ∀ s ∈ archive,
  Leaves (fun _ c => Ordered.D6.Numeric (intGrid s) c) 96 s.leaves s.tree full 0

theorem leafPrices_of (h : IntegerPrices) : LeafPrices :=
  fun s hs =>
    leaf_mono (Q := fun _ c => ∀ Y, Admissible Y → Contains (grid s) (chord Y) c → U < energy Y)
      (fun _ _ hn _ ha hc => Ordered.D6.numerical_sound hn ha ((intGrid_eq s).symm ▸ hc)) (h s hs)

end
end Thomson18.Tree
