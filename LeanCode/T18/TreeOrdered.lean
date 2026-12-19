import T18.Tree
import T18.OrderedKernel

/-! Induction for the ordered trees of §7. The witness need only provide
the actual transports used in the split. The proof never assumes that all
the moves of a larger group preserve the current runs. -/
namespace Thomson18.Tree
open Thomson18.Ordered
open scoped RealInnerProductSpace Classical
noncomputable section

def chord (Y : Configuration) (i : Pair) : ℝ :=
  ‖Y (ends i).1 - Y (ends i).2‖

def product (Y : Configuration) (i : Pair) : ℝ :=
  ⟪Y (ends i).1, Y (ends i).2⟫

abbrev Order := List (Pair × Pair)
def InOrder (o : Order) (Y : Configuration) : Prop :=
  ∀ ij ∈ o, chord Y ij.1 ≤ chord Y ij.2

theorem chord_sq {Y : Configuration} (h : Admissible Y) (i : Pair) :
    chord Y i ^ 2 = 2 - 2 * product Y i := by
  rw [chord, norm_sub_sq_real, h.2, h.2, product]
  ring

theorem chord_order {Y : Configuration} (h : Admissible Y) {i j : Pair}
    (hp : product Y j ≤ product Y i) : chord Y i ≤ chord Y j := by
  nlinarith only [chord_sq h i, chord_sq h j, hp,
    (show 0 ≤ chord Y i from norm_nonneg _), (show 0 ≤ chord Y j from norm_nonneg _)]

variable {o : Order} {g : Grid} {b c : Box} {Y : Configuration} {i j : Pair}

def Possible (g : Grid) (o : Order) (b : Box) (Y : Configuration) :=
  Low Y ∧ InOrder o Y ∧ Contains g (chord Y) b

structure Stable (g : Grid) (o : Order) (b : Box) (s : Move) : Prop where
  valid : s.valid = true
  grid : ∀ i, g (s.send i) = g i
  box : ∀ i : Pair, b (s.send i).val = b i.val
  order : ∀ ij ∈ o, (s.send ij.1, s.send ij.2) ∈ o

def labelMove (s : Move) (h : s.valid = true) :=
  s.labels.perm (Bool.and_eq_true_iff.mp h).1

theorem chord_perm (s : Move) (h : s.valid = true) (Y : Configuration) (i : Pair) :
    chord (Y ∘ labelMove s h) i = chord Y (s.send i) :=
  let ok : imageOK s i = true := every_sound (Bool.and_eq_true_iff.mp h).2 i
  (Bool.or_eq_true_iff.mp ok).elim
    (fun f => by rw [chord, chord, eq_of_beq f]; rfl)
    (fun f => by rw [chord, chord, eq_of_beq f]; exact norm_sub_rev _ _)

theorem move {s : Move} (hs : Stable g o b s) (hy : Possible g o b Y) :
    Possible g o b (Y ∘ labelMove s hs.valid) :=
  ⟨low_perm hy.1 _, fun ij hij => by
     simpa only [chord_perm] using hy.2.1 _ (hs.order ij hij),
   fun i => by simpa only [chord_perm, hs.grid, hs.box] using hy.2.2 (s.send i)⟩

/-- A simultaneous weakening or order-based tightening. Keeping the old
adjacent segment when an endpoint lands exactly on a grid point is valid. -/
def Trims (g : Grid) (o : Order) (b c : Box) : Prop :=
  ∀ i : Pair,
    (g i (c i.val).1 ≤ g i (b i.val).1 ∨
       ∃ j : Pair, (j,i) ∈ o ∧ g i (c i.val).1 ≤ g j (b j.val).1) ∧
    (g i (b i.val).2 ≤ g i (c i.val).2 ∨
       ∃ j : Pair, (i,j) ∈ o ∧ g j (b j.val).2 ≤ g i (c i.val).2)

set_option maxHeartbeats 1200000 in
theorem trim (hc : Trims g o b c) (hy : Possible g o b Y) : Possible g o c Y :=
  ⟨hy.1, hy.2.1, fun i =>
    ⟨(hc i).1.elim (fun v => v.trans (hy.2.2 i).1) fun h =>
       let ⟨j, hj, v⟩ := h
       v.trans ((hy.2.2 j).1.trans (hy.2.1 (j,i) hj)),
     (hc i).2.elim (fun v => (hy.2.2 i).2.trans v) fun h =>
       let ⟨j, hj, v⟩ := h
       (hy.2.1 (i,j) hj).trans ((hy.2.2 j).2.trans v)⟩⟩

def Side (high : Bool) (t x : ℝ) : Prop := if high then t ≤ x else x ≤ t

theorem other {high : Bool} {t x : ℝ} (h : ¬ Side high t x) : Side (!high) t x := by
  cases high <;> exact le_of_not_ge h

def common (high : Bool) (r : Set Nat) (k : Nat) (b : Box) : Box :=
  fun j => if j ∈ r then (if high then (k,(b j).2) else ((b j).1,k)) else b j

theorem restrict (high : Bool) (r : Set Nat) (k : Nat) (hy : Possible g o b Y)
    (hr : ∀ j : Pair, j.val ∈ r → Side high (g j k) (chord Y j)) :
    Possible g o (common high r k b) Y :=
  ⟨hy.1, hy.2.1, fun j =>
    if hj : j.val ∈ r then by
      cases high <;> simp [common, hj, (hy.2.2 j).1, (hy.2.2 j).2] <;> exact hr j hj
    else by simpa [common,hj] using hy.2.2 j⟩

/-- The distinguished coordinate i can be moved onto any claimed orbit
member by an explicit label action preserving the whole state. -/
def Orbit (g : Grid) (o : Order) (b : Box) (i : Pair) (r : Set Nat) : Prop :=
  ∀ j : Pair, j.val ∈ r → j = i ∨ ∃ s, Stable g o b s ∧ s.send i = j

theorem slide {r : Set Nat} (hr : Orbit g o b i r) (hj : j.val ∈ r)
    (hy : Possible g o b Y) :
    ∃ Z, Possible g o b Z ∧ chord Z i = chord Y j ∧ g i = g j :=
  (hr j hj).elim (fun e => e.symm ▸ ⟨Y,hy,rfl,rfl⟩) fun h =>
    let ⟨s, hs, he⟩ := h
    ⟨_, move hs hy, (chord_perm s hs.valid Y i).trans (congrArg (chord Y) he),
      (hs.grid i).symm.trans (congrArg g he)⟩


/-- Closed ordered tree. Every fork must account for both children. -/
inductive Refutes (g : Grid) (o : Order) : Box → Prop
  | leaf {b : Box} (price : ∀ Y, Admissible Y → Contains g (chord Y) b → U < energy Y) :
      Refutes g o b
  | empty {b : Box} {i j : Pair} (ord : (i,j) ∈ o) (strict : g j (b j.val).2 < g i (b i.val).1) :
      Refutes g o b
  | tighten {b c : Box} (hc : Trims g o b c) (child : Refutes g o c) : Refutes g o b
  | fork {b : Box} {i : Pair} {r : Set Nat} (hr : Orbit g o b i r) (high : Bool) (k : Nat)
      (all : Refutes g o (common high r k b))
      (one : Refutes g o (common (!high) {i.val} k b)) : Refutes g o b

theorem Refutes.sound (h : Refutes g o b) : ∀ Y, ¬Possible g o b Y := by
  induction h
  case leaf b price =>
    exact fun Y hy => hy.1.2.not_gt (price Y hy.1.1 hy.2.2)
  case empty b i j ord strict =>
    exact fun _ hy => strict.not_ge <|
      (hy.2.2 i).1.trans ((hy.2.1 (i,j) ord).trans (hy.2.2 j).2)
  case tighten b c hc _ ih =>
    exact fun Y hy => ih Y (trim hc hy)
  case fork b i r hr high k _ _ ihAll ihOne =>
    exact fun Y hy =>
      if h : ∀ j : Pair, j.val ∈ r → Side high (g j k) (chord Y j) then
        ihAll Y (restrict high r k hy h)
      else
        let ⟨j,hj⟩ := not_forall.mp h
        let ⟨hm,hx⟩ := Classical.not_imp.mp hj
        let ⟨Z,hz,e,e'⟩ := slide hr hm hy
        have side : Side (!high) (g i k) (chord Z i) := by rw [e,e']; exact other hx
        ihOne Z (restrict (!high) {i.val} k hz fun l hl =>
          have hl' : l = i := Fin.ext hl
          hl'.symm ▸ side)

end
end Thomson18.Tree

