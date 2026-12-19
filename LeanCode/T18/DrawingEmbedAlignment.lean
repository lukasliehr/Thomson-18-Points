import T18.DrawingEmbedPacked
import T18.DrawingEmbedRoutes

/-!
# Aligning a deletion prefix against a generation bank

Every checked interval is an equality between two exact list suffixes.
Joining adjacent intervals costs one use of associativity, independently
of how many roots they contain. The packed form reads 64 little-endian
156-bit graph keys after a 320-bit tag field, as in Forest.Range.
-/
noncomputable section
open CAP CAP.Enum
namespace Thomson18.Generation.Packed.Alignment
set_option autoImplicit false

variable {b : Bank} {lo mid hi n : ℕ} {xs ys : List Graph}

def Window (b : Bank) (lo hi : ℕ) (keys : List Graph) : Prop :=
  (b.list.map plain).drop lo = keys ++ (b.list.map plain).drop hi

theorem Window.empty (b : Bank) (lo : ℕ) : Window b lo lo [] := by
  simp [Window]

theorem Window.concat (a : Window b lo mid xs) (c : Window b mid hi ys) :
    Window b lo hi (xs ++ ys) := by
  unfold Window at *
  rw [a,c,List.append_assoc]

theorem Window.prefix (h : Window b 0 hi xs) :
    b.list.map plain = xs ++ (b.list.map plain).drop hi := by
  simpa only [Window,List.drop_zero] using h

theorem Window.tail (h : Window b 0 hi xs) :
    ∃ tail, b.list.map plain = xs ++ tail :=
  ⟨_,h.prefix⟩

theorem Window.reached (h : Window b 0 hi xs)
    (full : Priority.Reached n (b.list.map plain)) :
    Priority.Reached n (xs ++ (b.list.map plain).drop hi) :=
  by rw [h.prefix] at full; exact full

def hit (b : Bank) (i x : ℕ) :=
  match b.lookup i with
  | none => false
  | some y => Nat.beq (plain y) x

private theorem drop_eq {i g : ℕ} (h : xs[i]? = some g) :
    xs.drop i = g :: xs.drop (i+1) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      have e : a = g := Option.some.inj h
      subst a
      rfl
    | succ j => exact ih h

theorem Window.single (ok : b.good = true) {g : Graph} (h : hit b lo g = true) :
    Window b lo (lo+1) [g] := by
  unfold hit at h
  split at h
  · contradiction
  · rename_i y e
    have read : (b.list.map plain)[lo]? = some g := by
      rw [List.getElem?_map,← b.correct ok,e]
      exact congrArg some (Nat.eq_of_beq_eq_true h)
    exact drop_eq read

def test (b : Bank) (lo count : ℕ) (key : ℕ → Graph) :=
  allBelow (fun j => hit b (Nat.add lo j) (key j)) count

theorem Window.range (ok : b.good = true) {key : ℕ → Graph}
    (h : test b lo n key = true) :
    Window b lo (lo+n) ((List.range n).map key) := by
  induction n with
  | zero => simpa using Window.empty b lo
  | succ n ih =>
    have all := (allBelow_iff _ _).mp h
    have prior : test b lo n key = true :=
      (allBelow_iff _ _).mpr fun i hi => all _ (Nat.lt_succ_of_lt hi)
    rw [List.range_succ,List.map_append]
    exact (ih prior).concat (Window.single ok (all n (Nat.lt_succ_self n)))

def listTest (b : Bank) (hi : ℕ) : List Graph → ℕ → Bool
  | [],j => Nat.beq j hi
  | x::l,j => hit b j x && listTest b hi l (Nat.succ j)

theorem Window.of_list (ok : b.good = true) (h : listTest b hi xs lo = true) :
    Window b lo hi xs := by
  induction xs generalizing lo with
  | nil =>
    have e : lo = hi := Nat.eq_of_beq_eq_true h
    subst hi
    exact Window.empty _ _
  | cons x l ih =>
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
    exact (Window.single ok a).concat (ih c)

def key (w : ℕ) := slot 156 (Nat.shiftRight w 320)
def keys (w : ℕ) := (List.range 64).map (key w)

def words (b : Bank) (hi : ℕ) : List ℕ → ℕ → Bool
  | [],j => Nat.beq j hi
  | w::ws,j => test b j 64 (key w) && words b hi ws (Nat.add j 64)

theorem Window.of_words (ok : b.good = true) {ws : List ℕ}
    (h : words b hi ws lo = true) : Window b lo hi (ws.flatMap keys) := by
  induction ws generalizing lo with
  | nil =>
    have e : lo = hi := Nat.eq_of_beq_eq_true h
    subst hi
    exact Window.empty _ _
  | cons w l ih =>
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
    rw [List.flatMap_cons]
    exact (Window.range ok a).concat (ih c)

#print axioms Window.prefix
#print axioms Window.reached
#print axioms Window.of_list
#print axioms Window.of_words
end Thomson18.Generation.Packed.Alignment

