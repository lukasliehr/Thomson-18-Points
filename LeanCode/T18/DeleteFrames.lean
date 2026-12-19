import T18.DeleteStrip
import T18.DeleteRefinePilot

/-!
Two packed streams per frame. The key stream has a 156-bit entry per
seed. The five-bit tag either supplies a witness vertex or leaves the
seed on the residual list. Concatenate frames without looking up keys.
-/

noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (vertex)
namespace Thomson18.Deletion.Strip

/-- A claim quantified over the eventual dictionary. -/
def Reduction (roots rest : List Graph) :=
  ∀ (xs : List Whole.Block), ∀ g ∈ roots, Refine.Answer xs g ∨ g ∈ rest

namespace Reduction
variable {xs : List Whole.Block} {a b c d : List Graph}

theorem append (l : Reduction a b) (r : Reduction c d) :
    Reduction (a++c) (b++d) :=
  fun xs g hg => (List.mem_append.mp hg).elim
    (fun h => (l xs g h).imp_right (fun e => List.mem_append.mpr (.inl e)))
    (fun h => (r xs g h).imp_right (fun e => List.mem_append.mpr (.inr e)))

theorem trans (l : Reduction a b) (r : Reduction b c) : Reduction a c :=
  fun xs g hg => (l xs g hg).elim Or.inl (r xs g)

theorem combine (h : Reduction a b) (r : Refine.Walks xs b) : Refine.Walks xs a :=
  fun g hg => (h xs g hg).elim id (r g)

theorem traversal (h : Reduction a b) (generation : Generation.Priority.Reached 18 a)
    (other : Refine.Walks xs (Refine.Pilot.remaining b)) : Cover.Traversal xs :=
  Refine.Pilot.traversal_of_remaining generation fun g hg =>
    have ⟨prior,second⟩ := List.mem_filter.mp hg
    have ⟨ha,first⟩ := List.mem_filter.mp prior
    (h xs g ha).elim id fun hb =>
      other _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hb,first⟩,second⟩)

end Reduction

def tagged (g t : ℕ) :=
  !Nat.blt t 18 || frcN g fun k => verify k (vertex t)

theorem forced {on : Bool} (f : ℕ → Bool) {key g : ℕ} (he : key = g)
    (e : on = true) (h : (!on || frcN key f) = true) : f g = true :=
  have doneKey := (Bool.or_eq_true_iff.mp h).resolve_left (by simp [e])
  (congrArg f he).symm.trans (force_ok key f doneKey)

theorem answer_row (xs : List Whole.Block) (r : Trail.Row) (ok : r.exclude = true) :
    Refine.Answer xs r.g :=
  Or.inl ⟨[],r.tree,by simp,Bool.or_eq_true_iff.mpr
    (Or.inr (Trail.Row.walk (b := r) ok))⟩

theorem answer (xs : List Whole.Block) (g : Graph) (z : Queue.Vertex)
    (ok : verify g z = true) : Refine.Answer xs g :=
  answer_row xs (row g z) (exclude (g := g) (z := z) ok)

theorem tagged_ok (xs : List Whole.Block) {tag key g : ℕ}
    (eq : key = g) (on : Nat.blt tag 18 = true) (h : tagged key tag = true) :
    Refine.Answer xs g :=
  answer xs g (vertex tag)
    (forced (on := Nat.blt tag 18) (fun k => verify k (vertex tag)) eq on h)

structure Frame where
  size : ℕ
  keys : ℕ
  tags : ℕ

namespace Frame

def key (b : Frame) (i : ℕ) := slot 156 b.keys i
def tag (b : Frame) (i : ℕ) := slot 5 b.tags i
def enabled (b : Frame) (i : ℕ) := Nat.blt (b.tag i) 18

def valid (b : Frame) :=
  allBelow (fun i => tagged (b.key i) (b.tag i)) b.size

def roots (b : Frame) := (List.range b.size).map b.key
def doneKeys (b : Frame) := ((List.range b.size).filter b.enabled).map b.key
def residual (b : Frame) :=
  ((List.range b.size).filter fun i => !b.enabled i).map b.key

variable {b : Frame}

theorem verified (ok : b.valid = true) (xs : List Whole.Block) :
    Refine.Walks xs b.doneKeys :=
  fun g hg =>
    have ⟨i,mem,eq⟩ := List.mem_map.mp hg
    have ⟨h,on⟩ := List.mem_filter.mp mem
    have check := (allBelow_iff _ _).mp ok i (List.mem_range.mp h)
    tagged_ok xs (tag := b.tag i) (key := b.key i) (g := g) eq on check

theorem reduce (ok : b.valid = true) : Reduction b.roots b.residual :=
  fun xs g hg =>
    have ⟨i,h,eq⟩ := List.mem_map.mp hg
    if on : b.enabled i = true then
      .inl (verified ok xs g (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨h,on⟩,eq⟩))
    else .inr (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨h,by simp [on]⟩,eq⟩)

/-- Convenient for small pilots on a different list order. Prefer
reduce and Reduction.append for successively aligned input frames. -/
def past (b : Frame) (roots : List Graph) :=
  roots.filter fun g => !(b.doneKeys.contains g)

theorem anywhere (ok : b.valid = true) (roots : List Graph) : Reduction roots (past b roots) :=
  fun xs g hg =>
    if mem : g ∈ b.doneKeys then .inl (verified ok xs g mem)
    else .inr (List.mem_filter.mpr ⟨hg,by simp [mem]⟩)

#print axioms reduce
#print axioms Reduction.traversal
end Frame
end Thomson18.Deletion.Strip

