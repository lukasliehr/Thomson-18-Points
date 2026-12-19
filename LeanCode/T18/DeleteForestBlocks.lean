import T18.DeleteForest

/-!
Dead roots can be discarded on any dictionary. The implication does
not depend on the future target data or on a choice of old marks.
-/
noncomputable section
open CAP CAP.Enum
open Thomson18.Drawing
open scoped Classical
namespace Thomson18.Deletion.Forest

def Sealed (keys : List Graph) := ∀ g ∈ keys, Dead g
def Reduction (roots rest : List Graph) := ∀ g ∈ roots, Dead g ∨ g ∈ rest
def without (keys roots : List Graph) := roots.filter fun g => !(keys.contains g)

variable {a b c d : List Graph} {xs : List Whole.Block}

theorem Sealed.append (h : Sealed a) (k : Sealed b) : Sealed (a++b) :=
  fun g hg => (List.mem_append.mp hg).elim (h g) (k g)

theorem Sealed.skip (h : Sealed a) (roots : List Graph) :
    Reduction roots (without a roots) :=
  fun g hg => if mem : g ∈ a then .inl (h _ mem)
    else .inr (List.mem_filter.mpr ⟨hg,by simp [mem]⟩)

theorem Sealed.prepend (h : Sealed a) (k : Reduction b c) : Reduction (a++b) c :=
  fun g hg => (List.mem_append.mp hg).elim (fun p => .inl (h g p)) (k g)

theorem Reduction.append (h : Reduction a b) (k : Reduction c d) : Reduction (a++c) (b++d) :=
  fun g hg => (List.mem_append.mp hg).elim
    (fun p => (h g p).imp_right (fun x => List.mem_append.mpr (.inl x)))
    (fun p => (k g p).imp_right (fun x => List.mem_append.mpr (.inr x)))

theorem Reduction.trans (h : Reduction a b) (k : Reduction b c) : Reduction a c :=
  fun g hg => (h g hg).elim Or.inl (k g)

theorem restore (walk : Refine.Walks xs (Refine.Pilot.remaining a)) : Refine.Walks xs a :=
  fun g hg =>
    if prior : g ∈ Trail.Paired.roots then .inl (Trail.Paired.assembled xs g prior)
    else if extra : g ∈ Refine.Pilot.sample then Refine.Pilot.coverage xs g extra
    else
      have old : g ∈ Trail.Pilot.remaining a := List.mem_filter.mpr ⟨hg,by simp [prior]⟩
      walk g (List.mem_filter.mpr ⟨old,by simp [extra]⟩)

theorem restore_all (walk : Refine.Walks xs (Strip.Pilot.remaining a)) : Refine.Walks xs a :=
  ((Strip.Frame.anywhere Strip.Pilot.left_ok a).trans
    (Strip.Frame.anywhere Strip.Pilot.right_ok _)).combine (restore walk)

theorem Reduction.traversal (h : Reduction a b) (gen : Generation.Priority.Reached 18 a)
    (walk : Refine.Walks xs (Strip.Pilot.remaining b)) : Cover.Traversal xs :=
  fun T A n hs hn path env bound =>
    if cut : Cover.CutPair A.edge then .inr (.inr cut)
    else
      have ⟨B,seed,preferred⟩ := Refine.restart hs hn path env
      have conn := Generation.linked_of_no_cut seed.sphere.toRegular preferred.original cut
      have ⟨g,hg,p,read⟩ := Generation.Priority.root gen seed conn
      have goal : Debt.Goal B 5 := ⟨A,n,hn,preferred.original,env⟩
      have live := (h g hg).resolve_left (fun dead => dead B p read goal)
      Refine.resolve read (restore_all walk g live) seed hn preferred env bound

def verify (g : Graph) := frcN g fun x => clear 5 x (Trail.grade 11 11)

theorem verified {g : Graph} (h : verify g = true) : Dead g :=
  dead (Strip.force_ok g (fun x => clear 5 x (Trail.grade 11 11)) h)

/-- A single bit per residual graph. Zero leaves the graph untouched. -/
def selected : ℕ → List Graph → List Graph
  | _,[] => []
  | m,g::gs =>
    let tail := selected (Nat.shiftRight m 1) gs
    if Nat.beq (Nat.land 1 m) 1 then g::tail else tail

theorem list_ok (h : allList verify a = true) : Sealed a :=
  fun g hg => verified ((allList_iff _ _).mp h g hg)

/-- Contiguous blocks contain only the raw graph6 keys. -/
def pack (w : ℕ) : List Graph := (List.range 64).map (slot 156 w)
def block (w : ℕ) := allBelow (fun i => verify (slot 156 w i)) 64

theorem block_ok {w : ℕ} (h : block w = true) : Sealed (pack w) :=
  fun g hg =>
    have ⟨i,mem,eq⟩ := List.mem_map.mp hg
    have valid := (allBelow_iff _ _).mp h i (List.mem_range.mp mem)
    verified (g := g) ((congrArg verify eq).symm.trans valid)

def Checks (words : List ℕ) := ∀ w ∈ words, block w = true

theorem Checks.of_bool {words : List ℕ} (h : allList block words = true) : Checks words :=
  (allList_iff _ _).mp h

theorem Checks.append {words more : List ℕ} (h : Checks words) (k : Checks more) :
    Checks (words++more) :=
  fun w mem => (List.mem_append.mp mem).elim (h w) (k w)

theorem Checks.sealed {words : List ℕ} (h : Checks words) : Sealed (words.flatMap pack) :=
  fun g hg =>
    have ⟨w,mem,key⟩ := List.mem_flatMap.mp hg
    block_ok (h _ mem) g key

#print axioms Reduction.traversal
#print axioms Checks.sealed
end Thomson18.Deletion.Forest

