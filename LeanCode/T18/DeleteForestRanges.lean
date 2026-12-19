import T18.DeleteForestTrial

/-!
A run of 64 consecutive keys is encoded by one word. Its low 320 bits
contain five-bit tags. A vertex requests the first-step test, 18 requests
the conservative forest, and a larger tag leaves the key for later.
-/
noncomputable section
open CAP CAP.Enum
namespace Thomson18.Deletion.Forest.Range

def tag (w i : ℕ) := slot 5 w i
def key (w : ℕ) := slot 156 (Nat.shiftRight w 320)
def keep (w i : ℕ) := Nat.blt 18 (tag w i)

def run (g t : ℕ) :=
  if Nat.blt t 18 then frcN g fun x => Strip.verify x (Queue.vertex t)
  else verify g

theorem short {g : Graph} {z : Queue.Vertex} (h : Strip.verify g z = true) : Dead g :=
  fun _ _ read => Trail.Row.no_target (b := Strip.row g z) (Strip.exclude h) read

theorem run_ok {g t : ℕ} (h : run g t = true) : Dead g :=
  if e : Nat.blt t 18 = true then
    have step : frcN g (fun x => Strip.verify x (Queue.vertex t)) = true :=
      (if_pos e).symm.trans h
    short (g := g) (z := Queue.vertex t) (Strip.force_ok g (fun x => Strip.verify x (Queue.vertex t)) step)
  else verified (g := g) ((if_neg e).symm.trans h)

def keys (w : ℕ) := (List.range 64).map (key w)
def rest (w : ℕ) := ((List.range 64).filter (keep w)).map (key w)
def good (w : ℕ) := allBelow (fun i => keep w i || run (key w i) (tag w i)) 64

theorem one {w : ℕ} (ok : good w = true) : Reduction (keys w) (rest w) :=
  fun g hg =>
    have ⟨i,hi,eq⟩ := List.mem_map.mp hg
    have hit := (allBelow_iff _ _).mp ok i (List.mem_range.mp hi)
    (Bool.or_eq_true_iff.mp hit).elim
      (fun on => .inr (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,on⟩,eq⟩))
      (fun h => .inl (run_ok (g := g) (t := tag w i)
        ((congrArg (fun q => run q (tag w i)) eq).symm.trans h)))

theorem batch : ∀ ws : List ℕ, allList good ws = true →
    Reduction (ws.flatMap keys) (ws.flatMap rest)
  | [],_ => fun _ h => nomatch h
  | w::ws,h =>
    have hits : good w = true ∧ allList good ws = true := Bool.and_eq_true_iff.mp h
    (one hits.1).append (batch ws hits.2)

theorem concat {ws ys : List ℕ} (first : allList good ws = true) (second : allList good ys = true) :
    allList good (ws++ys) = true :=
  (allList_iff _ _).mpr fun w hw => (List.mem_append.mp hw).elim
    ((allList_iff _ _).mp first w) ((allList_iff _ _).mp second w)

theorem length : ∀ ws : List ℕ, (ws.flatMap keys).length = 64 * ws.length
  | [] => rfl
  | w::ws =>
    have prior := length ws
    have here : (keys w).length = 64 := by simp [keys]
    have sum : (keys w ++ ws.flatMap keys).length = 64 + 64 * ws.length :=
      List.length_append.trans (congrArg₂ Nat.add here prior)
    sum.trans ((Nat.add_comm _ _).trans (Nat.mul_succ 64 ws.length).symm)

theorem traversal {a b tail : List Graph} {xs : List Whole.Block} (h : Reduction a b)
    (generation : Generation.Priority.Reached 18 (a++tail))
    (walk : Refine.Walks xs (Trial.remaining (b++tail))) : Cover.Traversal xs :=
  have identity : Reduction tail tail := fun _ hk => Or.inr hk
  ((h.append identity).trans (Trial.closed.skip _)).traversal generation walk

#print axioms batch
#print axioms traversal
end Thomson18.Deletion.Forest.Range

