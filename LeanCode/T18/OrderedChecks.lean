import T18.OrderedData
import T18.QueueCheck
import T18.QueueFinalData

/-! C11 and the two terminal interval inclusions of C12. -/
noncomputable section
namespace Thomson18.Ordered
open CAP.Enum

def graphMove (m : Move) : Bool :=
  m.valid && Queue.allPairs fun i j =>
    Queue.adjacent adj i j == Queue.adjacent adj (m.labels.fn i) (m.labels.fn j)

def identityOK := Queue.allV fun i => m0.labels.fn i == i
def closureOK := allList (fun m => allList (fun n => moves.any (fun k =>
  Queue.allV fun i => m.labels.fn (n.labels.fn i) == k.labels.fn i)) moves) moves

def direction (c : Cut) : Direction :=
  directions[c.dir]?.getD ⟨false,0,0⟩

def high (c : Cut) := (direction c).high

def threshold (c : Cut) :=
  if high c then Nat.add (direction c).center c.width
  else Nat.sub (direction c).center c.width

def member (c : Cut) (i : Pair) :=
  Nat.beq (Nat.land 1 (Nat.shiftRight (direction c).members i.val)) 1

def nextOK (a : Stage) (c : Cut) (i : Pair) : Bool :=
  let old := entry a.start i
  let target := entry a.stop i
  let k := threshold c
  member c i &&
  (Nat.blt old.1 k && Nat.blt k old.2) &&
  (if high c then Nat.beq target.2 k else Nat.beq target.1 k)

def rowOK (a : Stage) (c : Cut) : Bool :=
  (Nat.blt c.dir 35 && Nat.blt 0 c.width) &&
  ((high c || Nat.ble c.width (direction c).center) &&
   ((Nat.ble c.p.val (a.partner c).val) &&
    (nextOK a c c.p && nextOK a c (a.partner c))))

def covers (a : Stage) (i : Pair) (h : Bool) (k : Nat) (c : Cut) :=
  ((i == c.p) || (i == a.partner c)) && ((high c == h) && (threshold c == k))

def follows (a : Stage) (i : Pair) :=
  let t := entry a.stop i
  let b := entry a.start i
  (Nat.beq b.1 t.1 || a.rows.any (covers a i false t.1)) &&
  (Nat.beq b.2 t.2 || a.rows.any (covers a i true t.2))

/-- For each stage the selected involution and the identity give all
actions of the stabilizer of its source box on the pair indices. -/
def stabOK (a : Stage) : Bool :=
  (moves.any fun m => m.action == a.move.action && m.labels.fwd == a.move.labels.fwd) &&
  allList (fun m =>
    (m.action == m0.action) || (m.action == a.move.action) || !(stable a.start m)) moves

def valid (a : Stage) : Bool :=
  a.move.valid &&
  (stable a.start a.move &&
   ((every fun p => a.move.send (a.move.send p) == p) && every (follows a)))

def extra (a : Stage) : Bool :=
  stabOK a && (allList (rowOK a) a.rows &&
    decide (a.rows.map fun c => (c.dir,c.p)).Nodup)

def inside (b b' : Nat) := every fun p =>
  Nat.ble (entry b' p).1 (entry b p).1 && Nat.ble (entry b p).2 (entry b' p).2

def link : List Stage → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool)
    (fun x y => Nat.beq x y)
    (fun a _ ih x y => Nat.beq x a.start && ih a.stop y)

def recordOK (r : Queue.Row) : Bool :=
  if Queue.cuts.contains r.graph then
    ((r.graph == graphA) && (r.box == boxA0)) ||
    ((r.graph == graphB) && (r.box == boxB0))
  else true

set_option maxRecDepth 22000
set_option maxHeartbeats 16000000

theorem group_check :
    moves.length = 16 ∧ (moves.map fun m => m.labels.fwd).Nodup ∧
    m0.labels.fwd ∈ (moves.map fun m => m.labels.fwd) ∧
    identityOK = true ∧ closureOK = true ∧ allList graphMove moves = true ∧
    directions.length = 35 := by decide +kernel

theorem record_check : allList recordOK Queue.records = true := by decide +kernel

theorem counts :
    stagesA.length = 10 ∧ (stagesA.flatMap Stage.rows).length = 267 ∧
    stagesB.length = 22 ∧ (stagesB.flatMap Stage.rows).length = 577 := by decide +kernel

theorem chainA : link stagesA boxA0 boxA10 = true := by decide +kernel
theorem chainB : link stagesB boxB0 boxB22 = true := by decide +kernel
theorem terminalA : inside boxA10 Queue.flipBox = true := by decide +kernel
theorem terminalB : inside boxB22 Queue.flipBox = true := by decide +kernel

theorem validA : allList valid stagesA = true := by decide +kernel
theorem validB : allList valid stagesB = true := by decide +kernel
theorem extraA : allList extra stagesA = true := by decide +kernel
theorem extraB : allList extra stagesB = true := by decide +kernel

end Thomson18.Ordered

