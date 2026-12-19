import T18.QueueKernel

/-! Section 7. Ordinary tree skeletons. A 32-bit split word stores the pair
index, grid index and number of leaves on the left. The left and right
subtrees follow in preorder. Leaves consume no words, have a single leaf,
and may not have any remaining data. -/
namespace Thomson18.Tree
noncomputable section

abbrev Pair := Fin 153
abbrev Cut := Fin 33
abbrev Box := Nat → Nat × Nat
def full : Box := fun _ => (0,32)

def below (b : Box) (i k : Nat) : Box :=
  fun j => if Nat.beq j i then ((b i).1, k) else b j

def above (b : Box) (i k : Nat) : Box :=
  fun j => if Nat.beq j i then (k, (b i).2) else b j

def axis (t : Nat) := Nat.land 255 t
def cut (t : Nat) := Nat.land 255 (Nat.shiftRight t 8)
def leftSize (t : Nat) := Nat.land 65535 (Nat.shiftRight t 16)
def leftCode (t : Nat) :=
  Nat.land (Nat.shiftRight t 32) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 (Nat.sub (leftSize t) 1))) 1)
def rightCode (t : Nat) := Nat.shiftRight t (Nat.mul 32 (leftSize t))

def legal (n t : Nat) (b : Box) : Bool :=
  (Nat.blt (axis t) 153 && Nat.blt (cut t) 33) &&
  (Nat.blt 0 (leftSize t) && Nat.blt (leftSize t) n) &&
  (Nat.blt (b (axis t)).1 (cut t) && Nat.blt (cut t) (b (axis t)).2)

def shape : Nat → Nat → Nat → Box → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Box → Bool) (fun _ _ _ => false)
    (fun _ recu n t b =>
      if Nat.beq n 1 then Nat.beq t 0 else
        legal n t b &&
        (recu (leftSize t) (leftCode t) (below b (axis t) (cut t)) &&
         recu (Nat.sub n (leftSize t)) (rightCode t) (above b (axis t) (cut t))))

inductive Family where
  | cuts | deep | last | transfer | strong
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

structure Ticket where
  target : Nat
  source : Nat
  family : Family
  labels : Queue.Code
  file : Nat
  ordinal : Nat
  leaves : Nat
  tree : Nat

def isTransfer (s : Ticket) := s.family == .transfer

def edgeMatch (s : Ticket) (i j : Queue.Vertex) : Bool :=
  Queue.edge s.target i j == Queue.edge s.source (s.labels.fn i) (s.labels.fn j)

def transferOK (s : Ticket) : Bool :=
  if isTransfer s then s.labels.valid && Queue.allPairs (edgeMatch s)
  else Nat.beq s.target s.source

def shapeOK (s : Ticket) : Bool := shape 96 s.leaves s.tree full

def valid (s : Ticket) : Bool := transferOK s && shapeOK s

end
end Thomson18.Tree

