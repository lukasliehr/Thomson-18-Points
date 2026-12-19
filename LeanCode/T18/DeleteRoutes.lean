import T18.DeleteFunded

/-!
A dictionary of terminal replies. Bits 0–155 are the complete source
key. A non-cut payload has a ten-bit block number, a twelve-bit index
and both ninety-bit permutations. Block 1023 denotes a cut reply.
Every position is validated independently of the traversal order.
-/
noncomputable section
open CAP CAP.Enum
open Thomson18.Drawing
open Thomson18.Queue (vertex edge Code allPairs)
namespace Thomson18.Deletion.Images

structure Book where
  size : ℕ
  data : ℕ

def source (record : ℕ) := Nat.land record (mask 156)
def payload (record : ℕ) := Nat.shiftRight record 156
def address (w : ℕ) := Nat.land w 1023
def index (w : ℕ) := Nat.land 4095 (Nat.shiftRight w 10)
def perm (w : ℕ) : Code :=
  ⟨Nat.land (mask 90) (Nat.shiftRight w 22),Nat.land (mask 90) (Nat.shiftRight w 112)⟩
def label (w i : ℕ) := vertex (Nat.land 31 (Nat.shiftRight w i))
def cut (w : ℕ) : Cut :=
  ⟨label w 10,label w 15,label w 20,label w 25,Nat.shiftRight w 30⟩

def compare (g : Graph) (p : Code) (k : Graph) :=
  allPairs fun i j => edge k i j == edge g (p.fn i) (p.fn j)

def matchAt (xs : List Whole.Block) (g b i : ℕ) (p : Code) :=
  p.valid && match xs[b]? with
    | none => false
    | some block => Nat.blt i block.n && frcN (Whole.key block i) (compare g p)

theorem match_ok {xs : List Whole.Block} {g b i : ℕ} {p : Code}
    (h : matchAt xs g b i p = true) : targetMatch xs g b i p = true :=
  match hit : xs[b]? with
  | none => by simp [matchAt,hit] at h
  | some block => by simpa only [matchAt,hit,Strip.force,compare,targetMatch] using h

def response (xs : List Whole.Block) (g w : ℕ) :=
  if Nat.beq (address w) 1023 then cutOK g (cut w)
  else matchAt xs g (address w) (index w) (perm w)

def review (xs : List Whole.Block) (record : ℕ) :=
  frcN (source record) fun g => frcN (payload record) (response xs g)

def Book.word (book : Book) (i : ℕ) := slot 360 book.data i

def Book.valid (book : Book) (xs : List Whole.Block) :=
  allBelow (fun i => frcN (book.word i) (review xs)) book.size

def Book.seen (book : Book) (g : Graph) :=
  (List.range book.size).any fun i => Nat.beq (source (book.word i)) g

variable {g : Graph} {T : Atlas} {p : Equiv.Perm Label} {xs : List Whole.Block}

theorem response_ok {w : ℕ} (read : Reads T g p)
    (h : response xs g w = true) : Outcome xs T :=
  if flag : Nat.beq (address w) 1023 = true then
    have good : cutOK g (cut w) = true := (if_pos flag).symm.trans h
    .inr (.inr (read.cut good))
  else
    have good : matchAt xs g (address w) (index w) (perm w) = true :=
      (if_neg flag).symm.trans h
    .inr (.inl (read.image (match_ok good)))

theorem review_ok {record : ℕ} (h : review xs record = true) :
    response xs (source record) (payload record) = true :=
  Strip.force_ok (payload record) (response xs (source record))
    (Strip.force_ok (source record) (fun x => frcN (payload record) (response xs x)) h)

theorem Book.answer {b : Book} (checked : b.valid xs = true)
    (read : Reads T g p) (hit : b.seen g = true) : Outcome xs T :=
  have ⟨i,hi,mem⟩ := List.any_eq_true.mp hit
  have accepted := (allBelow_iff _ _).mp checked i (List.mem_range.mp hi)
  have matchRow := review_ok (Strip.force_ok (b.word i) (review xs) accepted)
  have origin : Reads T (source (b.word i)) p := (Nat.beq_eq.mp mem).symm ▸ read
  response_ok origin matchRow

#print axioms Book.answer
end Thomson18.Deletion.Images

