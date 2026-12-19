import T18.DeleteFlexible

/-!
Dense intervals. A ten-bit block address is used only by a shared
reply dictionary. The root stream carries 156 key bits and four bits
for the single price column to try before a dictionary lookup.
-/

noncomputable section
open CAP CAP.Enum
namespace Thomson18.Deletion.Images

structure Packet where
  n : ℕ
  data : ℕ

namespace Packet
def key (entry : ℕ) := Nat.land entry (mask 156)
def column (entry : ℕ) : Fin 9 := ⟨(Nat.shiftRight entry 156)%9,Nat.mod_lt _ (by decide)⟩
def entries (p : Packet) (i : ℕ) := slot 160 p.data i
def keys (p : Packet) := (List.range p.n).map fun i => key (p.entries i)
def test (b : Book) (entry : ℕ) := Flexible.verify b (column entry) (key entry)
def valid (b : Book) (p : Packet) :=
  allBelow (fun i => frcN (p.entries i) (test b)) p.n

variable {xs : List Whole.Block} {b : Book} {p : Packet}

theorem done (book : Flexible.accepted b xs = true) (h : valid b p = true) :
    Done xs p.keys :=
  fun _ hg =>
    have ⟨i,mem,eq⟩ := List.mem_map.mp hg
    have ok := Strip.force_ok (p.entries i) (test b)
      ((allBelow_iff _ _).mp h i (List.mem_range.mp mem))
    have certified := Flexible.sound (g := key (p.entries i)) (col := column (p.entries i)) book ok
    (congrArg (Solved xs) eq).mp certified

def Checked (book : Book) (ps : List Packet) := ∀ p ∈ ps, valid book p = true

variable {ps qs : List Packet}

theorem Checked.of_bool (h : allList (valid b) ps = true) : Checked b ps :=
  (allList_iff _ _).mp h

theorem Checked.append (h : Checked b ps) (k : Checked b qs) : Checked b (ps++qs) :=
  fun p hp => (List.mem_append.mp hp).elim (h p) (k p)

theorem Checked.complete (h : Checked b ps) (book : Flexible.accepted b xs = true) :
    Done xs (ps.flatMap keys) :=
  fun g hg =>
    have ⟨p,mem,key⟩ := List.mem_flatMap.mp hg
    done book (h p mem) g key

#print axioms Checked.complete
end Packet
end Thomson18.Deletion.Images
