import T18.PriceWires
import T18.QueueCount

/-! Reverse the 156 source bits, assemble the triangular rows, and
reflect across the diagonal using 17 shifts. No adjacency witness. -/
noncomputable section
namespace Thomson18.Wires
open Queue

def code : Code := [
  [⟨1, 0, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩,
   ⟨0, 1, 0x5555555555555555555555555555555555555555555555555555555555555555⟩],
  [⟨2, 0, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc⟩,
   ⟨0, 2, 0x3333333333333333333333333333333333333333333333333333333333333333⟩],
  [⟨4, 0, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0⟩,
   ⟨0, 4, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f⟩],
  [⟨8, 0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00⟩,
   ⟨0, 8, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff⟩],
  [⟨16, 0, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000⟩,
   ⟨0, 16, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff⟩],
  [⟨32, 0, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000⟩,
   ⟨0, 32, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff⟩],
  [⟨64, 0, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000⟩,
   ⟨0, 64, 0xffffffffffffffff0000000000000000ffffffffffffffff⟩],
  [⟨128, 0, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000⟩,
   ⟨0, 128, 0xffffffffffffffffffffffffffffffff⟩],
  [⟨0, 82, 0x40000⟩,
   ⟨0, 65, 0x3000000000⟩,
   ⟨0, 49, 0x1c0000000000000⟩,
   ⟨0, 34, 0xf000000000000000000⟩,
   ⟨0, 20, 0x7c0000000000000000000000⟩,
   ⟨0, 7, 0x3f000000000000000000000000000⟩,
   ⟨5, 0, 0x1fc0000000000000000000000000000000⟩,
   ⟨16, 0, 0xff000000000000000000000000000000000000⟩,
   ⟨26, 0, 0x7fc0000000000000000000000000000000000000000⟩,
   ⟨35, 0, 0x3ff000000000000000000000000000000000000000000000⟩,
   ⟨43, 0, 0x1ffc0000000000000000000000000000000000000000000000000⟩,
   ⟨50, 0, 0xfff000000000000000000000000000000000000000000000000000000⟩,
   ⟨56, 0, 0x7ffc0000000000000000000000000000000000000000000000000000000000⟩,
   ⟨61, 0, 0x3fff000000000000000000000000000000000000000000000000000000000000000⟩,
   ⟨65, 0, 0x1fffc0000000000000000000000000000000000000000000000000000000000000000000⟩,
   ⟨68, 0, 0xffff000000000000000000000000000000000000000000000000000000000000000000000000⟩,
   ⟨70, 0, 0x7fffc0000000000000000000000000000000000000000000000000000000000000000000000000000⟩],
  [⟨0, 0, 0x7fffcffff1fffc3fff07ffc0fff01ffc03ff007fc00ff001fc003f0007c000f0001c0003000040000⟩,
   ⟨0, 17, 0x20000400008000100002000040000800010000200004000080001000020000400008000100002⟩,
   ⟨0, 34, 0x800010000200004000080001000020000400008000100002000040000800010000200004⟩,
   ⟨0, 51, 0x20000400008000100002000040000800010000200004000080001000020000400008⟩,
   ⟨0, 68, 0x800010000200004000080001000020000400008000100002000040000800010⟩,
   ⟨0, 85, 0x20000400008000100002000040000800010000200004000080001000020⟩,
   ⟨0, 102, 0x800010000200004000080001000020000400008000100002000040⟩,
   ⟨0, 119, 0x20000400008000100002000040000800010000200004000080⟩,
   ⟨0, 136, 0x800010000200004000080001000020000400008000100⟩,
   ⟨0, 153, 0x20000400008000100002000040000800010000200⟩,
   ⟨0, 170, 0x800010000200004000080001000020000400⟩,
   ⟨0, 187, 0x20000400008000100002000040000800⟩,
   ⟨0, 204, 0x800010000200004000080001000⟩,
   ⟨0, 221, 0x20000400008000100002000⟩,
   ⟨0, 238, 0x800010000200004000⟩,
   ⟨0, 255, 0x20000400008000⟩,
   ⟨0, 272, 0x800010000⟩,
   ⟨0, 289, 0x20000⟩]]

def source (i j : Vertex) : List Nat :=
  if i < j then [155-(i.val + j.val * (j.val-1) / 2)]
  else if j < i then [155-(j.val + i.val * (i.val-1) / 2)] else []

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem program_ok : ∀ i j : Vertex, trace code (18*i.val+j.val) = source i j :=
  by decide +kernel

theorem upper_eq (g i j : Nat) :
    upper g i j = g.testBit (155-(i+j*(j-1)/2)) :=
  Bool.eq_iff_iff.mpr (by rw [upper, Nat.beq_eq]; exact bits_one_iff _ _)

theorem neighbor_bit (g : Nat) (i j : Vertex) :
    adjacent g i j = g.testBit (18*i.val+j.val) :=
  have hj := j.isLt
  have h : neighbors g i = (g >>> (18*i.val)) % 2^18 :=
    (Nat.and_comm (2^18-1) _).trans (Nat.and_two_pow_sub_one_eq_mod _ 18)
  Bool.eq_iff_iff.mpr (by simp only [adjacent_iff, h, Nat.testBit_mod_two_pow,
    decide_eq_true hj, Bool.true_and,Nat.testBit_shiftRight])

theorem unpacked (g : Nat) (i j : Vertex) :
    adjacent (run code g) i j = edge g i j := by
  rw [neighbor_bit, semantics, program_ok]
  by_cases h : i < j
  · simp [source, edge, h, Nat.blt_eq, ← Fin.lt_def, upper_eq]
  · by_cases h' : j < i <;> simp [source, edge, h, h', Nat.blt_eq, ← Fin.lt_def, upper_eq]

#print axioms unpacked
end Thomson18.Wires
