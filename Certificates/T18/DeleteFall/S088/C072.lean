import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 182124 through 182124 of forest segment 88 (1 roots,
walk cost 493). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S088.C072
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "209309af4446c02c2a21cae545806a0c482c4f08d2e29d57595495410a021140540a00e8284a837401a5002b800000000000000000000000000000000000000000000000023fe495410a021140540a00e8284a837400a5002b800000000000000000000000000000000000000000000000023fe495410a021140540a00e8284a837021a5002b800000000000000000000000000000000000000000000000023fe495410a021140540a00e8284a837020a5002b800000000000000000000000000000000000000000000000023fe495410a021140540a00e8284a836421a5002b8008b1382d6162078d0a81d2648cee62e0409440544cf6a17a4d3495410a021140540200e8284aa37401a5002b800000000000000000000000000000000000000000000000023fe495410a021140540200e8284aa37400a5002b801e54118e5443002c66124ed5222c034cb13c24838a349e1c8d2495410a021140540200e8284aa37021a5002b800000000000000000000000000000000000000000000000023fe495410a021140540200e8284aa37020a5002b80209309af4446c02c2a21cae545806a0c482c4f08d2e29cc9e6a495410a021140500200e8284aa37401a5002b800000000000000000000000000000000000000000000000023fe495410a021140440a00e8284a837021a5002b800000000000000000000000000000000000000000000000023fe495410a021140440200e8284aa37021a5002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495c10a021140540a00e8284aa37421a5002b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S088.C072
