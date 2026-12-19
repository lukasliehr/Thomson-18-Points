import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 195684 through 195689 of forest segment 95 (2 roots,
walk cost 595). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C107
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "205411af3c42c02c6a1192e545806a0c40bd62838a349c6f084491410a223140560a00e8289e02c00234208b90000000000000000000000000000000000000000000000001bfe491410a223140560a00e8289a00c5c22c00b028000000000000000000000000000000000000000000000001bfe491410a223140560200e8289e02c0823c20ab80000000000000000000000000000000000000000000000001bfe491410a223140560200e8289e02c0823c202b90106481af83967284825307102d8a689237c5103942433a20462491410a223140560200e8289e02c0823c00ab800d00922d3b10b4a86513c0e6c040629063a571238a37845681a491410a223140560200e8289e02c0823c002b901675342419506731f148a00204a771a2f1a60853162681ac46c491410a223140560200e8289e02c08234202b90000000000000000000000000000000000000000000000001bfe491410a223140560200e8289e02c0023c202b90000000000000000000000000000000000000000000000001bfe491410a223140540a00e8289a00c5c23c00b0280000000000000000000000000000000000000000000000023fe491410a223140540a00e8289a00c5c03c00b028"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7491410a223140560a00e8289a02d5c23c00b028"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491410a223140560a00e8289e02c0823c20ab90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S095.C107
