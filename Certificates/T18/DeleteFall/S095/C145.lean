import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 195896 through 195943 of forest segment 95 (10 roots,
walk cost 598). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C145
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1ffe495410a223140540a00e8289c00d4c07c0060280000000000000000000000000000000000000000000000017fe495410a223140540a00e8289c00c5c07c006028000000000000000000000000000000000000000000000001ffe495410a223140540a00e8289c0095c07c006028000000000000000000000000000000000000000000000001ffe495410a223140540a00e8289c0093c234205028"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "5495410a223140560a00e8289c00d5c25c0068288495410a223140560a00e8289c00d5c27c0060286495410a223140560a00e8289e00d5c21c003828"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495410a223140560a00e8289c00d5c21c007828"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "8495410a223140540a00e8289c00d7c25c0068286495410a223140540a00e8289c00d7c23c0070288495410a223140540a00e8289c00d7c23c2050288495410a222140540a00e8289d0057c194125c208495410a222140540a00e828cb8057c19414a820"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8495410a223140540a00e8289c00d7c21c007828"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S095.C145
