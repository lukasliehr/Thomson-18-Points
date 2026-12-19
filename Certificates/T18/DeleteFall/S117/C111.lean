import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 240300 through 240303 of forest segment 117 (2 roots,
walk cost 424). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S117.C111
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1ea0b87182564601a229cc862e2e29d30500411a1a479a98834499410a021140540a00eaa8ca82d4010b8205201eb09c7182984681c22a0c962e253a60a009c11a1a479a98c34499410a021140540a00eaa89a82d4010b82052014638e0c5b4ae23c080a451034c853171111f049dc11940e849499410a021140540a00e2a8ca82d4010b9205200000000000000000000000000000000000000000000000013fe491410a121140540200eaa89a82d4000f8285200000000000000000000000000000000000000000000000023fe491410a121140140200eaa89a82d4000f8285200ea5b40940dc4896067858239469705f062e24321401361d033491410a021140540a00eaa89a82d4010b8285200ea5b40940dc4896067858239469705f062e24321401350ecd7491410a021140540a00eaa89a82d4010b8284200000000000000000000000000000000000000000000000017fe489410a121140540200eaa89a82d4000f8285201466b861289677a20961220094ee78d3121910589aa602b8861489410a021140540a00eaa89a82d4010b8285200000000000000000000000000000000000000000000000023fe099410a021140540a00eaa8ca82d4010b820520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7499410a121140540a00eaa89a82d4010f828520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6499410a021140540a00eaa8da82d4010f920520"⟩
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
end Thomson18.Deletion.Images.Fall.S117.C111
