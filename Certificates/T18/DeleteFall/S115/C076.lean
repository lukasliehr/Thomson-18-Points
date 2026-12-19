import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 236708 through 236726 of forest segment 115 (9 roots,
walk cost 822). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S115.C076
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "23fe69dc30a021140540a00eaa00aa0160003900a181ec711704c50d19c061142a5322f441a05a4c4138e30952887369dc30a021140540a00e2084aa01600aa400b90000000000000000000000000000000000000000000000001bfe69dc10a021140540a00e2084aa09600aa400f90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "869dc30a021140540a00ea084aa09680aa400b90869dc302021140540a00eaa84aa0960154000f90769dc302020140540a00eaa84aa0970154100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769dc30a021140540a00ea084aa09600aa400f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "869dc30a021140540a00eaa84aa096000b800d18869dc30a021140540a00ea084aa09700aa400790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769dc30a021140540a00eaa84aa0960007900a18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "869dc30a021140540a00eaa84aa096000e100788869dc30a021140540a00eaa84aa096000f800c18"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S115.C076
