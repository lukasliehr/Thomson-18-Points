import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 204016 through 204082 of forest segment 99 (10 roots,
walk cost 1106). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C105
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe6990512020148500a40e8a902a2d505408055080000000000000000000000000000000000000000000000017fe6990512020108500a40e8a902a2d505418055081ea04509712036096129ccd7262b01cb0634411a90623c85d1d6990512020108500a40e8a902a2d505408055080000000000000000000000000000000000000000000000023fe6990512020108500a40e8a902a2d5044180550822c13c855860070da8324ea8a5c72c16011023634cf520f9d606990512020108500a40e0a902a2d5054180550820b0b86a79220689872a0c94c56e3960c008811a9a67a2dd1856990512020108500a00e8a902a2d50540805588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "76998512020148500a40e8a942a2d505508015888699c512020148500a40e8a942a0d505801155808699c51a120140500a00e8a942a2d40015811a88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76998512020148500a40e8a942a2d50540805588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "66998512020148500a40e8a942a2d50541805508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6699c512020148500a40e8a942a2d50055014188"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "7699c512020148500a40e8a942a2d500558140888699c512020148500a40e8a942a2d50155010188"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "7699c512020140500a40e8a942a2d541550101888699c512020148500a00e8a942a2d50055814288"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S099.C105
