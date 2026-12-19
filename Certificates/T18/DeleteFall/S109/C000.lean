import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 223361 through 223727 of forest segment 109 (13 roots,
walk cost 515). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S109.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699c10a021100540800eaa900792a85a4002f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869dc30a020100540800eaa900792a813c000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "869d4102020100540840eaa9007b2a81aa8155808699410a021100540800eaa9007b2a858580aa888699410a021100540800eaa9007b2a85a4002f888699410a021100540800eaa9007b2a85ac000f888699410a021100540800eaa9007b2a85a8010f888699410a121100540800eaa9007b2a85a8010f80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "869d4302020100540800eaa9007b2a802f817408769d410a020100540800eaa9007b2a81bc000f88169d410a021100540800eaa9007b2a81ac000f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "869d430a021100540800eaa9007b2a812e000788869d430a021100540800eaa9007b2a812c000f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S109.C000
