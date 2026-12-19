import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 394385 through 394603 of forest segment 192 (12 roots,
walk cost 278). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S192.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "861dc302128150500d7029505540078158101418761dc30a128150500d7029505540078118101418761d8302028150520d702950554095805581018886158302128158500d70295055434011438055088615c30a128150500d702950554340101f0118086615430a029150500d7029505543401640412f0084158102028150520d70295015436111ab015580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "76058102028150520c702950d5426051ab015580761d8302128150500d702950554085c055800198"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8615c10a029150500d70295095430111a8010f087605c10a029150500c702950c1426051af00a8308605c10a029150520c702950c5422051ab00a0b0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S192.C014
