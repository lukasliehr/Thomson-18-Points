import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 128013 through 128015 of forest segment 62 (3 roots,
walk cost 479). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S062.C029
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "ad89c041852e53d7032182790c8804a7489c38b160536e5d94499410a122148140800e00f15432a05a80017800000000000000000000000000000000000000000000000023fe499410a122148100800e00f15432a05a800178008d898401852e53d702a187790c8804a74880e1c56d530a45864994102122148140800e00f15432a05a80057800000000000000000000000000000000000000000000000023fe4994102122148100800e00f55432a05a8005780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74994102122148540800e00f55436a05a8015780"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "84994102122140540800e00f55436a05a8015f80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "1499410a122148540800e00f55436a05a8011780"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S062.C029
