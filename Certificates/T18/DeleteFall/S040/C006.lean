import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 82489 through 82507 of forest segment 40 (9 roots,
walk cost 169). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S040.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨8,hex% "75110512221108520a40a85541537804e0017e0875110512221108520a40a85541537804f0013e0875110512321108520a40a85541537804e8015c0865110512321108520a40a85541537804e0017c0885110512321108520a40a85541537804f0013c0885110712321108520a40a85541537804e001740885110712221100520a40a85541537805f4012a8085150712221100520a40a85541537805d4012a80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "65110512221108520a40a85541537804f8011e08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S040.C006
