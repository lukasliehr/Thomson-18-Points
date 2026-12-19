import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 81378 through 81388 of forest segment 39 (6 roots,
walk cost 695). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S039.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "1bfe5190702220100520a40a85541526825d4012a800000000000000000000000000000000000000000000000023fe5190502320108500a40885541526824d501a900"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "759d0702220100520a40a8554153682555012a80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "851d0502220100520a40a85541536825d501aa8075190502320108520a40a85541536824d501a90885190702320108520a40a85541536824d501a108"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "851d0702320108520a40a8554153682454058508751d0702220100520a40a85541536825d5012a80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S039.C007
