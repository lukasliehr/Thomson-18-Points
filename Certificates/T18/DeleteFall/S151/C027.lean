import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 309576 through 309577 of forest segment 151 (2 roots,
walk cost 698). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S151.C027
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "18e514e2321a988e0478161394704c42f429ab710cc00944010499450a120100500a8aa00f5022d4001f44d5001891b4e1721e2802245156629d2b74423829a0111e861a6fc14499450a120100500a8aa00e52a2d4001f44d02004929dd06bd0a1ac06230310314d588c8825c478cf10976d838499450a120100500a8aa00e52a2d0001f44d0201427102601c684b60b7b2250946f308913a14c039306ae6342a499440a120100500a8aa00e52a2d4001f44d020"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7499450a120100500a8aa00f52a2d4011f44d020"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7499450a120100500a8aa00f5022d4011f44d520"⟩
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
end Thomson18.Deletion.Images.Fall.S151.C027
