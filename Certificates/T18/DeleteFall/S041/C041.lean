import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 85369 through 85371 of forest segment 41 (3 roots,
walk cost 437). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S041.C041
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "23fe51d0502021100520a40a05505536824d4012a800000000000000000000000000000000000000000000000023fe51d0502021100520a00a85545526824d4012a800000000000000000000000000000000000000000000000023fe51d0502021100520a00a85445526824d4012a800000000000000000000000000000000000000000000000023fe51d0502021100520a00a05545536824d4012a8008958a2768dc0786054194c694e9581e180d822454e323da21251d0502021100520a00a05445536824d4012a8008f68981581438222929dc629e017b569218401c50e629c299a5150502021100520a40a05545536824d4012a800000000000000000000000000000000000000000000000023fe11d0502021100520a00a85545536804d4012a800000000000000000000000000000000000000000000000023fe1150502021100520a40a85545536824d4012a80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "851d0502021108520a40a85545536825d401aa00"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "451d0502021100520a40a85545536825d401aa80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "651d0702021100520a40a85545536825d4012a80"⟩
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
end Thomson18.Deletion.Images.Fall.S041.C041
