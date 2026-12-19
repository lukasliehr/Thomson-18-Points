import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 81695 through 81709 of forest segment 39 (4 roots,
walk cost 471). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S039.C026
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "17fe5110502320108520a40a855415378045405a4080000000000000000000000000000000000000000000000013fe5110502320108520a40a855415278245405a408000000000000000000000000000000000000000000000001bfe5110502320108520a40a855415278245405a1080d070d20289477b62c0a1642c0ef3102968911581ca1b0629695110502320108520a408855415278245405a5000cd40d2b61220805e7289ca49ca182d806bc911a9c2322618c15110502320108520a408855415278245405a1080000000000000000000000000000000000000000000000023fe5110502320108520a408855415270245405a1080000000000000000000000000000000000000000000000023fe5110102320108520a40a855415378045405a408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "75150702220100520a40a85541537825d5012a80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "75150702320108520a40a85541537824d401850875150702320108520a40a8554153782454058508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "75110702320108520a40a855415378245405a508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S039.C026
