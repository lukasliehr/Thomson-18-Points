import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 313791 through 313798 of forest segment 153 (5 roots,
walk cost 862). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S153.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "17fe491c10a121100540a8aa00e4aa37005a8000f400000000000000000000000000000000000000000000000017fe491c10a120100540a8aa00e4aa37005a8001f400c04c5c869d81589432c08f7080d5a4e57b15118486441d145d491c10a100100540a8aa00e4aa37005a8001f4006e61447020895357179a012047033ca7429827262d02d9cc26491810a120100540a8aa00e4aa37005a8001f40000000000000000000000000000000000000000000000001ffe491810a100100540a8aa00e4aa37005a8001f40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6491c10a120100540a8aa00e4aa37045a8011f40"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491c10a121108540a8aa00e4aa37045a8010740"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6491c10a121100540a8aa00e4aa37045a8010f40"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7491c102020108540a8aa40e4aa37045aa01554074918102020108540a8aa40e4aa37045aa055540"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S153.C016
