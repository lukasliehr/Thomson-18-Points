import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 207224 through 207229 of forest segment 101 (6 roots,
walk cost 647). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C084
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "13fe69d450a020140500a00e8a98aa09c0007900a180000000000000000000000000000000000000000000000017fe69d450a020140500a00e8a98aa05c0007900a180000000000000000000000000000000000000000000000017fe69d450a020140500a00e8a8caa0d0003810178812811a0e6bcea0aca3030910354c588c88c12e2848f38c5784e69d450a020140500a00e8a8caa09c0007900a180000000000000000000000000000000000000000000000023fe69d450a020140500a00e0a8caa09c0007900a180000000000000000000000000000000000000000000000023fe69d450a020140500a00e0a8caa05c0007900a180000000000000000000000000000000000000000000000023fe69d450a020140500a00c8a98aa09c0007900a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d450a020140500a00e8a9caa0d80038101f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d450a020140500a00e8a9caa0d8003e100788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "769d450a020140500a00e8a9caa0d8003a901588769d450a020140500a00e8a9caa0d8003a101788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d450a020140500a00e8a9caa0de0007900a18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869d450a020140500200e8a9ca20de000f901528"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C084
