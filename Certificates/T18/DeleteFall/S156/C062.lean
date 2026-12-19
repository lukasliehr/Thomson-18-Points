import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 320817 through 320832 of forest segment 156 (8 roots,
walk cost 876). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S156.C062
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "17fe49d4702022100540288200e9a80be000ac00f400000000000000000000000000000000000000000000000023fe4954702022100540a82a00eda00b500560007481663922e8314d2a0231240f6ac0c42a29119f03b883286d8a3c4954702022100540a82a00eda00950054100748"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "849d470a022100540a8aa00eda809d0017401218749d470a022100540a8aa00eda809d0015500258"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d470a022100540a8aa00eda809d0012501548"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "849d4702022100540a8aa00eda80b50017505018849d4702022100540a8aa00eda80b50055500258749d4702022100540a88200eda80be002ac00f50"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "549d4702022100540a8aa00eda80b50056100748"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "749d4702022100540a8aa00eda80b40058101f48"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S156.C062
