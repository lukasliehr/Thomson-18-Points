import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 282405 through 282406 of forest segment 137 (2 roots,
walk cost 469). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S137.C030
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "18d28911740cb0a80921c6f6280b845062344978c2e397dd82c4954312022150140a00d2a8ca08ae000f800c180c53a5e40282b441b1609c3219a128d0a71df1830024ae02d064954302022150540a00d288ca08ae000f800c180000000000000000000000000000000000000000000000023fe4954302022150140a00d2a8ca08ae000f800c18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "84954312022150540a00d2a8ca48be000b900518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64954312022150540a00d2a8ca48be000f800c18"⟩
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
end Thomson18.Deletion.Images.Fall.S137.C030
