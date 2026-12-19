import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 63490 through 63697 of forest segment 31 (11 roots,
walk cost 297). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S031.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "ab608c84c42470de0541a7508a70be035b00d8a0ce491d6493491410a301110540a80a0069e02d4000fc03d20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "5491410a320118540a80a0069a82d40117c2ad2084914102320118540a80a0069e02d40157c23d2084914102320118540a80a0069a82d40157c2ad20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨7,hex% "84914102220118540a80a0069a82d50157c2ad2084910102221118560ac0a4069e02d50554023d207491410a221110540a80a0069e02d4010fd23d208491410a221110540a80a0069e82d4010fd22d208491410a221110540a80a0069a82d4010fd2ad206491410a321110540a80a0069e02d4010fc23d208491410a321118540a80a0069e02d40107c23d20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "84914102220118540a80a0069e02d50157c23d20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S031.C000
