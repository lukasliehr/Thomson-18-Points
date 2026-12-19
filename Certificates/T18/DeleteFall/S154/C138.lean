import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 317371 through 317397 of forest segment 154 (8 roots,
walk cost 976). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C138
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1ffe49d4602120100540a8aa00e9a000fa1580095200c7489d06bd0a1ac05230310314d588c87a61120cee09473c8349d450a120100540a8aa00e8a808da28424802812768e2b7b1c6414440a810681697a98289e08311c51872107b49d4302120100540a8aa00e9a000fa15802152022c2402228163521ed49dc68b8a124127198405bd0c6a873c83495450a120100540a8aa00e8a808da285248028"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d4702120100540a8aa00e9a000fa158129520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "849d470a120100540a8aa00e9a008fa205029428849d470a100100540a88a00e8a808fa12a868520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d470a120100540a88200e8a808fa02ac68520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "649d470a120100540a88200e9a808fa02ac28520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "849d470a120100540a88200edaa08d202ac01550749d470a120100540a88200e9a008fa02ac29520"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "649d470a120100540a8aa00e8a808fa285248028"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C138
