import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 309555 through 309566 of forest segment 151 (7 roots,
walk cost 435). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S151.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "145141a7899815a08903c6e5b8406a4f12198a8142f40dc64654994502120100500a8aa00f50a2d4005e44d4000eb03a098a9a5610c30a04f5b40e49e0a60a25418811bd6a8354994502120100500a8aa00f40a2d4005e44d4202026a80518526430f172de4244237984e49ca860170536f48df4994402120100500a8aa00f50a2d4005e44d400169031c78a1e2805451988d59d2d03a25829822046833fee5444914502120100500a8aa00f50a2d4005e44d400"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74994502120100500a8aa00f50a2d4015f44d420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "8499450a120108500a8aa40f52a2d4011544d02084994502120100500a8aa00fd822d4015f40552074994502120100500a8aa00fd022d4015f44552084994502120100500a8aa00f5022d4015f44d520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7499450a120108500a8aa40fd0a2d40115445420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7499450a120108500a8aa40fd022d40115445520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S151.C022
