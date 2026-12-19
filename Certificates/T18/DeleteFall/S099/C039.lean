import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 203768 through 203778 of forest segment 99 (5 roots,
walk cost 975). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C039
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "17fe4918512020140520a40e8a902a37005aa01550020b49c06695c478d0a60a210c4e958e04795cc520c2037f58704918502020140420a40e8a942a37004aa8555000000000000000000000000000000000000000000000000013fe4910512020140520a40e8a942a37004aa8555000707058a02c513b50f219254408f3354c094e200e2972dc70554910512020140520a40a8a942a37004aa8555002032b4297222260164799474c46b71ca1628027920869b9407a4910512020140520840e8a942a37004aa8555002043344970e206056579d484c46b71ca16004f2414d3212dc4b4910512020140420a40e8a942a37004aa8555000000000000000000000000000000000000000000000000023fe4910512020140420a40e8a942a36004aa8555000000000000000000000000000000000000000000000000023fe4910512020140420a40e0a942a37004aa855500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64918512020140520a40e8a942a37005aa855500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491c512020140520a40e8a942a37005aa815500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8491c51a021140520a00e8a942a370058100ab888491c51a021140520a00e8a942a37005a1002b88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7491c51a021140520a00e8a942a37005a1802a88"⟩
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
end Thomson18.Deletion.Images.Fall.S099.C039
