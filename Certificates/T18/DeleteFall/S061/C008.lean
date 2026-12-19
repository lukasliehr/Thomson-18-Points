import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 125564 through 125565 of forest segment 61 (2 roots,
walk cost 323). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S061.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "8b3204008ca9629af83a2708c8229e064380f4c54d5b0c8c5369dc10a020140500800e00f15412a81b4002b880000000000000000000000000000000000000000000000023fe69dc10a020140500800e00f15412a81b4000b881c931e117b14d2a0232080b6357142809819cf38c82287d4cc729dc10a020140500800e00f55452a01b4000b880274ac6011105719ec6c22a088a7191c07a606429ab8b33944829dc10a020140500800e00f45452a81b4002b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869dc10a020140500800e00f55452a81b5002b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669dc10a020140500800e00f55452a81b4002f88"⟩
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
end Thomson18.Deletion.Images.Fall.S061.C008
