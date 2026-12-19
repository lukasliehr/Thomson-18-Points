import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 165785 through 165788 of forest segment 80 (4 roots,
walk cost 339). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S080.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "6f51ca0111096c1917196121a033942f425c26aa2b032c9c2d691c11a121140500a00e80942a25425a8000f801001a630390cb0b1cd5144f6b0052190374569129e13c3ad5ab691c11a120148100a00c82942a25425a80017801005322f725a238cc40acb06818b4b84f544e5090c81c1b2d9b691c11a120140500a00e80942a25425a80107801c05312f8a1a238cc40acb0581914b84f6a8e5090c81c3d7146691c11a020148500a00e82142a25425a80017800000000000000000000000000000000000000000000000023fe291c11a121140500a00e82942a25424a80107800000000000000000000000000000000000000000000000013fe291c11a121140100a00e82942a25425a8000f801c4130cf82a256850049c6b4ad913b80a1944d4402f31186cd2291c11a120140500a00e82942a25425a80107800000000000000000000000000000000000000000000000023fe291c11a120140500a00e82942a25425a00107800000000000000000000000000000000000000000000000023fe291c11a120140500a00e82942a25424a80107800c053e0c6adc5391030a451035c95b14f114f1418811c01d998291c11a120140500a00e80942a25425a8011780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8691c11a120148500a40e82942a35425a8011580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8691c11a120140500a00e82942a35425a8011f806691c11a120148500a00e82942a35425a8011780"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7691c11a121140500a00e82942a35425a8010f80"⟩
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
end Thomson18.Deletion.Images.Fall.S080.C012
