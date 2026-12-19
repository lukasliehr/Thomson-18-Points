import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 119669 through 119673 of forest segment 58 (3 roots,
walk cost 476). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S058.C003
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "23fe699c50a120148100800e00e45442a85a80017800000000000000000000000000000000000000000000000023fe699850a120148500800e00f45042a85a80017800000000000000000000000000000000000000000000000023fe699450a120148500800e00f45012a85a80017800000000000000000000000000000000000000000000000013fe299c50a120148500800e00f45052a85a80017800000000000000000000000000000000000000000000000023fe299c50a120148100800e00f45450a85a8001780222495f072da6605003906a8b1ab49d4079468708303103513a299c50a020148500800e00f45052a85a80017801843a21172daa324232880f6340b4c548339e71c0822876b973299850a120148500800e00f45052a85a8001780184405cd79a0588123589473a56d644612bc0a44082718c4d2a299850a120148100800e00f45452a85a80017800000000000000000000000000000000000000000000000023fe299450a120148500800e00f45052a85a80017800000000000000000000000000000000000000000000000023fe219c50a120148500800e00f45052a85a8001780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699c502120148500800e00f45452a85a8015780"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699c50a120148500840e00f45452a85a8011580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "5699c50a120148500800e00f45452a85a8011780"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S058.C003
