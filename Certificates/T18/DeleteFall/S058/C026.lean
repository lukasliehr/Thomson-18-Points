import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 120484 through 120540 of forest segment 58 (10 roots,
walk cost 265). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S058.C026
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨8,hex% "749d4702120148500840e00f454542815584d410849d4702120148500840e00f45454a815584d010849d470a120148500800e00f4547428117845410849d4702120140500800e00f454740815f845510849d4702120140500800e00f454742815f845410849d4702120140500800e00f454542815f84d410849d4702120140500800e00f45454a815f84d010849d470a120140500800e00f454740811f845510"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "849d4702120148500840e00f4547428155845410"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "849d4702120148500840e00f4547408155845510"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S058.C026
