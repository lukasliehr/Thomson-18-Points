import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 364779 through 365080 of forest segment 178 (13 roots,
walk cost 451). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S178.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1ffe4954112128140400e01e85055436811a8015700000000000000000000000000000000000000000000000001bfe491411a128150000e01e85055436815a8010f00000000000000000000000000000000000000000000000001bfe491411a128150000e01e85055436805a8010f000cd4c0442ac0c0c50f3a9c33388182142794715b00d3a72b4e8491411a028150400e01e85055026815a8010f00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7695c312028150400e01e8505543401178001f088495c312128150400e01e850154361114b0055088491c112128158420e01e85015436115a8015500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491411a128150400e01e85055436815a8011f00"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8495411a028150400e01e85055436811a8011f087491411a029150400e01e850554368158500ab087491411a029150420e01e850554368158100ab08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨6,hex% "849d4312128150400e01e850554368001f0158088499411a128150400e01e85055436805a8011f0084954312128150400e01e850554368115b00150874954312128150400e01e850554368105f0148088495411a028150420601e85055436811ab01158084954112128150400e01e85055436811a8015f00"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S178.C000
