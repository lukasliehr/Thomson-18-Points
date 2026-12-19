import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 372442 through 372727 of forest segment 181 (10 roots,
walk cost 391). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S181.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "1ffe295c302128150400e01e850550340114b005508000000000000000000000000000000000000000000000001bfe2958302128150400e01e950550340114b005508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699c50a029150420e01e9504542c080a8008b18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7691c102128158420e01e95015434115a8015500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "8695c102128150400e01e95055434011a8015f007691c10a029150420e01e95051434015ab00a8207691c102128158420e01e95055434015a80155007491c10a029150420e01e950154361158100ab08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "86998102028150420e01e9505542540555050b10869d410a028150400e01e95055432020ab0195088699410a029150420e01e950554320258100ab088695c302128150400e01e950554340114b005508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S181.C024
