import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 366611 through 366781 of forest segment 179 (10 roots,
walk cost 494). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S179.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "8253e263a12c2b86d58410681c62206f4a96c3c4b0105bac8e4954312328150000e01e8501502441650105f00000000000000000000000000000000000000000000000001ffe495430a208150000e01e8501502441458503f000000000000000000000000000000000000000000000000023fe495430a208050000e01e8501502441658403f00000000000000000000000000000000000000000000000001bfe491410a229150020e01e850150244165814ab00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8495431a228150400e01e8501502441658113f008605c31a228150400e01e85015034415c0113f0074954312128150400e01e8509c00af825a20282884954312128150400e01e8504b40af84a824402884954312128150400e01e850cb40ad801514a8208495411a029150400e01e8509e00558185123a20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491410a229150420e01e850150244165855ab00"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "5495430a228150400e01e8501502441658513f00"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "84954312328150400e01e8501503441650115f008495431a228150400e01e8501503441650113f00"⟩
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
end Thomson18.Deletion.Images.Fall.S179.C000
