import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 366928 through 366962 of forest segment 179 (9 roots,
walk cost 199). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S179.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "8490411a229150420e01e85055016815ab05c0108491411a228150400e01e85055036815a8011f087491411a328150400e01e85055036815a8011f008491411a328158400e01e85055036815a80117008481411a329158420e01e85055016815a804c01884954312328150400e01e8505502681210315f0074954302328150400e01e850150268015f029870"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "64910112228150420e01e85055036815ab05550084910112229150420e01e85055036815ab055400"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S179.C004
