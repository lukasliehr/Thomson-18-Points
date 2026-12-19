import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238417 through 238442 of forest segment 116 (12 roots,
walk cost 468). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C066
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "704b406395848a9e25a1c13c0a1724667896c5222403696d6b6894102020148560a40e228caa255015400a840"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "86994102020140560a40eaa8caa2d5015501029076994102020148540a00eaa8caa2d5005501438876994102021148560a40ea28caa2d5015400a840"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "7699410a020148540a00eaa8ca82d5011782052086994102020148560a40ea08caa2d5015500aa4086994102020148560a40ea88caa2d50155002a4076994102020148560a40ea28caa2d5015500a840"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7699410a020148540a00eaa88a82d50117860520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "7699410a021140540a00eaa8caa2d500078106187699410a020140540a00eaa8caa2c1011790aa108699410a020140540a00ea08caa2d5011790aa407699410a020140540a00ea28caa2d5011790a840"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C066
