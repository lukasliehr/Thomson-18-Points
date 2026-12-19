import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 309921 through 309933 of forest segment 151 (5 roots,
walk cost 304). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S151.C077
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "13fe49d440a020100500a8aa00f50a05d04d40007500000000000000000000000000000000000000000000000023fe49d440a020100500a0aa00f50a05d04d40007500000000000000000000000000000000000000000000000013fe495450a020100500a8aa00f50a05d04d4000750"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d450a020100500a8aa00f50a0dd04d4201750"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "749d450a020100500a8aa00fd020daa455202a50849d450a020100500a8aa00f5020dd04d5201750849d450a020100500a8aa00f5020dc04d5201f50849d450a020100500a8aa00f50a0dd24d4201550"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S151.C077
