import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 310054 through 310055 of forest segment 151 (2 roots,
walk cost 188). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S151.C090
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe49d470a020100500a8aa00f50209d04d5001750000000000000000000000000000000000000000000000001bfe49d460a020100500a8aa00f50209d04d500175022a38d855b606705e2401248a4a75357008de8601c43087fc1949d460a020100500a8aa00f50209d04d50017400d1140a45056060daf3a1c98388129d2b008716b0cf5214a04a49d460a020100500a8aa00f50209504d5001750000000000000000000000000000000000000000000000001bfe49d460a020100500a8aa00d50209d04d50017500d10c0e3789c06918a2a5688396939424101b11998a7a345110495450a020100500a8aa00f50209504d5001750"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d470a020100500a8aa00f50209d04d5201750"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "849d470a020100500a8aa00f50209d24d5201550"⟩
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
end Thomson18.Deletion.Images.Fall.S151.C090
