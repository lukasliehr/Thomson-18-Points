import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 294257 through 294258 of forest segment 143 (2 roots,
walk cost 176). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S143.C052
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "a64c1a41850a3adcc78a200b865690c87a4f08b162500a5c30491411a123150140a00d340b5000680ba400b90068828116bd8b1242431cae63d405a50e34043092272b7e1485491411a123050540a00d340b50007c0ba00904804f0b603024c8539713958423606704a752069101917ac79c87491411a122150140a00d340b5008680ba400b901c13c44c5a12f2c06d2280671911231624a9e038cad80488db4491410a123150540a00d340b40007c2b80090480000000000000000000000000000000000000000000000023fe491410a123150540a00d340950007c2b80090480c93adc2185056aa2f612002848d38dc6825f14096c500d699a491410a122150540a00d340b5008682b8400390"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "4491411a123150540a00d340b50087c2ba009048"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491411a123150540a00d340b5008682ba400b90"⟩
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
end Thomson18.Deletion.Images.Fall.S143.C052
