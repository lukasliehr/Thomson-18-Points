import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 297785 through 297787 of forest segment 145 (2 roots,
walk cost 99). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S145.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1bfe491410a122150140a00d3a0b5008dc21e0050482240b57033d2a2b86011d888b146705a84804b3c0a379206492491410a122150140a00d3a0b50087c21e0050482240b57033d2a2b86011d888b146705a84804b3c0a3792df9c0491410a122150140a00d3a0b50087c21a0050482240b57033d2a2b86011d888b146705a84804b3c0a3792de1c0491410a122150140a00d3a0b50087c20e0050482240b57033d2a2b86011d888b146705a84804b3c0a3792df1c0491410a122150140a00d3a0b50087c01e0050482240b57033d2a2b86011d888b146705a84804b3c0a379206892491410a122150140a00d3a0b5000fc21e00504816c0b866424855440f6c0473088e1c22752c0c425a179426dc5491410a122150140a00d3a0b5000fc01e0050482240b56f3392a2c06c11c088998a711a84804b3c0a3786725a0491410a122150140a00d3a0b5000f421e0050482255212c58a01219e770da08a4a30b16f6b88681c4a400585bc491410a122150140a00d3a0b5000dc21e0050482240b57033d2a2b86011d888b146705a84804b3c0a3792dfdc0491410a122150140a00d2a0b5000fc21e005048000000000000000000000000000000000000000987e8207c3ff491410a122050140a00d3a0b5000fc21e005048"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8491410a122150540a00d3a0b5008fc21e0058488491410a122150540a00d3a0b5008fc20e005c48"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S145.C028
