import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215433 through 215435 of forest segment 105 (3 roots,
walk cost 757). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C048
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe49d4702020140540a00e8a89aa01c01501017901873400b51225685c9409e34b8253c58b20e0f42802334a846249d4602020140540a00e8a89aa01c017010179013181ca31110a7adc6605a083ce508cc88a5c46a98b1033d84249d4302020140540a00e8a89aa01c0170101f800905190008ca95bd8e89da21c0c4094ef4344e4c5405b26387a49d4302020140540a00e8a89aa01c0170101790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4702020140540a00e8a8daa01c0170101f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4702020140540a00e8a8daa01f0170100790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d4702020140540a00e8a8daa01d0170101790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S105.C048
