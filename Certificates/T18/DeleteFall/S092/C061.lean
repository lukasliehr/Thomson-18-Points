import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 188786 through 188786 of forest segment 92 (1 roots,
walk cost 22). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S092.C061
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "650b2064a051711ab53c07434472b8835a80c81a29785a648a495450a221140540200e8289a8093c22500a42818d0ade64a0b08906a138073a1a2845c45a80c498a3784cc88b495450a221140540200e8289a8053c22500a4280ab208d181d497b1c36840862ce519a094014d8bc8e105a51a1495440a221140540200e8289a8053c22500a428"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8495450a221140540a00e8289a80d7c22500a428"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S092.C061
