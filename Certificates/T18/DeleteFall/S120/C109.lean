import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 246701 through 246715 of forest segment 120 (6 roots,
walk cost 725). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S120.C109
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1ffe49d430a122140540a00e2a8da000d00079014181ae6012f3c0d12a88258468429908bc666816939424139a5422495430a122140540a00eaa8da000d00079014180000000000000000000000000000000000000000000000023fe495430a122140540a00eaa8da000c00079014181ae60d517ad06394440a410601708bd4d124e8311c518794445495430a122140540a00eaa0da800d00079014180000000000000000000000000000000000000000000000023fe495430a122140140a00eaa8da000d00079014180b0520e10188b4b1ed88dc21c0a12190f3b9aa8a44062d840354954302022140540a00eaa8d8808d0150101790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4302122140540a00eaa8da808f0150100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d4302122140540a00eaa8da808d0150101790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "849d430a122140540a00ea08da808f00aa400790749d430a122140540a00ea08da808d00aa401790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "649d430a122140540a00eaa8da808d0007901418"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "749d430a122140540a00eaa8da808d0016100788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S120.C109
