import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 128214 through 128222 of forest segment 62 (4 roots,
walk cost 380). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S062.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1ee096306acea411201984c6b2305814829d2271861793e5cdb49d430a122140540000e00f55426a0007801c081a758c26289888a60a711e0394238a5e43220c589ca683e8cdb49d430a122140500800e00f5543680007801c080000000000000000000000000000000000000000000000023fe49d430a122140140000e00f15436a000f801c080000000000000000000000000000000000000000000000023fe49d430a122140100800e00f554368000f801c08000000000000000000000000000000000000000000000001ffe495430a122140540800e00f55436a0007801c08191021f05396d19c81308a9831aa4452b038c3094e223fda122495430a122140540800e00f5543680007801c080000000000000000000000000000000000000000000000023fe495430a122140540000e00f55436a0007801c080000000000000000000000000000000000000000000000023fe495430a122140140800e00f55436a000b801c080000000000000000000000000000000000000000000000023fe495430a122140140800e00f554368000f801c080000000000000000000000000000000000000000000000023fe495430a122140140000e00f55436a000f801c08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "749d4302122140540800e00f55436a010b815508849d4302122140540800e00f55436a000b815d08849d430a122140540800e00f55436a000b811d08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d430a122140540800e00f55436a000f811c08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S062.C042
