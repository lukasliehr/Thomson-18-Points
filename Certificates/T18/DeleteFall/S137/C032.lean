import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 282414 through 282428 of forest segment 137 (6 roots,
walk cost 434). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S137.C032
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "23fe495431a122150540a00d2a08a4801c01c100518123515af4184e0409158587219886846f8ac0a7160911d5341a4954312122150540a00d2a08a4805c1541005180000000000000000000000000000000000000000000000023fe4954312122150540a00d2a08a4805c1441005180000000000000000000000000000000000000000000000023fe4954312122150540a00d2a08a4805c1141005180000000000000000000000000000000000000000000000017fe4954312122150540a00d2a08a4805c05c10051816c6946e3a5040c5408184f30c0c7c22552562721a13937b9a04954312122150540a00d2a08a4805c005105c080000000000000000000000000000000000000000000000023fe4954312122150540a00d2a08a4804c005105c080000000000000000000000000000000000000000000000023fe4954312122150540a00d2a08a4801c11c1005180000000000000000000000000000000000000000000000023fe4954312122150540a00d2a08a4801c00d115c000000000000000000000000000000000000000000000000023fe4954312122150540a00d2a08a4801c00d1158080000000000000000000000000000000000000000000000023fe4954312122150540a00d2a08a4801c00d114c080000000000000000000000000000000000000000000000013fe4954312122150540a00d2a08a4801c00d105c080000000000000000000000000000000000000000000000023fe495430a122150540a00d2a0ca4801c01c1005180000000000000000000000000000000000000000000000023fe4950312122150540a00d2a08a4805c154100518"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8495431a122150540a00d2a8ca4805c00d111c08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "54954312122150540a00d2a8ca4805c00d115c08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "6495431a122150540a00d2a8ca4805c11c10051874954312122150540a00d2a8ca4805c01d115808"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "64954312122150540a00d2a8ca4805c15c100518"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "84954312122150540a00d2a8ca4807c00c115c08"⟩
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
end Thomson18.Deletion.Images.Fall.S137.C032
