import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229100 through 229102 of forest segment 111 (2 roots,
walk cost 135). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C086
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "16e0a86f81e2868980310a94ad903962e02143089a67933fc0a699410a020140500a00eaa9c020d5011784552002381dc91280f244ac5b4c833d0d1106a601c129e0b8a794483699410a020140500a00eaa94020d501178455200a24ada73202e03c901c54c110c8681c17a98b8947049d5f43c699410a020140500a00eaa8c020d501178455201cb13c8a81621601a3320e94add129e0c008235348f41b8a869699410a020140500a00caa9c020d501178455200000000000000000000000000000000000000000000000023fe699410a020140500a00caa9c020d501178455000000000000000000000000000000000000000000000000023fe699410a020140500a00caa9c000d501178455200000000000000000000000000000000000000000000000023fe699410a020140500a00caa94020d501178455200000000000000000000000000000000000000000000000017fe68d410a020140500a00caa9c020d50117845520061625c71180d245702bd483104d43ca17018a19e2b8260bcd2499410a020140500a00caa9c020d50117845520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "669d410a020140500a00eaa9c020d50117945520769d410a020140500a00eaa9ca20d50117901520"⟩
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
end Thomson18.Deletion.Images.Fall.S111.C086
