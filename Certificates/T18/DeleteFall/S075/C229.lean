import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 155633 through 155642 of forest segment 75 (4 roots,
walk cost 436). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C229
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1bfe4150712122148540a00d7014542780017815048000000000000000000000000000000000000000000000001bfe4150312122148540a00d701454378001781504810262dc008cca3c1af496240988d2bdc81c4e9101505b2b682f4150312122148540a00d70145437000178150481218914638103731eb13605784a71188d8a56c0390382b5b4b94150312122148540a00d70145437000078150480000000000000000000000000000000000000000000000023fe4150312122148540a00d30145437000178150480000000000000000000000000000000000000000000000023fe4110312122148540a00d70145437000178150480ed228517b1cb4146132410601698290e11e2333cad204388b30150312122148540a00d7014543700017815048"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74150712122148540a00d7014543780017815248"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "84154712122148540a00d701454378014280558884154712122148540a00d701454378014380550884150712122148540a00d7014543780057814248"⟩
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
end Thomson18.Deletion.Images.Fall.S075.C229
