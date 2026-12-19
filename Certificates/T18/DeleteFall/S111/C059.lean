import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228715 through 228715 of forest segment 111 (1 roots,
walk cost 205). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C059
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "23fe691410a021140500a00eaa8c822c2805420ab800000000000000000000000000000000000000000000000023fe691410a021140500200eaa8c822c2805520ab801a3208d12bd6e61c08505306014889d23090cd5be0e116c0db1689410a021140500a00eaa8c822c2805420ab801a3208d12bd6e61c08505306014889d23090cd5be0e11449a78689410a021140500a00e2a8c822c2805420ab800000000000000000000000000000000000000000000000023fe689410a021140500a00caa8c822c2805420ab801a329dec44091038490a8cb429a68b00222dc17a60519cbc43a689410a021140500200eaa9c822c2805520ab80183208d02ba2d51c085852f4b00a44467090cd5be0e11727daa689410a021140500200eaa8c822c2805520ab800ac129101be27719616a4044b1471c0ae135068816f206f999d689410a021140500200e2a9c822c2805520ab80183208d02ba2d51c085852f4b00a44467090cd5be0e116b1a73689410a021140500200e2a8c822c2805520ab800000000000000000000000000000000000000000000000023fe689410a021140500200caa8c822c2805520ab800000000000000000000000000000000000000000000000023fe499410a021140500a00eaa8c822c2805420ab800000000000000000000000000000000000000000000000023fe499410a021140500200eaa8c822c2805520ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "5699410a021140500a00eaa9c822c2805520ab90"⟩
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
end Thomson18.Deletion.Images.Fall.S111.C059
