import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 166068 through 166068 of forest segment 81 (1 roots,
walk cost 275). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1bfe4918112020140520a40e82942a37405aa0555000000000000000000000000000000000000000000000000013fe4918112020140520a40e82942a37405aa015500000000000000000000000000000000000000000000000001bfe4918112020140520a40e82942a35424aa8555001606bce95060689584138683a5c27962b601a831023541d3cd74918112020140520a40e82942a35405aa0155000000000000000000000000000000000000000000000000023fe4918112020140520a40e82902a37405aa0155000000000000000000000000000000000000000000000000023fe4918112020140420a40e82942a37405a881550014063da141a05891634b8473a5c26bcb11ac0a418816411b43f4918112020140420a40e82942a35424aa8555000000000000000000000000000000000000000000000000023fe4918112020140420a40e02942a35424aa855500000000000000000000000000000000000000000000000001bfe4910112020140520a40e82942a37405aa05550012b684a31110c3c5d0519e0310257a2038a4e26a98b70371c774910112020140520a40e82942a37404aa8555000000000000000000000000000000000000000000000000023fe4910112020140420a40e82942a37405a881550010d501660b0511c12f391c541881829af2c46c008e95b99f0ae4910112020140420a40e82942a37404aa855500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74918112020140520a40e82942a37425aa855500"⟩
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
end Thomson18.Deletion.Images.Fall.S081.C036
