import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 168269 through 168269 of forest segment 82 (1 roots,
walk cost 585). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S082.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "23fe499450a221140500a00e82902236814ac000f800000000000000000000000000000000000000000000000023fe499450a221140500a00e82842a26814ac0003880000000000000000000000000000000000000000000000023fe499450a221140500a00e82842a26811ac00038804d5150008cc75ba2f626042848680cef13509701515b0ec591499450a221140500200e82842a26815ac000f801a511df1639091a80622c30601aa8ac46425c480cef0978fa65499450a221140500200e82842a26814ac000f800000000000000000000000000000000000000000000000023fe499450a221140500200e82842a26811ac000f800000000000000000000000000000000000000000000000023fe499450a221140500200e82842a26811ac0007880000000000000000000000000000000000000000000000023fe499450a221040500a00e82842a26814ac000f800000000000000000000000000000000000000000000000023fe499450a220140500a00e82842a26811ac000f800000000000000000000000000000000000000000000000023fe491450a221140500a00e82902236815ac000f800000000000000000000000000000000000000000000000023fe491450a221140500200e82902a36815ac000f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "4499450a221140500a00e82942a36815ac000f88"⟩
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
end Thomson18.Deletion.Images.Fall.S082.C015
