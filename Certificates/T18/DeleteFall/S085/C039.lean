import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 174983 through 174985 of forest segment 85 (3 roots,
walk cost 193). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C039
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "1bfe49d4502220140500a40e828c8a0d541558054200000000000000000000000000000000000000000000000013fe49d4502220140500a40e828c8a0d54155005420023615e84b4900444b3a8ce321a053c825b0617260589f6603049d4502220140500a40e828c8a0d540558054200000000000000000000000000000000000000000000000017fe49d4502220140500a40e828c8a0d501558054200000000000000000000000000000000000000000000000023fe49d4502220140500a40e828c8a0d50155005420023615e84b4900444b3a8ce321a053c825b0617260589d220d049d4502220140500a40e828c8a0d5005580542019021c295156088da8789c63c0612c52b611c053cc26a32e81e49d4502220140500a40e828c8a055415580542019021c295156088da8789c63c0612c52b611c053cc26a2fe0a349d4502220140500a40e828c8a0554155005420000000000000000000000000000000000000000000000001bfe49d4502220140500a40a828c8a0d541558054201ec128a75860088da9411c63a6212c16e20d80688cf5212b99a49d4502220140500a40a828c8a0d540558054201d051c0940de4895a6585823c1312846f62dc432140136d455149d4502220140500a40a828c8a05541558054201a04b1e1320b02446a13967321a28b8247a80b49ca36436f43b49d4502220140500a00e828c8a0d541558054200000000000000000000000000000000000000000000000017fe49d0502220140500a40e828c8a0d541558054200000000000000000000000000000000000000000000000023fe49d0502220140500a40a828c8a0d541558054200000000000000000000000000000000000000000000000023fe4994502220140500a40e828c8a0d54155005420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4502220140500a40e829caa0d54055814088"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4502220140500a40e829c8a0d54155805420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d4502220140500a40e829caa0d54155010188"⟩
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
end Thomson18.Deletion.Images.Fall.S085.C039
