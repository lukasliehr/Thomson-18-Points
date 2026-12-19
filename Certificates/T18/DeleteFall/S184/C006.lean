import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 377209 through 377251 of forest segment 184 (7 roots,
walk cost 753). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S184.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "120740e62a82f1446d2310b3390f2080a885ac58ca74c0f00746994102021150420a01f1505542540154010b900b0209c6605a088de95a1473c0ad4ac612080c8bcce52190cc56994102021150420a01f1505542540154010990000000000000000000000000000000000000000000000001bfe6994102021150420a01e9505542540154010b901e87300a4ac701442d394c43222f2394c5c061101272b4530f66994102021150420a01e9505542540154010990120544c74384f0c0ab1b08d7190a0088f8ad8d284693c0049406990102021150420a01f1505540d405540109900000000000000000000000000000000000000000000000023fe6914102021150420a01e95055425401540109901033b4b14b15023c0e1182b620c4728095c5e269e0309638a5b6894102021150420a01f15055425401540109900f11114e6a1e380161614c981d2c58cad02a211390f21aca0984994102021150420a01f95055425401540109901826bc8532c300446e3a50a321c47c5401046b634b049f044844990102021150420a01f9505540d40554010b901a26288f740f11ac05324284298b8bcce10123234f0096031964990102021150420a01f9505540d40554010990"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7699010a029150420a01f9505542d40550010b907699410a028150400e01f9505542d4011f01081886994102128158400e01f9505542d40117015008"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76990102028158420601f9505542d50550011588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "76990102029150420a01f9505542d40554010b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76990102028158420601f9505542d50551001588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "76994102029150420a01f9505542d40154010b90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S184.C006
