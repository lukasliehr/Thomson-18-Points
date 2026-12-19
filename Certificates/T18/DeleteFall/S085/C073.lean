import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 175246 through 175289 of forest segment 85 (15 roots,
walk cost 871). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C073
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1e81a824481c289e0c69965396291902e5c0c2031e86a9ff00669d470a221140500a00e82980a015402594542008f715905452d1a0071182b5320f4340b49882744e3095d1c1469d470a221140500a00e829802015402594552008f715905452d1a0071182b5320f4340b49882744e309701c7c69d470a221140500a00e82980201540259454200695222f7408b014460b0ed6a98b0090f838243262519e7086669d470a221140500200e82980a01540259454200000000000000000000000000000000000000000000000023fe69d470a221140500200e82980a0054025945420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d450a220140500a00e829caa0d8003a101788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d450a220140500a00e829caa0d8003a901588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨7,hex% "869d470a220140500a00e829caa0154121911508869d470a221140500a00e829caa0154021912508869d4702220140500a00e829caa0154120915588769d450a220140500a00e829caa0dc001a901588869d450a220140500a00e829caa0dc000f801c18869d450a220140500a00e829caa0dc000b801d18869d450a220140500a00e829caa0de000b800d18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669d4702220140500a00e829caa0154121915508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869d470a221140520a00e829c0a0154121945420"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d470a220140500a00e829caa0154025913408"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "869d470a221140500a00e829caa0154125100198"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "769d470a221140500a00e829c0a0154125945420"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "669d470a221140500a00e829c020154125945520"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S085.C073
