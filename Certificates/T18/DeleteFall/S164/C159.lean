import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337676 through 337718 of forest segment 164 (12 roots,
walk cost 768). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C159
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "223640470188d5b94f2a1218b88643ce50898a1a60d02d5a882719050a121148500a8ab8049c008c00554058300000000000000000000000000000000000000000000000023fe7190508101148500a8ab1049c008c00554078300000000000000000000000000000000000000000000000023fe7190508101148500a8ab1049c008c0055407810050290ef3442b028696390d5418200d06205ab7b8b149ff84387190502120148120a8898049e008e112a845540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "67190502121148520a8ab9549c000c011c10783077190502121148520a8ab8049f000c111c14554077190502121148520a8ab9549e0008111c102838"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "67190502121148520a8ab9549c008c011410783077190502121148520a8ab8049f008c1114145540"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7719050a121148520a8ab9049e008c1028305540"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8719050a121148520a8ab8049f008c14414055086719050a121148520a8ab8049c008c0455407830"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7719050a121148520a8ab9049e008c0055403830"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "6719050a121148520a8ab9049c008c0055407830"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "67190502121148120a88b8049f008e112a84554077190502121148120a88b8149f008e112a845440"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S164.C159
