import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 267302 through 268047 of forest segment 130 (23 roots,
walk cost 1112). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S130.C009
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c30a020150540a00c2a8d0492a8138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8695c302020150540a00c2a8d0492a8178001f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695c302020150540a00c2a8d0492a817c000f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695c30a120150540a00c2a8d0492a800f811c08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695c302120150540a00c2a8d0492a800f815c08"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨5,hex% "8695c11a022150540a00c2a8d048dc000f801c188695c11a022150540a00c2a8d048d8003c100f888695c11a022150540a00c2a8d048da002c100f888695c11a022150540a00c2a8d048da002d100b887695c302120150540a00c2a8d0492a801f815808"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨6,hex% "8695c31a022150540a00c2a8d0489e000f800c188695c31a022150540a00c2a8d0489e000b800d187695c312022150540a00c2a8d0481e0170100f908695c312022150540a00c2a8d048160174100f908695c31a022150540a00c2a8d048160134100f908695c31a022150540a00c2a8d048168134100b90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨7,hex% "84910112122158560a40c2a898492915a80555008695c312122150540a00c2a8d04807c01c1158087695c312022150540a00c2a8d048bc001d100b888695c312022150540a00c2a8d048bc001c100f888695c312022150540a00c2a8d048bc001e1007888695c212022150540a00c228d048bc01a8401f908695c31a022150540a00c2a8d0489c000f801c18"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 23 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S130.C009
