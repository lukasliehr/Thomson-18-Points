import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 371463 through 371469 of forest segment 181 (7 roots,
walk cost 1029). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S181.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe695c10a028140400e01e951d04055811510a82000b505c9809e3891a561cc83ad2d28e0f600412190a7444d413695c10a028140400a01e950d440558195102a200650a22d31d825820453d2e69440624e30b94b8122879beb825695c10a028140400a01e950d04055811510aa201a97b0074184e1c49051561311e88b82382d8a114e9037e796e695c10a028140400a01e950c04055811510aa200660a20a2916060a276bdc92b44119d2c038905aa267a032c6a695c10a028140400a01e9505440558195102a2004921d855056080e287b5c629c611352b811c063cd15236f150685c10a028140400a01e950d04055811510aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695c10a029140400e01e951d04055818510aa20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695c10a029140400e01e951d540508185102b10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695c10a028140400e01e951d540558095119008"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6695c10a028140400e01e951d54015819510a018"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695c10a028140400e01e951d440558195102a20"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8695c10a028140400a01a951d540558195100790"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7695c10a028140400e01e951d04055819510aa20"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S181.C018
