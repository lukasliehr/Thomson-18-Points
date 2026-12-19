import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 377837 through 378011 of forest segment 184 (24 roots,
walk cost 718). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S184.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695410a029150420e01f9509500d5820a060828"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695410a028150400a01f950d540568194100b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7695410a029150400a01f950d500d6820a200b908695410a028150400601f9509500d58115960a20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨7,hex% "76954302128150400a01f950d54006815c100b908695430a128150400a01f950d54006811c100b908695420a028150400a01f950d1409e81a8200b908695430a029150400a01f950950096800b960a207695430a029150400a01f950d50096820a200b908695430a028150400601f810d5409581159454408695410a029150400a01f9509500d6800b960a20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "8699410a228150400e01f95015014415aa01170886954302128150400a01f810d540ae800b94544086954302128150400a01f950d5402e8148100b908695430a128150400a01f810d5408e800b94544076954302128150400a01f950d540868154100b90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨8,hex% "86914102229150420e01f95015034415ab0154008691410a229150420a01f95015034415a8010b886691410a228150400e01f95015034415aa011708869d410a228150400e01f95015014411aa0117088699410a228150400e01f95015014415b4002f088699410a229150420a01f95015014415a9000b885699010a229150420e01f95015014415ab0550008699410a229150420a01f95015014415a8010b88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 24 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S184.C024
