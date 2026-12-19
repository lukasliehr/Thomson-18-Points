import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 181372 through 181392 of forest segment 88 (10 roots,
walk cost 442). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S088.C033
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1c4508cf29d881b41058629091913246f0214d5c0ee117d39b6495450a221140560a00a8280aa36010a1802a880000000000000000000000000000000000000000000000023fe495450a221140460a00e8280aa36010a1802a8822b40dd02bc8d030460a4ea8b14d41a0013c245a5c519d78d9a495440a221140560a00a8284aa27010a1802a88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "7495450a221140540a00e8284aa37010ab8185088495450a221140560a40e8284aa27001aa82603084954502221140560a40e8284aa37011aa81540084954502220140560a40e8284aa37011aa815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "84954502221140560a00e8284aa37011ab81540084954502220140560a00e8284aa37011ab8155007495450a220140540a00e8284aa37010ab819508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "5495450a221140560a00e8284aa37011a1802a88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8495450a221140540a00e8284aa27001af82603084954502221140540a00e8284aa37011af815400"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S088.C033
