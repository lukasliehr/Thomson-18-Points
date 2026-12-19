import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 282290 through 282302 of forest segment 137 (6 roots,
walk cost 545). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S137.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe495411a022150540a00d2a08a48de000b800d080000000000000000000000000000000000000000000000013fe495411a022150540a00d2a08a48dc000b800d180000000000000000000000000000000000000000000000017fe495410a022150540a00d2a8ca08de000b800d080645218501c4b4c5d0785a6310650b50f3b9406422912f1e917495410a022150540a00d2a8ca08d6000b800d08000000000000000000000000000000000000000000000001bfe495410a022150540a00d2a8ca085e000b800d18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8495411a022150540a00d2a8ca48d8002f8034187495411a022150540a00d2a8ca48da002f8024187495411a022150540a00d2a8ca48d8002b803518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495411a022150540a00d2a8ca48de000b800d18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6495411a022150540a00d2a8ca48dc000b801d18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7495411a022150540a00d2a8ca48de000f800c18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S137.C017
