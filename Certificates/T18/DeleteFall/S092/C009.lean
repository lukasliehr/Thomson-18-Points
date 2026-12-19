import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 188433 through 188434 of forest segment 92 (2 roots,
walk cost 274). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S092.C009
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "23fe491450a221140540a00e8289a02c202b4208e800000000000000000000000000000000000000000000000023fe491450a221140540a00e8289a02c202a4208f800000000000000000000000000000000000000000000000023fe491450a221140540200e8289a02c202b5008f800857b4d18218b1844a025c762de1725041280d844e530dd11af491450a221140540200e8289a02c202a520a7800a18300e68d2b345043a9e233c2c5b9024946789140836cf9be491450a221140540200e8289a02c202a5208f800857b4d18218b1844a025c762de1725041280d844e530dd15af491450a221140540200e8289a02c200b520a78002c88cf07a16d2b844524067b16644123129a0391c5886a866d491450a221140540200e8289a02c200b500a7801cc895104b48f1844b019477b111540815b402724e530c65276491450a221140540200e8289a02c200a520a7800000000000000000000000000000000000000000000000023fe491450a221140540200e8288a02c200b520a7800000000000000000000000000000000000000000000000023fe491450a221040540a00e8289a02c202b4208f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "4491450a221140540a00e8289a02c202b520af90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8491450a221140540a00e8289a02d682b5200b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S092.C009
