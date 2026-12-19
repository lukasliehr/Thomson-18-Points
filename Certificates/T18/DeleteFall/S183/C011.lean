import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 376611 through 376792 of forest segment 183 (8 roots,
walk cost 684). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S183.C011
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "17fe699410a028150420601f15045015014ab0115800000000000000000000000000000000000000000000000023fe699410a028150420601f150450150142b0115800000000000000000000000000000000000000000000000013fe699410a028150420601715045415014ab0115800000000000000000000000000000000000000000000000013fe699410a0281504206017150454150142b0115800000000000000000000000000000000000000000000000023fe699410a028150420201f150450150142b011580165181c650981891e881d2d38cad0262b0904c819ea43b18884699410a028110420201f95005415114ab0115801c148d67309e08918a6a0b038131195a47898b099ca82172ccc699410a028110420201f950054151142b0115800000000000000000000000000000000000000000000000017fe691410a028150420601f15045015014ab0115800000000000000000000000000000000000000000000000013fe691410a028150420601715045415014ab0115800000000000000000000000000000000000000000000000013fe689410a028150420601f15045015014ab0115800013a5a31157171a08511ec4142768123711e65098b844a8db3689410a028150420601715045415014ab0115800000000000000000000000000000000000000000000000023fe689410a028150420601715045015014ab011580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8699410a028158420601f95045415015aa0115807695410a028150400e01f95005435110ab0195087699410a028150420601f95005415115ab011580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "5699410a029150420e01f95041414015ab00a830"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6699410a028150420601f95045415015ab011580"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "869d4302128158400601f9504541501153001588869d410a028150400e01f95045415010ab0195084699410a028150400e01f950454150159500ab08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S183.C011
