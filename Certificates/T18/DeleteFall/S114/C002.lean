import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 233619 through 233679 of forest segment 114 (20 roots,
walk cost 1378). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S114.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "ed1a5717b1c6414440a81060169829a271e28311e51863dc0a49d4302120140540a00eaa842a268101f81580012f22cd163a0851c611140d6260a02dc78a0cd13ca3207ddc1149d4302120140540a00e2a842a368101f81580002b225b07b14629c0813871031626aa09710c83bc23897e508649d4302120140540a00e2a842a268101f8158000ed1a5717b1c6414440a81060169829a271e28311e5186f806749d4302120140500a00eaa842a268101f81580010f099716c1c93a8441940c62a09581a6444ee110657844086849d4302120140500a00e2a842a368101f815800128095b15c14f238071984c62906681698c08271c61794d084a499410a020140540a00e2a842a32815aa01178004d291e91a00e0c4d03ad8a311a880440628657b9713a7a0898499410a020140540a00e2a842a32811aa0117801a74a80c59626805e270d0449ca38b16e78608500443345fc21499410a020140500a00eaa842a32815aa0117800000000000000000000000000000000000000000000000023fe499010a021140560a00e2a842a32811aa8550001847c0234814559a276a1c22b9e11c4e958886441806a80300f4954302120140540a00eaa842a368101f8158000cc1a5cb540b1234070a04f4280d3418b7089149de119404007495410a021140540a00eaa842a36810aa810588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "84994102020148540a00eaa842a36815aa015780"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6499410a020148540a00eaa842a36815aa011780"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨7,hex% "849d410a021140540a00eaa842a36810aa0187887499410a020140540a00eaa842a368159580aa887499410a020140540a00eaa842a36815bc000f888499410a021140560a00eaa842a368158380aa087499410a021140560a00eaa842a36815a1002b888499410a021140560a40eaa842a26805aa8290307499010a021140560a40eaa842a36815aa855000"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "749d4102020148540a40eaa842a36811aa015580849d4102020148540a00eaa842a36811aa015780849d410a020140540a00eaa842a36811aa011788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "849d410a021140540a00eaa842a36810aa818588"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "749d4302120140540a00eaa842a368100b815d08749d430a120140540a00eaa842a368100b811d08"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "749d4302120140540a00eaa842a368110b815508"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "849d430a121140540a00eaa842a268010f829030849d430a121140540a00ea0842a368110f80aa40649d430a120140540a00eaa842a368100f811c08"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "649d4302120140540a00eaa842a368101f815808"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 20 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S114.C002
