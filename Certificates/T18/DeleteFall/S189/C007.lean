import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 387213 through 387234 of forest segment 189 (9 roots,
walk cost 1330). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S189.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "17fe6158312028150500d70285095403401209057100000000000000000000000000000000000000000000000017fe6158312028150500d7028509540140160904f100c70ad2e01045431f16aa03204ac199c269e11428097ac2c42a6158312028140500d702850d540078130902818000000000000000000000000000000000000000000000001bfe6158312028110500d70285095403501609017100000000000000000000000000000000000000000000000017fe6158310028150500d7028509540340160905f00000000000000000000000000000000000000000000000001bfe6154312028150500d70285095400d817010281812451e01735e858ca2030d10352b508ef8a1c12c0c460ef50d26154312028150500d70285095400b8160102818000000000000000000000000000000000000000000000001bfe6150312028150500d702850d540140170901f100ec6a430190483396f895401b0867c0a1722271296968066c256150312028150500d702850d500140170901f10020134ec828c540d6e792290ac64730aa01da9408cf8c0531c26148310028150500d7028509540340160905f00000000000000000000000000000000000000000000000001bfe4158312028150500d702850d540140170901f10148481a68ae03709e1390ac5a4a7681517c06c08906238a606f4158312028150500d702850d500140170901f101ee3012c81e2151564688684ae301b0a76814f3102243b7a5604158312028150500d702850d500140170901710000000000000000000000000000000000000000000000001bfe4158310028150500d702850d5401c0170901f10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7615c312028150500d702850d5400f8170102818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76158312028150500d702850d5400f8170902818"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "76158312028150500d702850d5401c0170901f10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76158312028150500d702850d5401d0170901710"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "86158312028150500d702850d5402f81609028186615c312028150500d702850d5409c0150101f10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "76158312028150500d702850d540350160905710"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "76158312028150500d702850d540340160905f10"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "76158312028150500d702850d5403d0160901710"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S189.C007
