import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 389434 through 389744 of forest segment 190 (22 roots,
walk cost 1179). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S190.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "2251bdc662da4140274a900899cd4ad421848c821e72818608e415c310328150500d7028509d000b8150100a180b11bc07709815c0864a90d819cb024e218584895ea43627088415c310328150500d7028509d000b8050110a182251bdc662da4140274a900899cd4ad421848c821e7280fb1b3415c310328150100d7028509d000b8150100a18000000000000000000000000000000000000000000000001ffe415c310328140500d702850dd000b8150100a18000000000000000000000000000000000000000000000001ffe415c310328140500d702850dd000b8050110a1802b2b202325117b54371007434e333a055240b7888c886e0dbd4158310228150100d7028509d00b540170052080000000000000000000000000000000000000000000000017fe4118312128158500d50285094002bc5a08268200000000000000000000000000000000000000000000000013fe4118310328158500d5028509c002bc5a080682004e200d1828e540d6f6858962c90184aa01d2d43cd1138541c24118310328158500d4028509c002bc5a08068201c1791626c1892a00732871029f15a5a2418833b82c8143f84f4110112229150520d3028509f00d501d0810310225808e46bcc90a80b6206e8bd4058c86409a98302e3970945a4110112229150520d3028509f00d501c4810310"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "74158312328158500d702850dd000b81429050188411c312328150500d502850dd00ab85a0810a108411c31a228150100d502850dd008b85a0832a108415c312328150500d702850dd000b8150110a188415c312328150500d702850dd000b8158100a1884158312228150500d702850dd00b54017005218"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "74158312328158500d702850dd0021c10290551084158312228158100d702850dd000b8152932a00"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74118312328158500d5028509c00abc5a0826820"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "8415410a229150500d7028509f010c31ab01050884110312328158500d5028509f010c115785a08084158312228158100d702850dd00a1c32a005510"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7415010a229150520d6028509f010c31ab055080"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7415430a228150500d7028509e010c313f002830"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "84150302328158520d7028509a0108215582b8308415410a229158520d7028509e010821aa0238308415430a328150500d7028509e010c311f00283084154302228150500d7028509e010c317f002830"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨4,hex% "84150112229158120d302850df00d101d4822a1084150112229158520d202850df00d5019484508884150112228158520d302850df00d501d481050874150112229150520d302850df00d501d4810310"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S190.C006
