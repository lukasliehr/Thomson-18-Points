import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 390868 through 391146 of forest segment 190 (21 roots,
walk cost 2030). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S190.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "1cd789448222759980284694adf1814ed029061b02e112f940641d4702328150500d7028509a080b8150100a18000000000000000000000000000000000000000000000001bfe41d4702328150500d7028509a080b8050110a181013958373da93280b140910094b4b486445e7705838179247141d4702328150500d7028509a08038150100a18143595a183d8922007138d102d426a5f14188171e036155386341d4702328140500d7028509a080b8150100a1816561dc08c1aa324232204f5a80d4be28309c780c812b23887e41d4702328140500d7028509a080b8050110a181013958373da93280b140910094b4b486445e77058381513d6641d4702328140500d7028509a08038150100a180c502931104672356f63a086048230cae6811181d2b53ea511c41d4702328140500d7028109a080b8150100a181cd789448222759980284694adf1814ed029061b02e113b882741d4700328150500d7028509a080b8150100a18123511817ba0859c06134b10256a134ef8a0c40ba03614e513f41d4700328140500d7028509a080b8150100a180000000000000000000000000000000000000000000000023fe41d4700328140500d7028509a08038150100a180000000000000000000000000000000000000000000000023fe41d0700328140500d7028509a080b8150100a180000000000000000000000000000000000000000000000023fe4154700328158500d7020509a002b82206010680e15345049105719ec582230b0a77106f5a6264280d809835904150702328150500d7028109a00ab822040906810f30dc162daa3a4442c01100a0d4ad48344ef191c5605ca2064150702328150500d7028109a00a382204090680000000000000000000000000000000000000000000000023fe01d4702328150500d7028509a08038150100a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "74150702328158500d702850de08a1814090551084150702328158500d7028509a00ab814092b06074150702328158500d7028509a08ab814092a0607415470a328150500d7028509a088b810a12a060"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74154702328158500d7028509a00ab82a0601068"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "84150702328158500d702850de082ac100910318"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "84150502308158500d7028509a00abc3a802b06074150702328158500d7028509a082bc10292a060"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "64150702328158500d702850de0880c103105590"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "64150702328158500d7028509a00abc2a0601068"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "84150702328158500d7028509a08abc2a0408068"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "64150702328158500d7028509a00abc2a0409068"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "74150702328158500d702850de0881c055800198"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨3,hex% "741d0502228158520d702850da08d50055810188841d0702328158500d7028509a09403103805588741d0702328158500d7028509a01483103805588"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "741d0502228158500d702850da08d50055810388"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "741d4702328150500d702850da080b8150110a18"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨3,hex% "841d0702328158500d702850da082ac100910318741d0702328058500d702810d8080b8152905470841d4702328150500d702850da08a50017105018"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append (single data12 hit12)))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 21 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S190.C028
