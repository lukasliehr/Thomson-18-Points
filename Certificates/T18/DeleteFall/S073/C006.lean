import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 150139 through 150155 of forest segment 73 (11 roots,
walk cost 2196). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S073.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "170120916bd893282329c0e641405a626438471b48f28629de7415c31a022140540a00d701014344100b8035080000000000000000000000000000000000000000000000017fe4158312022140560a40d701014354112a8055400000000000000000000000000000000000000000000000013fe4158312022140560a409701014354112a8055400000000000000000000000000000000000000000000000023fe4158312022140560a409701014344112a8055400000000000000000000000000000000000000000000000013fe4158312022140560a00d701014354112a8055400000000000000000000000000000000000000000000000023fe4158312022140460a40d701014354112a8055400000000000000000000000000000000000000000000000023fe4158312022140460a00d701014354112a805540000000000000000000000000000000000000000000000001bfe4158112022140560a40d701014354112a8155400000000000000000000000000000000000000000000000013fe4158112022140560a40d701014354112a8055400000000000000000000000000000000000000000000000023fe4158112022140560a409701014354112a8055400000000000000000000000000000000000000000000000023fe4158112022140560a00d701014354112a8155400000000000000000000000000000000000000000000000023fe4158112022140460a40d701014354112a805540150098716bd875a0824940e641405a4f11990e115a4785cb4fd4118312022140560a40d701014354112a8055400000000000000000000000000000000000000000000000023fe015c31a022140540a00d701414344100b8035080000000000000000000000000000000000000000000000023fe0158312022140560a409701414354012a805540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8615c31a022140540a40d701414354112a8115808615c312022140540a00d701414354112a815588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7615c312022140540a40d701414354112a815580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "16158312022140560a40d701414354112a815540"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "5615c31a022140540a00d701414354102b813508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "86158312022140560a00d701414354112b8155408615c312022140540a00d701414354112b8155088615c312022140540a00d701414354102b817508"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "56158312023140560a00d701414354112b815440"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7615c31a022140540a00d701414354102f813408"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7615c312022140540a00d701414354102f817408"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S073.C006
