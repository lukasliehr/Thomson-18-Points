import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 36695 through 36861 of forest segment 17 (13 roots,
walk cost 1128). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S017.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "17fe69dc302120108500a80a0070aa15500528015c81c71ade98a1a2600c40a8b0581b149dc262a05091e819a85c8569dc302120100500a80a0070aa155405c0007c80000000000000000000000000000000000000000000000023fe69dc302120100500a80a0070aa155005c0007c80000000000000000000000000000000000000000000000023fe69dc302120100500a80a0070aa155005a0015c80000000000000000000000000000000000000000000000023fe69dc302120100500a80a0070aa05541580007c80000000000000000000000000000000000000000000000023fe69dc302120100500a80a0070aa055411a0015c80000000000000000000000000000000000000000000000023fe69dc302120100500a80a0070aa055411a0005c80000000000000000000000000000000000000000000000023fe69dc302120100500a80a0070aa055405a0015c80000000000000000000000000000000000000000000000023fe69dc302120100500880a0070aa155405c0007c80000000000000000000000000000000000000000000000023fe69dc302120100500880a0070aa055405a0015c80000000000000000000000000000000000000000000000023fe69dc300120108500a80a0070aa15500528015c80000000000000000000000000000000000000000000000023fe69dc300120100500a80a0070aa155005a0015c80000000000000000000000000000000000000000000000023fe69dc300120100500a80a0070aa055405a0015c80000000000000000000000000000000000000000000000023fe29dc302120108500a80a00742a1550005c056080000000000000000000000000000000000000000000000023fe29dc302120100500a80a00742a155005a0015c8"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "869dc302120100500a80a0074aa155415a8015c8869dc302120100500a80a0074aa155414ac05548869dc30a120100500a80a0074aa155411f0003c8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669dc302120100500a80a0074aa155415a0017c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "569dc302120100500a80a0074aa155415e0007c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869dc302120108500a80a0074aa1554003c15708"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "669dc302120108500a80a0074aa1554007c15608"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "8691c102120108500ac0a4074aa35545a8015540769dc302120108500a80a0074aa15541528015c8869dc302120108500a80a0074aa1554017c15208"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "8691c10a121100500a80a0074aa35545a8010fc08691c10a121108500a80a0074aa35545a80107c07691c10a120108500a80a0074aa35545a80117c0"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S017.C017
