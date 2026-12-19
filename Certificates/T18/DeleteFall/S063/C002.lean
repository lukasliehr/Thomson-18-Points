import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 130822 through 130840 of forest segment 63 (10 roots,
walk cost 748). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S063.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "23fe695430a122140540000e00f95432a0007801c080000000000000000000000000000000000000000000000017fe695430a022140540800e00f95432a0138001f800af5a00408cc953a2d81d8228e06205e7438498b1405b4e7422695430a022140540800e00f95432a0138001b800000000000000000000000000000000000000000000000013fe4954302022140540800e00fd4432a017c000f80000000000000000000000000000000000000000000000001bfe4954302022140540800e00ed5432a0178001b8802072e29428e230cac23db06804f091ca62d2728cc88c1b70234954302022140540800e00ed5432a01780017880000000000000000000000000000000000000000000000023fe4954302022140540800e00ed5432a0174000b880000000000000000000000000000000000000000000000023fe4954302022140540800e00ed4432a017c000f800251ba0849c46034916296f2340e30c225b148815e989d2313e4954302022140540800e00ed4432a0178001b880000000000000000000000000000000000000000000000013fe4954302022140540000e00ed5432a017c000f800000000000000000000000000000000000000000000000023fe4954302022140540000e00ed5432a015c000f800000000000000000000000000000000000000000000000023fe4954302022140540000e00ed1432a017c000f800000000000000000000000000000000000000000000000023fe4954302022140140000e00ed5432a017c000f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "86954302022140540800e00fd5432a0168005f8886954302022140540800e00fd5432a016a0057888695430a022140540800e00fd5432a013a0017886695430a022140540800e00fd5432a0138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "86954302022140540800e00fd5432a017a001788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "76954302022140540800e00fd5432a0178001f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "66954302022140540800e00fd5432a017c000f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "7695430a122140540800e00fd5432a000f811c0886954302122140540800e00fd5432a000b815d088695430a122140540800e00fd5432a000b811d08"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S063.C002
