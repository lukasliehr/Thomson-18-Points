import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 47321 through 47343 of forest segment 23 (5 roots,
walk cost 549). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S023.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "6461c404152b541d1799a1218650bd074adc25422d03175c08695430a120110500a80a0078aa355001a8015c81cf21a30629a940ce01142b6b2114ac0a41cae13cc3092cc45b695430a120110500a00a0078aa355001a8015c80a251e0f6c48c42c69004ce535805a0cf21dc18a4b010e621b16954302120110500a8020074aa255014a8055c00000000000000000000000000000000000000000000000023fe6950302120110500a80a0078aa255014a8055c00000000000000000000000000000000000000000000000023fe6950302120110500a8020078aa355014a8055c0164489ee6c59001d4641423521ac5a62578cc41400e09f96dab6950302120110500a8020074aa355014a8055c02061a62b69dc2781440a0ac6c4e95818570950091e8198804d06950302120110500a00a0078aa355014a8055c00000000000000000000000000000000000000000000000023fe6950302120110500880a0078aa355014a8055c00000000000000000000000000000000000000000000000023fe6950302120110500880a0074aa355014a8055c00000000000000000000000000000000000000000000000023fe6950302120100500a80a0074aa355014a8055c00000000000000000000000000000000000000000000000023fe4950302120110500a80a006caa355014a8055c00000000000000000000000000000000000000000000000023fe2950302120110500a80a0074aa355014a8055c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8695430a120110500a80a007caa355011e8005c86695430a120110500a80a007caa355011a8015c886954302120110500a80a007caa355001fc15808"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695430a120110500a80a007caa355011e0007c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "46954302120110500a80a007caa355014a8055c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S023.C008
