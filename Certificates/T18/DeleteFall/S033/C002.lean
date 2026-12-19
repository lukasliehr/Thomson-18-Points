import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 69335 through 69452 of forest segment 33 (8 roots,
walk cost 385). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S033.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "6e0c00259489899e83a9ac3b8b008162410665262c7b76588c4954302122110540a80a0068a8354115e0007c00000000000000000000000000000000000000000000000023fe4954302122110540a80a0068a835411560007c00000000000000000000000000000000000000000000000023fe4954302122110540a80a0068a8354111e0007c006e0c00259489899e83a9ac3b8b008162410665262c7b6e01ad4954302122110540a80a0068a8354105e0007c0125638cb3860a8b5e0110683a4ae33d888816d80823513431bd4954302122110540280a0068a8354115e0007c00000000000000000000000000000000000000000000000023fe4954302122110540280a0068a8354105e0007c00000000000000000000000000000000000000000000000023fe4954302122110500a80a0068a8354115e0007c00000000000000000000000000000000000000000000000023fe4954302122110500a80a0068a8354105e0007c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "54954302122110540a80a006ca8355115e0007c8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "86954302022110540a80a006ca8355017a0017c86695430a022110540a80a006ca8355013a0017c88695430a022110540a80a006ca8355013e0007c88695430a022110540a80a006ca8355013c000fc884954302122118540a80a006ca83551007c15608"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "86954302122110540a80a006ca8355015e0007c876954302122110540a80a006ca8355015a0017c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S033.C002
