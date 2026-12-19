import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 184976 through 184990 of forest segment 90 (8 roots,
walk cost 760). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S090.C044
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1bfe695430a021140540a00e828ca8354202b8025080cd7920c2c42e01c681292b535e883002090d15b8a349d5e07e695430a021140540a00e828ca8254202b8025080cd7920c2c42e01c681292b535e883002090d15b8a349cce07e495430a021140540a00e828ca8354202b8025080000000000000000000000000000000000000000000000023fe495430a021140540a00e828ca835420238025081ae48551640cf11c081948b629108ac0d790c910467715b890a495430a021140540a00e828ca8354002b80250814f389b05c4ae0a4082186c5320868171311e248c2e3958dcd2495430a021140540a00e828ca8350202b8025080000000000000000000000000000000000000000000000023fe495430a001140540a00e828ca8354202b802508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "76954302020140560a40e828caa354212a815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695430a021140540a00e828caa354202b812508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6695430a020140540a00e828caa354202b813508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76954302020140540a00e828caa354202b817508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "76954302020140540a00e828caa354212b815508"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "8695430a021140560a00e828caa340212b80a8508695430a021140560a00e8288a8354212b86052076954302021140560a00e828caa354212b815400"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S090.C044
