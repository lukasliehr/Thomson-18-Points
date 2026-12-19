import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 119707 through 119732 of forest segment 58 (11 roots,
walk cost 1148). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S058.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe699c50a021140520800e00f45442a858080aa881453c58b3402f138690208d7290603591209eb804a748f9ac78699c50a021140520800e00f05442a858080aa8822c125cd3bcd00a80b28c888a14d64086701691844f39646c63691c50a021140520800e00f45442a858080aa88047791c86a62380161614ca49ded58ca0532011391121b6f882499c50a021140520800e00f45442a858080aa8810e2980320927535717b20120470308a74c50e7ad8a0372f06c299c50a021140500800e00f45452a05a4002b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7699c50a021140500840a00f45452a85aa8105c0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699c50a021140520840e00f45452a85a0802a88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6699c50a021140520840e00f45452a858080aa88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "7699c50a021140520800e00f45452a858180aa888699c50a021140520800e00f45452a85a1802a888699c50a021140520840e00f45452a858280aa08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "8699c50a021140500800e00f45452a85a5002b888699c50a021140500800e00f45452a858400af886699c50a021140500800e00f45452a85a4002f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "8699c50a021140500800e00f45452a85a5802a887699c50a021140500800e00f45452a858500ab88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S058.C007
