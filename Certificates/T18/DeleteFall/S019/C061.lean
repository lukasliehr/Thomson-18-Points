import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 40895 through 40912 of forest segment 19 (9 roots,
walk cost 554). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S019.C061
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1ffe495c10a220110500a80a0074aa27401b80007c8000000000000000000000000000000000000000000000001ffe495c10a220110500a80a0074aa27401b4000bc8000000000000000000000000000000000000000000000001ffe495c10a220110500a80a0074aa27401aa0015c8000000000000000000000000000000000000000000000001ffe495c10a220110500a80a0074aa27400bc0007c8000000000000000000000000000000000000000000000001ffe495c10a220110500a80a0074aa27400ba0007c8000000000000000000000000000000000000000000000001ffe495c10a220110500a00a0074aa37400ba0007c8000000000000000000000000000000000000000000000001ffe495c10a220100500a80a0074aa37400ba0007c8"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8495c10a220110500a80a0074aa37401bd000bc88495c10a220110500a80a0074aa37401b4002fc88495c10a220110500a80a0074aa37401b5002bc8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8495c10a220110500a80a0074aa37401bc000fc8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495c10a220110500a80a0074aa37401be0007c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "7495c30a221110500a80a0074aa374002a8125c88495c10a220110500a80a0074aa37401ba8015c88495c10a220110500a80a0074aa37401ba0017c8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8495c30a220110500a80a0074aa374012a8115c8"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S019.C061
