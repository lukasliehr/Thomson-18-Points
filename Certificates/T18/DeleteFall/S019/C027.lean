import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 39269 through 39305 of forest segment 19 (15 roots,
walk cost 1957). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S019.C027
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨18,hex% "23fe695c302120110100a80a0070aa255000bc05d0002588d2a2400b130ed33dc87a8412190c680a382dc78a55b1606958302120110500a80a0070aa3550009c15508144320604962b831ed704e249ca3219115b82f541a013051078695430a120110500a80a0074aa3550003c01d08000000000000000000000000000000000000000000000001ffe695430a120110500a80a0074aa3550003c01c080000000000000000000000000000000000000000000000023fe695430a120110500a80a0074aa3540003c01d08000000000000000000000000000000000000000000000001ffe695430a120110500a80a0074aa3510003c01d080000000000000000000000000000000000000000000000023fe695430a120110500a80a0064aa3550003c01d080000000000000000000000000000000000000000000000023fe695430a120110500a00a0074aa3550003c01d080000000000000000000000000000000000000000000000023fe694c302120110500a80a0070aa255000bc05d000000000000000000000000000000000000000000000000017fe495c30a120110500a80a0074aa3550003c01d080000000000000000000000000000000000000000000000023fe495c30a120110500a80a00742a3550003c01d0812f59e307290208cc4030ad6b20b009ea8a5c5090c838eee85b295c30a120110500a80a0074aa3550003c01d080000000000000000000000000000000000000000000000023fe295c30a120110500a80a0074aa3540003c01d080e2624011990d74550795643106743c257262a101706354b18e295c30a120110500a80a00742a3550003c01d0818b0262a78dc46950638830681693c60c71464321420bd314dc295830a120110500a80a0074aa3550003c01d0814e1b22d7a564280c20a0f06817063931508253a1e4199b013d295430a120110500a80a0074aa3550003c01d080000000000000000000000000000000000000000000000023fe295430a020110500a80a0074aa355003a8015c00000000000000000000000000000000000000000000000023fe095c30a120110500a80a0074aa3550003c01d08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695c30a020110500a80a0074aa355013e8005c8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "1695c30a020110500a80a0074aa355013a8015c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "8695c302020110500a80a0074aa355017a8015c88695c302020110500a80a0074aa355016a0057c88695c302020110500a80a0074aa355016a8055c88695c302020110500a80a0074aa355016ac05548"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8695c302020110500a80a0074aa355017a0017c8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8695c302020110500a80a0074aa355017e0007c87695c302020110500a80a0074aa3550178001fc8"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "6695c302020110500a80a0074aa355017c000fc8"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "8695c302020110500a80a0074aa355017d000bc8"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "6695c30a120110500a80a0074aa355000bc11d08"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "5695c302120110500a80a0074aa355000bc15d08"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "8695c302120110500a80a0074aa355010bc15508"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "7695c30a120110500a80a0074aa355000fc11c08"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S019.C027
