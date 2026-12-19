import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 32088 through 32160 of forest segment 15 (13 roots,
walk cost 1286). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S015.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "693c1cd7a14258486030b10396d608e9829e40962830ecbce86954312120100500a80a00702a355000fc15c000000000000000000000000000000000000000000000000023fe495c302120110500a80a00742a3540007c05c080000000000000000000000000000000000000000000000023fe495c302120110100a80a00742a355000fc15c000000000000000000000000000000000000000000000000023fe495c302120100500a80a00742a355000fc15c000000000000000000000000000000000000000000000000023fe295c302120100500a80a00742a355000fc15c000000000000000000000000000000000000000000000000023fe095c302120110500a80a00742a3550007c05c08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8695c312020110500a80a00742a355002bc17508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8695c31a021110500a80a00742a355012d400ac8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8695c31a020110500a80a00742a355013d000bc87695c31a021110500a80a00742a355012e0007c88695c31a021110500a80a00742a355012d000bc8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "5695c31a020110500a80a00742a355013e0007c87695c31a020110500a80a00742a355013c000fc8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8695c312020110500a80a00742a355017a0017c88695c312020110500a80a00742a355016a8055c8"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8695c312020110500a80a00742a355017c000fc8"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7695c312120110500a80a00742a355000bc15d08"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "4695c312120110500a80a00742a355000fc15c08"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7695c31a120110500a80a00742a355011e0007c8"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S015.C002
