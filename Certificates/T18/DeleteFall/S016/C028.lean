import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 34192 through 34807 of forest segment 16 (20 roots,
walk cost 458). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S016.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "1bfe69dc30a120100500a00a0074aa455400bc01d081ae129e881e266056028c894adb089cae031481844f3136dc4569dc30a120100500a00a0064aa455400bc01d08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "769dc302120100500a00a0074aa555400bc15d08769dc30a120100500a00a0074aa555400bc11d08869dc302020100500a00a0074aa555417c000fc8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨8,hex% "8695c10a021100500a00a0074aa75541ac000fc88695c10a021100500a00a0074aa75541ad000bc88695c10a021100500a00a0074aa75541a5002bc87695c10a021100500a00a0074aa75541a5402ac87695c10a021100520a00a0074aa75541a1402ac88695c10a021100500a00a0074aa75540aac185488691c10a021100520a40a4074aa74145aa80aa10869dc30a120100500a00a0074aa555400fc11c08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨8,hex% "8695c30a020100500a00a0074aa755413a0017c88695c30a020100500a00a0074aa755413e0007c88695c30a020100500a00a0074aa755413c000fc88695c30a020100500a00a0074aa755413d000bc88695c30a021100500a00a0074aa755412e0007c88695c30a020100500a00a0074aa755402ac135488695c30a021100500a00a0074aa755402ac125488695c10a021100500a00a0074aa75541ae0007c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8695c30a120100500a00a0074aa755411e0007c8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 20 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S016.C028
