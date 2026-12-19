import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 45624 through 46792 of forest segment 22 (36 roots,
walk cost 1869). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S022.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1ffe69d430a020100500a80a0074aa155013d000bc016c308851b54e4bd10884e0190c8542293942f6356e102e9022695410a021100500a80a0078aa15540aac185401230ad07689c0892057994c39469581c18b58221a0a7a2218aa691410a021100500a80a007ca815540aac185401230ad07689c0892057994c39469581c18b58221a0a7a221caa691410a021100500a80a006caa15540aac185400000000000000000000000000000000000000000000000023fe499410a020118500a40a006caa15504aa0015c00000000000000000000000000000000000000000000000023fe4994102020118500ac02006caa15505aa0055c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "86994102120118500ac0a007caa15505a80155c086954302120108500a80a007caa3554007c156088695410a021100500a80a007caa35540aac18548769d4302120108500a80a007caa15541528015c8769d4302120108500a80a007caa1554017c15208"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "66994102020118500ac0a007caa15505aa0155c086990102020118500ac0a407caa15505aa0555408699410a021110520a80a007caa15505a8010bc88699410a121110500a80a007caa15505a8010fc08699410a120118500a80a007caa15505a80117c0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "8699410a021110500a80a007caa15505aa8105c876994102020110520ac0a407caa15505aa8155008699410a021110500a80a007caa15505aa0107c88699410a021118500a80a007caa15505aa0107c08699410a021118500ac0a007caa15505aa0105c05699410a020118500ac0a007caa15505aa0115c0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨9,hex% "869d410a021110500a80a007caa15500aac185488699410a021110500a80a007caa1550585c0aa888699410a021110500a80a007caa155058540aac88699410a021110500a80a007caa15505a5002bc88699410a021110500a80a007caa15505ac000fc88699410a021110520a80a007caa1550581c0aa888699410a021110520a80a007caa15505a9000bc88699410a021110520a80a407caa1550582c0aa088699410a021110520ac0a407c8215505aa805520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "869d410a021110500a80a007caa15501a5002bc8869d410a021110520a80a407c0a15501aac45420"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "869d410a021110500a80a007caa15501ad000bc8"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "769d410a021110500a80a007caa15501ac000fc8"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨4,hex% "869d430a021110500a80a007c0a155012fc45420869d430a021110520a80a007c0a155012bc45420869d4302020110500a80a007caa155002bc17508869d430a020110500a80a007caa155002bc13508"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "869d430a021110500a80a007caa155012d000bc8"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "869d430a021110500a80a007caa155012e0007c8"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "869d430a020110500a80a007caa155013d000bc8"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 36 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S022.C002
