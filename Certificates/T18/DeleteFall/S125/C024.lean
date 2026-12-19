import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 257218 through 257228 of forest segment 125 (7 roots,
walk cost 886). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S125.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "22e40d306bc4101967530858b150588a36bc86005c941f545a5691c10a121140540a00f2a04aa2540007810608186681ea2ac301446e39109321a47c54c00470588a74b95b547691c10a020140540a00f2a04aa2d40107800a180000000000000000000000000000000000000000000000017fe690c10a021140540a00f2a84aa2540107810a180000000000000000000000000000000000000000000000023fe690c10a021140540a00f2a84aa2540107810a10000000000000000000000000000000000000000000000001bfe491c10a121140540a00faa04aa2540007810608"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8691c10a120140540a00faa84aa2d4011d000b887691c10a120140540a00faa84aa2d4011c000f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7691c10a121140540a00faa84aa2d40007810e08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6691c10a021140540a00faa84aa2d40107810a18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8691c10a121148540a00f8284aa2d4010784a8408691c10a121148540a00fa284aa2d4010780a840"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7691c10a121148540a00fa084aa2d4010780aa40"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S125.C024
