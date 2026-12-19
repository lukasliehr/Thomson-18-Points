import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239565 through 239570 of forest segment 116 (5 roots,
walk cost 723). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C269
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1af32491831c5385001286b62e098a802714ef434233126c87e695430a020140540a00eaa8ca801d0205200790061515c81240f24191599a72190d0946f5300271e2b8261a0ea695430a020140540a00caa8ca801d020520079016963c231114581a276a1c029dc11be29808864298b6815344129d430a020140540a00eaa8ca801d0205200790000000000000000000000000000000000000000000000001ffe29d430a020140540a00eaa8ca801d02052006900000000000000000000000000000000000000000000000023fe29d430a020140540a00e8a8ca801d02052007900000000000000000000000000000000000000000000000023fe295430a020140540a00eaa8ca801d02052007900000000000000000000000000000000000000000000000023fe09d430a020140540a00eaa8ca801d0205200790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d430a020140540a00eaa8ca809c0205201f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d430a020140540a00eaa8ca809f0205200790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669d430a020140540a00eaa8ca809d0205201790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d430a020140540a00ea088a809fc0aa460520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d430a020140540a00ea08caa09e80aa400b90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C269
