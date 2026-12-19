import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 327740 through 327761 of forest segment 160 (8 roots,
walk cost 857). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S160.C005
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "23fe5118312120148520a0aa854d81268002510a018000000000000000000000000000000000000000000000001bfe5118312120148520a0aa854d81262012510a0180000000000000000000000000000000000000000000000023fe5118312120148520a0aa854d81262002510a018000000000000000000000000000000000000000000000001bfe5118312120148500a0aa854d8126a010501a4180000000000000000000000000000000000000000000000023fe5118312120148420a0aa854d81262002510a0180000000000000000000000000000000000000000000000023fe1118312120148520a8aa854d81268002510a018000000000000000000000000000000000000000000000001bfe1118312120148520a8aa854d81262012510a0180000000000000000000000000000000000000000000000023fe1118312120148520a8aa854d81262002510a018"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "75118312120148520a8aa854dc126a012510a018"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "75118312120148520a8aa854dc122a010505a418"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "75118312120148520a8aa854dc126a010501a418"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "75118312120148520a8aa854dc1268010501b418"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "85118312120148520a8aa854dc126a812100a11885118312120148520a8aa854dc122a012104a51885118312120148520a8aa854dc122a812104a11875118312121148520a8aa854dc120205a4145410"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S160.C005
