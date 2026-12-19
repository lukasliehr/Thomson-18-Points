import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 203939 through 203941 of forest segment 99 (2 roots,
walk cost 248). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C088
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe495451a021140520a00e8a942a37800aa808188000000000000000000000000000000000000000000000001bfe495451a021140520a00e8a942a378002a80818814b0bdb04c50c394441980e531c06a2115a4e23106578554873495450a021140520a00e8a942a378002a8081880c15386768a207920562568494ee58c2f10191219aa822ef81e495441a021140520a00e8a942a27800aa8081880e12ac6882622601a6791ca4ac6129dc053224789a881b07c3d495440a021140520a00e8a942a37800aa8081880c14406559220789c7625aa4b8e508d6013c91629a68221e0c5095450a021140520a00e8a942a378002a808188"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495451a020140500a00e8a942a37801aa011788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495451a021140520a00e8a942a37800aa818188"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S099.C088
