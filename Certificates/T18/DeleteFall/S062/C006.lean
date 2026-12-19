import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 127028 through 127028 of forest segment 62 (1 roots,
walk cost 258). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S062.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1bfe69d430a120140540800e00f55432a0007801c08000000000000000000000000000000000000000000000001bfe69d430a120140540800e00f15432a000f801c081456200408cc95be2e81da228cc40bcf143849831405b4c0c9e69d430a120140540800e00f15432a0007801c080000000000000000000000000000000000000000000000023fe69d430a120140540800e00f15032a0007801c081653a40408cca641af8a1c21988129e28709e9831405b4b141c69d430a120140500800e00f55432a8007801c080000000000000000000000000000000000000000000000023fe69d430a120140140800e00f15432a000f801c080000000000000000000000000000000000000000000000023fe69d430a120140140800e00f15432a000b801c08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d430a120140540800e00f55432a800f811c08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S062.C006
