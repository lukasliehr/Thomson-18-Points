import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 107904 through 107926 of forest segment 52 (3 roots,
walk cost 411). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S052.C082
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "63a5e481621609a35b90a4ada229c60705f053086444a745b711810a021108520a40a955d0125c001a10aa8004a205a78a20958d80798ae5a460694f0429820bcd171137c2e711810a021108520a40a954d0125c001a10aaa00000000000000000000000000000000000000000000000023fe711810a021108520a40a954d0125c001a10aa800000000000000000000000000000000000000000000000023fe711810a021108520a40a954d0125c001a10aa202253404a1ac0c0b4ee221e98b8243214c008af80d6d3a61845b711810a021108520a40a954d0107c001a10aaa0000000000000000000000000000000000000000000000001ffe711810a021108520a00a954d0125c001a10aaa01834b4e432c2a14510039e53102274548795ab0320748ccd445711810a021100520a40a954d0125c011a10aaa004f205878a20950d60718ad5a603034a7429820bcd1711578c7711810a021100520a40a954d0125c011a00aaa00000000000000000000000000000000000000000000000023fe611810a021108520a40a954d0125c001a10aaa0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118102021108520a40a955d55274011e005818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6711810a021108520a40a955d0127c011a10aaa0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7711810a021108520a40a955c0127404aaa15a10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S052.C082
