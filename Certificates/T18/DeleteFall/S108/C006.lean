import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 222657 through 222664 of forest segment 108 (2 roots,
walk cost 175). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S108.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1c51422f3342c02c6a221276b991520c40880b80caf49de494769d430a021100500800e8a9007f2a002e0003880000000000000000000000000000000000000000000000023fe69d430a021100500800e2a9007f2a002e0003881c51422f3342c02c6a221276b991520c40880b80caf49de454769d430a021100500800caa9007f2a002e000388"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d430a021100500800eaa9007f2a812e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d430a020100500800eaa9007f02813f845410"⟩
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
end Thomson18.Deletion.Images.Fall.S108.C006
