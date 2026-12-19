import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 201573 through 201589 of forest segment 98 (7 roots,
walk cost 216). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S098.C041
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "c1441ec6acea1246503891039a25b14833d31204a780c49c87491450a022100540800e8a9007b6a0594002b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "6495450a023100540800e8a9007b7a01aa0107888491450a022100540800e8a9007b7a059580aa888491450a022100540800e8a9007b7a059400af888491450a022100540800e8a9007b7a05b4002f888491450a022100540800e8a9007b7a05b8001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "84954502022108540800e8a9007b7a01aa0157806495450a022100540800e8a9007b7a01aa011788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S098.C041
