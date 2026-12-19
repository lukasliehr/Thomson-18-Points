import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 226245 through 226248 of forest segment 110 (3 roots,
walk cost 582). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S110.C065
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1444b4456056088dc881de638c2572d3179040640cd520f6d4069dc00a020140500a00caa90aa0da002e8024180000000000000000000000000000000000000000000000023fe69dc00a020140500a00caa90aa0d2002e8024180000000000000000000000000000000000000000000000023fe69dc00a020140500a00caa90aa05a002e802418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769dc10a020140500a00eaa94820df0055200790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769dc10a020140500a00eaa94aa0da000f902818"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669dc10a020140500a00eaa94aa0da002f802418"⟩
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
end Thomson18.Deletion.Images.Fall.S110.C065
