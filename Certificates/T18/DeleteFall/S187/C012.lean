import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 383165 through 383180 of forest segment 187 (6 roots,
walk cost 519). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S187.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "141d0702128148500d7028514543682155810308"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "741d0702128148500d7028514543680157821050"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "84150702128148500d70285145427822205157808415450a029140520d702851454278222051ab00741d0702128148500d7028514542680157829050"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "84150702128148520d7028514542782220515580"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S187.C012
