import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 211076 through 211093 of forest segment 103 (5 roots,
walk cost 628). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6699c50a021140560a00e8a84aa2c0c0aa808098"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699c50a021140560a00e8a84aa2c0c08290aa08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "46998502021140540a00e8a84aa2c2c55400aa9086998502021140540a00e8a84aa2c2855400ab90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7699c50a021140540a00e8a84aa2c2808390aa08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S103.C004
