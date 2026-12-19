import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 175326 through 175367 of forest segment 85 (10 roots,
walk cost 375). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C087
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "869d470a220140500a00e829caa015c125111408869d470a220140500a00e829caa015c025113408869d4702220140500a40e829caa0954141805508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d4702220140500a00e829caa015c125115408"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "869d470a220140500a00e829caa015c134100518869d4702220140500a00e829caa015c035117008869d470a221140500a00e829c82015c125105520769d470a221140500a00e829c0a015c125145420869d470a221140500a00e829caa005c125102818869d4702221140500a00e829caa015c125115400"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S085.C087
