import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 100459 through 100463 of forest segment 49 (4 roots,
walk cost 959). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "6409a2d4b94f59ca2430106810a608e958cce2c22478432c704158312120108520ac0a85445527014550481080000000000000000000000000000000000000000000000017fe4158312120108520ac0a85405537014550481080000000000000000000000000000000000000000000000023fe4158312120108520ac0a85405535014550481080000000000000000000000000000000000000000000000023fe4158312120108520a40a85445527014550481080000000000000000000000000000000000000000000000023fe4150312120108520ac0a85445537004550481080000000000000000000000000000000000000000000000023fe4150312120108520ac0a8540553701455048108"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "65118312120108500ac0a85445537019a104d508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "85118312120108500ac0a8544553701da5045408"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "65118312120108500ac0a8544553701da1045508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "75158312120108520ac0a8544553701455058108"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S049.C014
