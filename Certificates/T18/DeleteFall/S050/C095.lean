import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103783 through 103783 of forest segment 50 (1 roots,
walk cost 366). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C095
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe3118112120108520ac0a85455526a010d00ac180c1691ea40ce07160c12e29095a77904c02d3133943822dac343118112120108520ac0a85455526a010d00a818000000000000000000000000000000000000000000000001bfe3118112120108520ac0a85455526a010900ac180c7891a340181715eb12a09784a76a48202e11339834281758e3118112120108520ac0a85455526a010900ac08000000000000000000000000000000000000000000000001bfe3118112120108520ac0a854555268010d00ac180000000000000000000000000000000000000000000000023fe3118112120108520ac0a854555268010d00ac10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118112120108520ac0a854d5526a010d00ac18"⟩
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
end Thomson18.Deletion.Images.Fall.S050.C095
