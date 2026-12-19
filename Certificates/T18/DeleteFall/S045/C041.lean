import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94065 through 94065 of forest segment 45 (1 roots,
walk cost 185). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S045.C041
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "867a18358201895ca135273a5e5135640b81034583429aac687118112120108500a40a855c0126a81a904aa801e822c501c40d0b8a9619475322640dc1240022bd6d3a617d037118112120108500840a855c0126a81a904aa8010f30162725b1640a75102341a0b49da35448f2880c0b85881c7118112120108420a40a855c0126a81a904aa800000000000000000000000000000000000000000000000023fe6018112120108520a40a855c0126a81a904aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "67118112120108520a40a855c0126a81a914aaa0"⟩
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
end Thomson18.Deletion.Images.Fall.S045.C041
