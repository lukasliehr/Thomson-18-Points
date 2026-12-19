import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 93910 through 93910 of forest segment 45 (1 roots,
walk cost 79). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S045.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "12864564741e70184150cad7292b03da38c1060b04521d1f5bc795c112020100520840a855c0102a80aa84aa80128645c47c0076984150cab7296d3bc038c1060b045226a85bb795c112020100500840a855c010aa80aa84aa801286c464141c7619e152ca0728a979c438c1060b1ab2024a9b57958112020100520840a855c010aa80aa84aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "5795c112020100520a40a855c010aa81aa84aaa0"⟩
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
end Thomson18.Deletion.Images.Fall.S045.C017
