import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 309919 through 309919 of forest segment 151 (1 roots,
walk cost 93). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S151.C075
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe49d440a020100500a8aa00f50a05aa4d4002a40000000000000000000000000000000000000000000000001bfe49d440a020100500a8aa00f40a05aa4d4202a400000000000000000000000000000000000000000000000023fe495450a020100500a8aa00f50a0ca24d4002a500000000000000000000000000000000000000000000000013fe495450a020100500a8aa00f50a0c2a4d4002a501ea4aced344302b8441b00852226609d0781ab3906548668da6495450a020100500a8aa00f50a04aa4d4002a50"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d450a020100500a8aa00f50a0daa4d4202a50"⟩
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
end Thomson18.Deletion.Images.Fall.S151.C075
