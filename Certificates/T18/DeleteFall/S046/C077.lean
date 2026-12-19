import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94869 through 94871 of forest segment 46 (2 roots,
walk cost 471). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C077
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "c30a20e89d82581446a4af5b40c1a4e51395109208799dcc1f7118112021108520a40a85590525500aa2154100000000000000000000000000000000000000000000000023fe3118112021108520a40a855d012ae00aa84a8000000000000000000000000000000000000000000000000017fe3118112021108520a40a855d012ac00aa84a81008249a078a1c3781416acac5b4e9180457a98e0c5102196ccc53118112021108520a40a8555012ae00aaa4a80018f2b8491a80b0c0d121da821a0e0c50a6004578d6d3a4c55503118112021108520a40a8555012ac00aaa4a810"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118112021108520a40a855d0527500aa215610"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77118112021108520a40a855d012af00aaa4a810"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S046.C077
