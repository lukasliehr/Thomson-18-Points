import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 175324 through 175324 of forest segment 85 (1 roots,
walk cost 145). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C085
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "61626062ac910344e3bd0a4344433d407046c5a62581ee3c6a69d4702220140500a40a82980209540558455200000000000000000000000000000000000000000000000017fe69d4702220140400a40e8298020954055845520061821c52280f144cc5b4e933d0d1106a0382562e278278f4b769d4702220140400a40e8298020950055845520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4702220140500a40e829c020954155845520"⟩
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
end Thomson18.Deletion.Images.Fall.S085.C085
