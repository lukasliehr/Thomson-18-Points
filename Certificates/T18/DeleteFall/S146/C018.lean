import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 299816 through 299819 of forest segment 146 (2 roots,
walk cost 59). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S146.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "aa1c52e6ac50090cf430e07208c5895068c25899e938200092495410a022050540a00d3c03601070037803c50000000000000000000000000000000000000000180e82031fff495410a022050540a00d3c03601070037803c100c1214083b9315a862641af4080a08ce64b17173ca48347008f495410a022040540a00d3c036811f002e2007880000000000000000000000000000000000000000000000023fe495410a022040540a00d3c036811f002e000788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8495410a022150540a00d3c0360107003fa03c506495410a022150540a00d3c036811f202e200788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S146.C018
