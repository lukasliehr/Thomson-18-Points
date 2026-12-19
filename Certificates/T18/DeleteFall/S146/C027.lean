import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 299847 through 299851 of forest segment 146 (3 roots,
walk cost 285). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S146.C027
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "a84c04d628f12046e7ac064386462c4a7c12089cad3063b88e495410a022150540a00d380360107003780785012a6c4c20160e204eb7b1037246878890884ad51c0c32d9c9ae495410a022150540a00d3803601070033807850000000000000000000000000000000000000000000000001bfe495410a022050540a00d38036010f00378078500000000000000000000000000000000000000000000000023fe495410a022050540a00d38036010f00378078400000000000000000000000000000000000000000000000023fe495410a022050540a00d3803601070037807c1008183566425f15140c1386743d22711a752c0c34423815e19a1495410a022050540a00d3803601070037803c500000000000000000000000000000000000000000000000023fe4954108022150540a00d38036010f003b807840"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495410a022150540a00d38036813f202c200f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495410a022150540a00d380360107003fa07c50"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495410a022150540a00d38036010f003fa07850"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S146.C027
