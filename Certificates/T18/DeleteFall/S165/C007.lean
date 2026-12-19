import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 338676 through 338709 of forest segment 165 (6 roots,
walk cost 225). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S165.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe49d470a02010050088aba0540701511151455401af508e048dc4816265858829e098846f581a43214e130fec5849d460a02010050088aba0540701511151455400000000000000000000000000000000000000000000000023fe49d460a02010050088aba0540701511151455000a878d4e14430330e44ada0521ec0984d1c0a7891cb4816a5c5495450a02110050008aaa1540709604d4000f30"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "849d470202010052088aaa15607095115504d440749d470a02010050088aba054070951115345540849d450a02010050088abb554070d8003c100f28"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "649d470a02110050088aaa1540709604d4400f30849d470a02010050088aaa05407017913414d540749d470a02010050088aaa15407017913414d440"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S165.C007
