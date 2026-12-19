import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 153755 through 153765 of forest segment 75 (5 roots,
walk cost 227). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "17fe61d450a021140560a00970145422a80a1802a88000000000000000000000000000000000000000000000001bfe61d450a021140560a00970105432a80a1802a880000000000000000000000000000000000000000000000013fe61d450a021140460a00d70145422a80a1802a8820119dd12984803d6d51189644cd204a3021ca589e981f49dad61d440a021140560a00970145422a80a1802a8820119dd12984803d6d51189644cd204a3021ca589e981f4a1ad61d440a021140560a00970105432a80a1802a88204119f129da81ac0e60549645a448cc10214e5c0ef117d367f61d440a021140560a00970105422a80a1802a880c11c1e929c4802d8e511b1039a4094c362151589e981d75da161d440a021140460a00d70145422a80a1802a8816c30e0a0822e434e4795224b4683422c09caf111c05a904da561d410a021140560a00970145422a80a1802a8816c30e0a0822e434e4795224b4683422c09caf111c05a9049a561d410a021140460a00d70145422a80a1802a881011ba2629d8f11010535696910e124230454c599e7816d69a2615450a021140560a00970145422a80a1802a8804a3b60020e2e414cf0b12b4b4887081009de532d511b37e9bc615450a021140460a00d70145422a80a1802a88000000000000000000000000000000000000000000000001ffe41d450a021140560a00970145432a80a1802a8800a4b50b20e2e808e1794cc49c68701907b4a112d46246b85b241d440a021140560a00970145432a80a1802a88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "861d4502021140560a00d70145432a81ab815400"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "861d050a021140540a00d30145432a81af81d040861d450a021140560a00d70145432a81a1802a88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "861d4502021140540a00d70145432a81af815400861d0502021140540a00d70145432a81af815440"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S075.C012
