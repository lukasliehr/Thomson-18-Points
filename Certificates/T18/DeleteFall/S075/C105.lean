import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 154816 through 154816 of forest segment 75 (1 roots,
walk cost 23). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C105
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "22b7b4c30308e814e14a90289de872a02184ad3258022da549141d460a023140540a00d70145426a002b8025080265386861e0f8a44b2900d3a50e02c8f33150189a5886a85be41d460a023140540200d70145426a002b8025082237a8cd70082814e14ad0c89deb6004e184ad3260822981da141d460a023140500a00d70145426a002b8025080030b8f01354c8ad09214cf3b00e520c9215a110e0b7c58149341d460a021140540a00d70145436a002b802508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "441d470a023140540a00d70145436a002b812508"⟩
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
end Thomson18.Deletion.Images.Fall.S075.C105
