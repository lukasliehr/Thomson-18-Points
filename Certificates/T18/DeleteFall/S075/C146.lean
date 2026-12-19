import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 154968 through 154968 of forest segment 75 (1 roots,
walk cost 186). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C146
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "47531e10186d4ae0e41225095a4438cf38e0a0093162cebc85415450a023140540a00d70145436a012a0007880000000000000000000000000000000000000000000000023fe415450a023140540a00d70145427a012a0007880a660a04481a171deb522230b4a74bc83588d08b00e4282d067415450a023140540a00d70145427a00aa0103880000000000000000000000000000000000000000000000023fe415450a023140540a00d70145427a008a010388001535e41944649e0e42e2c095a47004f38cc853169847cd15a415450a023140540a00d70105436a012a000788083685e5601628a20951dc6395a17ad23218406460872876067415450a021140540a00d70145436a01aa0007880e15912e619e58022240d4d29d2c02de168e2a438448184b84f415450a021140540a00d70145436a00aa010788000000000000000000000000000000000000000000000001bfe415440a023140540a00d70145427a01aa00078808c49e250186d5220e589e16942444067799ca6452202c7bc85415440a023140540a00d70145427a00aa010788027531e50184d4ae0e40e24095a4438cf38e0a600498afae517415440a023140540a00d70145427a00aa010388027531e50184d4ae0e40e24095a4438cf38e0a600498ada5618415440a023140540a00d70145427a00a80103880000000000000000000000000000000000000000000000023fe415440a023140540a00d70145027a00aa01038808a32223024b061daf585c26a08129c70538cf4c58012dc4151015450a023140540a00d70145436a012a000788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7415450a023140540a00d70145437a01aa010788"⟩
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
end Thomson18.Deletion.Images.Fall.S075.C146
