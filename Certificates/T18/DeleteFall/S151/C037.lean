import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 309611 through 309616 of forest segment 151 (3 roots,
walk cost 96). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S151.C037
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "100619d04b4912ac271a84f4300d53cc25c48e3a4612c3120694990502021100520a8aa00ecaa05505540503501311ac4140184815ea699c781ca11a5c48ac02321ed62a774b74990502021100520a8aa00ecaa0550554050150124809cc3bc7102c2a418ad43d4d030c488d620c12e29d711914190502021100520a8aa00ecaa0550554050350"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "84990502020108520a8aa40fdaa2d5055401050874990502021100520a8aa00fdaa25505540503508489450a021108520a8aa40f50a2d504c010d428"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S151.C037
