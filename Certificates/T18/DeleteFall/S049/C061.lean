import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 101298 through 101318 of forest segment 49 (5 roots,
walk cost 403). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C061
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "23fe711811a021108520ac02854155240545204aa080000000000000000000000000000000000000000000000013fe711811a021100520ac0a85415524054e0016a08000000000000000000000000000000000000000000000001bfe711811a021100520ac0a05415534054e0016a0806f53901314f120a004b58b4160e1040f1b52b51e266108c9a8711811a021100520ac0a054154340555204aa00184128e97c1d132ca368408429691c4ce601a72c08f10511c3d711011a021100520ac0a85415534054e0016a08000000000000000000000000000000000000000000000001ffe711011a021100520ac0a85415534054e0016a000ce4a86502c4c3b5f10a204204b03214e788f1601a91ac898cc711011a021100520ac0a85415524054e0016a08000000000000000000000000000000000000000000000001ffe711011a021100520ac0a05415534054e0016a08000000000000000000000000000000000000000000000001bfe511811a021100520ac0a85415534054e0016a080000000000000000000000000000000000000000000000017fe311811a021100520ac0a85415534054e0016a0810f2b983011b149e065082b4160e4b4033c4c47a9820add299d311811a021100520ac0a854154340555204aa00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "6711811a021108520ac0a854155340555204aa088711811a021100520ac0a85415534055f0012a888711811a021100520ac0a85415534054f0013a888711811a021108520ac0a85415534054f0013a08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8711811a021108520ac0a85415534054e0017a08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S049.C061
