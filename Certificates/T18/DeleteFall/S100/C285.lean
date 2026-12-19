import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 206754 through 206754 of forest segment 100 (1 roots,
walk cost 80). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C285
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1ab0b86a79200889872a0c93a56e8960c008811a9a67a3d4c126994502120148500a00e8a94022d4005784552012d128b1831e6705003906b62d278280e894686882f313078276994502120148500a00e8a14022d4005784552016d1288e7a20388181394c93a56c8162e028611350f218998706984502120148500a00e8a94022d40057845520000000000000000000000000000000000000000000000001ffe6984502120148500a00e8a8c022d4005784552022832c0950a01795cd391838a4e5205cb6406f3080a437f284d6194502120148500a00e8a94022d400578455200447858502c715352e81d0640de433547284406413172cad0472984502120148500a00e8a9c022d4005784552014072d86284881b4514c1e72082f335d11a00c5a4e5543544f82984502120148500a00e8a1c022d4005784552010182540110ef338b15b58323d061046d745272a80b831edd4d2984502120148100a00e8a9c022d4005784552004461e094286b0442d2b8cf3340223d0a62dc11c13129c9c43d2194502120148500a00e8a9c022d4005784552000c505ed338b1240695a047419aa6406f2080b49ca17457952e2194502120148500a00e8a1c022d40057845520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "66994502120148500a00e8a9c022d40157845520"⟩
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
end Thomson18.Deletion.Images.Fall.S100.C285
