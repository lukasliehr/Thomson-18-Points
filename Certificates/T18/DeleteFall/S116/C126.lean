import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238742 through 238750 of forest segment 116 (5 roots,
walk cost 479). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C126
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨18,hex% "23fe699410a021140540200e8a88aa2c2802b80a0180f0588312a5866a1c41a80f640053a5e251a285906e685fc491689410a021140540a00eaa8ca82c2808380aa08184281100a9ab145e771869330a34c50a034827c0275bb0dc8d689410a021140540a00e2a8ca82c2808390aa080000000000000000000000000000000000000000000000023fe689410a021140540a00e2a8ca82c2808390aa001ac208d12b86f59c08505306010a8c0e3090cd5bd2e1179959d689410a021140540a00e2a8ca82c28083902a081e97351061d66044411a8a43322f72d22835480806521fdf1b0689410a021140540a00e2a8ca8242808390aa080000000000000000000000000000000000000000000000023fe689410a021140540a00caa8ca82c2808380aa080000000000000000000000000000000000000000000000013fe689410a021140540200eaa88aa2c2808390aa0810f52d312380719981134b06020a115cf6c5060ace3224489b6689410a021140540200eaa88aa2c2808380aa0822322582281ed3b8d04056a891264342070ce55be0c128a79a2689410a021140540200eaa88aa2c2802b80a0181cf0a41028cc23c5aa4308b332112880470ce9585487b4219a3689410a021140540200e2a8caa2c2808380aa080000000000000000000000000000000000000000000000023fe689410a021140540200e2a8caa2c2802b80a0180cb2b1d00a1476bc0911071030cd3ba092291178823597025bd689410a021140440a00eaa8ca82c2808380aa08184281100a9ab145e771869330a34c50a034827c0275b94e9b1689410a021140440a00e2a8ca82c2808390aa080000000000000000000000000000000000000000000000023fe689410a021100540a00eaa8ca82c2808380aa08184281100a9ab145e771869330a34c50a034827c0275b94f1b1689410a021100540a00e2a8ca82c2808390aa080000000000000000000000000000000000000000000000023fe499410a021140540200e8a8caa2c2802b80a01810e50d2f21d66645a1014503019029d2f6c54812dc120d481b3289410a021140540a00eaa8ca82c2808380aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7699410a021140540a00eaa8caa2d2800b8029187699410a021140140a00ea88caa2d6800b902a48"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8699410a021140540a00eaa8caa2c2800b80a918"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "5699410a021140540a00eaa8caa2c2802b80a118"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6699410a021140540a00eaa8caa2c2808390aa08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C126
