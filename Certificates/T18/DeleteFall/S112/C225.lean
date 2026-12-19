import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 230324 through 230330 of forest segment 112 (6 roots,
walk cost 1208). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C225
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "1bfe69d4302120140500a00eaa98aa0850055804298000000000000000000000000000000000000000000000001bfe69d4302120140500a00eaa94aa085005580429814359ca01110c4b60e899e119424321f13a5c26aa0b030c940769d4302120140500a00eaa1c2a0ad0017801218004125a5585471b9117b206204666896971500640ef546fac6869d4302120140500a00eaa18aa02d00178012181ae42c8f82623600e1114ca4ad9089dc053ca11350321a8b41969d4302120140500a00eaa182a0ad00178012180000000000000000000000000000000000000000000000017fe69d4302120140500a00eaa14aa08500558042980000000000000000000000000000000000000000000000017fe69d4302120140500a00eaa14aa02d001780121802042da629c8e1bc504c54c110c8681c11bd4c5a4e58c3da86569d4302120140500a00caa94aa08500558042980000000000000000000000000000000000000000000000017fe69d4302120140500800eaa18aa08500558042980000000000000000000000000000000000000000000000023fe69d4302120140500800eaa14aa08500558042980ee0b04f8a1a030caa22570581904b82412a2728ccd7a19f44469d4302120140100a00caa9c2a0ad001780121808051e2532c3013c6e4b50c6a0c41014f185cb644a74c3e905b69d4302120100500a00eaa98aa08500558042980e2792284c06e0342c32caa6a9e8310405b2230b93029cb2c7869d4302120100500a00eaa94aa08500558042980c50b140209a9744f042de3310274b84d40cb182c0a7b0b887d69d0302120140500a00caa94aa0a54055804098123415c201c8f5c54d8198130d0d204e58bd427260c02f3794969d0302120140500a00caa94aa0a140558040981d1418b05bd89690e01844a831513a56043cae69861113cf86629d4302120140500a00eaa1c2a0ad0017801218"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4302120140500a00eaa9caa0a50055004398"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d4302120140500a00eaa9caa0a54055804098"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302120140500a00eaa9caa0a50055804298"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d4302120140500a00eaa9caa0a50017905018"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d4302120140500a00eaa9caa0ad0007901418"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "669d4302120140500a00eaa9caa0ad0017801218"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C225
