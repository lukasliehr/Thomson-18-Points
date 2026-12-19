import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239794 through 239809 of forest segment 117 (6 roots,
walk cost 1151). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S117.C058
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1bfe69d4302020140540a00eaa8caa08d0150101790000000000000000000000000000000000000000000000001bfe69d4302020140540a00e2a8caa08d0150101790000000000000000000000000000000000000000000000001bfe61d4302120140540a00eaa8caa08d0150101790000000000000000000000000000000000000000000000001bfe61d4302120140540a00eaa8caa08c0150101790000000000000000000000000000000000000000000000001bfe61d4302120140540a00eaa0caa08d0150101790046391e91a00e0c4b06ad8a311a818440629f02b9713a53e04a61d4302120140540a00eaa0caa08d015010178008219a0b628a903c2e434f1034c412d8a40c2e4c5f029ec988661d4302120140540a00eaa08aa08d0150101790000000000000000000000000000000000000000000000001bfe61d4302120140540a00e2a8caa08d0150101790160225b07b145198470b911031626aa297048643ce51c3b085661d4302120140540a00e2a8caa08c0150101790000000000000000000000000000000000000000000000001bfe61d4302120140500a00eaa8caa08d01501017901a83a8b1831e6705201106b62d278a80e2c1e86882331048c2f61d4302120140500a00eaa0caa08d01501017900000000000000000000000000000000000000000000000023fe61d4302120140500a00eaa0caa08d0150101780071494e20208f5396d8198180d06204a77a9a27262c02f9753861d4302120140500a00eaa0caa08d0150100790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d4302120140540a00eaa88a808fc150160520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d4302120140540a00eaa8caa08f0150100790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302120140540a00eaa8caa08d0150101790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "769d430a120140540a00eaa8ca808f0205200790769d430a120140540a00eaa8ca808d0205201790"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d430a120140540a00ea088a808fc0aa460520"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S117.C058
