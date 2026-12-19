import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 207297 through 207331 of forest segment 101 (11 roots,
walk cost 1569). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C099
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "17fe69d470a020140500a00e828caa01e0130100f8008f4b4233810572a2b8198228e07704867a562445806aa8a41969d470a020140500a00e828ca201e0130100f900000000000000000000000000000000000000000000000017fe69d470a000140500a00e8a8caa01e0130100f901813a9118396d308a30248f62c0a4452e135e72848680e5f04d69d470a000140500a00e8a8caa01c0130100f901c740d8f5452d118050ac90501914344b4be06205c71942506869d470a000140500a00e8a8ca201e0130100f9007049ca01110a7adcc899a11c0e5090c87a5c26aa2b031b0c8569d470a000140500a00e0a8caa01e0130100f900000000000000000000000000000000000000000000000013fe69d4702020140500a00e8a8caa09c0150100f900af4ac61301448222d71d8229e03205c97984b8a1a062abf45f69d4702020140500a00e8a8caa0980150100f9002c32900208a75ba2f6a603284861c0ee1350f4ac0a8b3dfc7369d4702020140500a00e8a8ca209a0150100f900000000000000000000000000000000000000000000000023fe69d4702020140500a00e828ca209a0150100f901402218f7412b194460b4f10298b135114b82433ce51c16504a69d4702020140500a00e0a8caa09c0150100f9006e428c0209277b20b69621094f01988e4bd0d12e2a0319083f49d4702020140500a00e8a8caa09c0150100f9000c32143110253add16c1e9208251c0cd038ef4298b4c791d6129d470a020140500a00e829ca801e0130100f800000000000000000000000000000000000000000000000017fe29d470a000140500a00e8a9ca201e0130100f90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d470a021140500a00e8a9caa096000e100788769d470a021140500a00e8a9caa0960007900a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d470a020140500a00e8a9caa01e0130100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4702020140500a00e8a9caa01c0170101f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4702020140500a00e8a9caa01f0170100790"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d4702020140500a00e8a9caa01d0170101790"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "669d4702020140500a00e8a9caa09e0150100f90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "869d470a020140500a00e8a9caa08f0128100790869d470a020140500a00e8a9caa08d0128101790769d4702020140500a00e8a9caa09d0150101790"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "769d470a020140500a00e8a9caa08e0128100f90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C099
