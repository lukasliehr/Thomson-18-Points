import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 171442 through 171481 of forest segment 83 (10 roots,
walk cost 519). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C190
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1f00310e6a62258cc4504a74c22c5b8e353405090c813c0382d695c302320140500a00e8290aa354011200178820b0350f7262260cc4504a74c58b71e0353405090c813c73c1e6958302320140500a00e8290aa354015200178802778d452180b14111639a9219e208d0d0160a62dc78a65e1566958302320140500a00e8290aa35401520017800000000000000000000000000000000000000000000000023fe6958302320140500a00e8290aa2540152001788047791610186c441316a9c5219e11a1a229e0a0393162e621304958302320140500a00e8290aa3540152001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c302220140500a00e8294aa354017c000f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "8695c302320140500a00e8294aa354014a8055888695c30a320140500a00e8294aa354011a8015888695c302320140500a00e8294aa354000f815c088695c302320140500a00e8294aa354010b815508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695c302320140500a00e8294aa354015a801588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "8695c302320148500a00e8294aa35401428055888695c302320148500a00e8294aa35401438055087695c302320148500a00e8294a235401578015206695c302320140500a00e8294aa354015a001788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C190
