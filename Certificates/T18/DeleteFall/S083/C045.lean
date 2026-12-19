import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 170297 through 170303 of forest segment 83 (4 roots,
walk cost 473). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C045
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "1c9140ed8a1e350161218ac5b931600a7829a208d0f219f5c4c69dc30a120140500a00e0290aa154201a0017880687acc0209474c18e895a1199e4095c93c10d12e2a0329bc1969dc30a120140500a00e0284aa154201a00178808a7990008ca95c18e89da2199e4094f04344e4c5405b39c42f69dc30a120140500a00c8290aa154201a0017880000000000000000000000000000000000000000000000017fe69dc302120140500a00e8290aa154210a80558820b0382c69a2579103509274c4ee5b2030940a418826bc8c04d69dc302120140500a00e0290aa154210a8055880000000000000000000000000000000000000000000000017fe69dc302120140500a00e0284aa154210a8055880000000000000000000000000000000000000000000000023fe69dc302120140500a00e0284aa154210a80550804172da0195464bd103b224090cf689c93946850171830ce08169dc302120140500a00c8290aa154210a8055880016a985218671392f4460b104867b40e28d0a62d278453754869d830a120140100a00c8290aa154211a0017880000000000000000000000000000000000000000000000013fe29dc302120140500a00e8294aa154210a805588000000000000000000000000000000000000000000000001bfe29dc302120140500a00e8294aa154210a805508185428445822181daf325c349c812c56e13cc38300d42833c7029dc302120140500a00e8294aa154210280558802588dc63b44c0408f5a5487988d520611016c815c989d9004629dc302120140500a00e8294aa054210a805588047715230202d3456f62a043048f40ca26aa07701914ad4692c29d830a120140100a00e8294aa154201a001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869dc30a120140500a00e829482154211f805520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "869dc302120140500a00e8294aa154214b805508669dc30a120140500a00e8294aa154211a001788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769dc302120140500a00e8294aa154214a805588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C045
