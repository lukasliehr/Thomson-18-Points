import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205301 through 205307 of forest segment 100 (3 roots,
walk cost 387). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C075
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1bfe495c50a021140520a00e8a94aa37000aa808188000000000000000000000000000000000000000000000001bfe495c50a021140420a00e8a94aa37000aa8081881b12094e43cf00ac0c30ca98214c890cd02d230bc4e39693c63495c50a021140420a00e8a94aa370002a808188000000000000000000000000000000000000000000000001bfe495c40a021140520a00e8a94aa37000aa80818808b70a030283133cec2a1a9434cf0920a008a71c58e4ae94463495c40a021140420a00e8a94aa37000aa8081881c852c073098389209695e1394311a5cf2418b1190a036d483c495450a021140520a00e8a84aa37000aa8081881c852c073098389209695e1394311a5cf2418b1190a036bacea495450a021140520a00a8a84aa37000aa8081881664a007609a1715ea89203184a74ae247b9903080a43582c35495450a021140420a00e8a94aa37000aa8081880c162465501e271dab8222408d272bc8b708d1601a882a10130495450a021140420a00e8a94aa370002a8081880000000000000000000000000000000000000000000000023fe495450a021140420a00e8a94aa360002a8081881220b48a82e23700c8794ec4ac677014c890251351079a5f078495440a021140520a00e8a94aa37000aa8081880000000000000000000000000000000000000000000000023fe495440a021140420a00e8a94aa37000aa8081880c582061381a4729eb626220bca748c8613971821a062b4e426095c40a021140520a00e8a94aa37000aa808188"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7495c502020148500a40e8a94aa37001aa0155808495c502020148500a00e8a94aa37001aa015780"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c50a021140520a00e8a94aa37000aa818188"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C075
