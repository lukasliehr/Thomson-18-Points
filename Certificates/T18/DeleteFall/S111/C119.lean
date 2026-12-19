import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229369 through 229374 of forest segment 111 (5 roots,
walk cost 757). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C119
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1bfe69d410a021140500a00eaa9ca80d2000b90281820f5118e4b4b10ac0611c684460c534cf580444b823395afc6869d410a021140500a00eaa98aa052000b9028180624b0a7405a08920a72de6394234b8447ad8069a305219710269d410a021140500a00eaa98a8052000b9028181074b006685c288e0a79165394695b8247c60c008c8535fe04369d410a021140500a00e8a9ca80d2000b9028181f0489ab530b10b80821c66442266a98b7904048c2e397b3c7d69d410a021140500a00caa9ca80d2000b9028180000000000000000000000000000000000000000000000023fe699410a021140500a00caa9ca80d20028100f880c00c5831114581de84b5cb71ca113409190d14298b7c1728e7699410a021140500a00caa9ca80d2000b9028180000000000000000000000000000000000000000000000023fe699410a021140500a00caa98a80d2000b90281814449cc0185057add1831a220ce5088d17a5cd44160530e1ceb29d410a021140500a00e8a9ca80d2000b902818"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d410a021140500a00eaa9caa0d2002b900518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d410a021140500a00eaa9caa0d2000f902818"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d410a021140500a00eaa9caa0d2002c100f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d410a021140500a00eaa9caa0d2002e100788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d410a021140500a00eaa9caa0d6000b900518"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S111.C119
