import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 171952 through 171980 of forest segment 83 (9 roots,
walk cost 921). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C232
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "20b1a5af544cc29c820a00e545806a20b708c9395e4184b3c1e495c70a201140500a00e8290aa370002d000b88185441c3589ed884864a8e03b92d445621bc248158a30339dae495c70a201140500a00e8290aa270002d000b881651b5f08a989310e00a04e5b1a07262a408a7819e1191bc8ed495c708220140500a00e8290aa370012a001588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495c70a221140500a00e8294aa370002a812588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8495c70a220140500a00e8294aa370002a813588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6495c70a220140500a00e8294aa370012a811588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨6,hex% "7495c70a221140500a00e8294aa370012c000f887495c70a221140500a00e8294aa370012d000b888495c70a220140500a00e8294aa370012b8115088495c702220140500a40e8294aa370012a8155808495c70a220140500a40e8294aa370012a8115808495c702220140500a00e8294aa370012a815588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C232
