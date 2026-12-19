import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 203549 through 203752 of forest segment 99 (27 roots,
walk cost 905). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C033
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe695c712120140500a00e0a902a350004a8015880000000000000000000000000000000000000000000000023fe695c712120140500800e0a902a350004a8015880000000000000000000000000000000000000000000000023fe695c712100140500a00e0a902a350004a8015880000000000000000000000000000000000000000000000023fe6958712120140500a00e0a902a350014a8055800000000000000000000000000000000000000000000000023fe6958702120140500a00e0a942a350014a805580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8691c512020140520a40e8a942a35005aa8155007691c512020148500a40e8a942a35005aa0155808495471a121140500a00e8a942a3500650110f8084954712120148500a40e8a942a25006701155808495471a121140500a00e8a942a2500670110f808495451a021140500a00e8a942a250067011af80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨7,hex% "8695c712120140500a00e8a942a350014b8055088695c71a120140500a00e8a942a350011e0007888695c712120140500a00e8a942a350010b8155087695c712120140500a00e8a942a350000b815d088691c51a021140500a00e8a942a350058580aa888691c51a021140500a00e8a942a350058500ab887691c51a021140520a00e8a942a350058180aa88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695c712120140500a00e8a942a350014a805588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7695c712120140500a00e8a942a350015a0017888695c712120140500a00e8a942a350015a801588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "8491451a021140520a40e8a942a270027015aa808695c712120148500a00e8a942a35001528015887695c712120140500a00e8a942a350015e000788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨8,hex% "84954712120148500a00e8a942a37002501157808495471a121140500a00e8a942a3700250110f808495451a021140500a00e8a942a370025011af808491451a021140520a40e8a942a370025015aa8084954712120148500a00e8a942a27002701157808495471a121140500a00e8a942a2700270110f808495471a021140500a00e8a942a2700270112f808495451a021140500a00e8a942a270027011af80"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 27 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S099.C033
