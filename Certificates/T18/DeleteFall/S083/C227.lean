import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 171928 through 171942 of forest segment 83 (5 roots,
walk cost 758). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C227
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "17fe495c50a221140520a00e8290aa37000a1802a8822e3116f4c06c03428114ea8a990321a05902f1392329f8dc57495c50a221140520a00a8290aa37000a1802a881874a80628963821ed891c119ca12452e79a0c5890a0357f060495450a221140500a00e8284aa37000ab8185000000000000000000000000000000000000000000000000023fe495450a221140500a00e8284aa37000a38185000000000000000000000000000000000000000000000000023fe495450a221140500a00e8284aa37000a38184080f0505af3444c02c881952e541806a0cf0922b1146971d5c885495450a221140500a00e8284aa370008b8185080000000000000000000000000000000000000000000000023fe495450a221140500a00e8284aa370008b8185000000000000000000000000000000000000000000000000023fe495450a221140500a00e8284aa370008b8184080000000000000000000000000000000000000000000000023fe495450a221140500a00e8284aa370008b8105080000000000000000000000000000000000000000000000023fe495450a221140500a00e8284aa370008b8085080000000000000000000000000000000000000000000000023fe495450a221140500200e8284aa37000ab8185000000000000000000000000000000000000000000000000023fe495440a221140500a00e8284aa37000ab8185000000000000000000000000000000000000000000000000023fe495410a221140500a00e8284aa37000ab818500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495c502220140500a40e8294aa37001aa815580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8495c502220140520a40e8294aa37001aa815500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6495c50a221140500a00e8294aa37000ab818508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7495c50a221140520a00e8294aa37001a1802a88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8495c50a221140520a00e8294aa37001a9000b88"⟩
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
end Thomson18.Deletion.Images.Fall.S083.C227
