import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 167378 through 167384 of forest segment 81 (4 roots,
walk cost 464). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C143
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1bfe4954312220140500a00e82942a370002b8175000000000000000000000000000000000000000000000000017fe4954312220140500a00e82942a370002b811508000000000000000000000000000000000000000000000001bfe4954312220140500a00e82942a370000b8075080000000000000000000000000000000000000000000000013fe4954312200140500a00e82942a374002b8175001a451c23401855a62f71a02284838a4ef32dc2441806abf0c384954312200140500a00e82942a27c002b8175000000000000000000000000000000000000000000000000023fe4954312200140500a00e82942a27c002b8075000e28154008cc9621af72e240bc8329c4d41a29701505b033d944954312200140500a00e82942a25c002b8175000000000000000000000000000000000000000000000000023fe4954310200140500a00e82942a27c002b81750020b4b9a050e2c090cf414e24c48e6a20b78c25119403b191db9495430a220140500a00e82942a378000b80350818b48465310ea441af889c0198812c60879d2b629a27026543e4954302220140500a00e82942a378012b8155000000000000000000000000000000000000000000000000023fe4954302220140500a00e82942a378000b8135080830b1c058a25825e63b50a49cad13960304644460a7b3445ad4954302220140500a00e82942a378000b807508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495431a220140500a00e82942a37c002b813508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74954312220140500a00e82942a37c002b817508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "64954312220140500a00e82942a37c012b815508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8495431a221140520a00e82942a270012b827810"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S081.C143
