import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228599 through 228651 of forest segment 111 (15 roots,
walk cost 532). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C045
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "171204605320f438cd395228250622a2b09c6513da07302b9ba699410a021140500200e8a8caa0d28580102b8022e810463b5405bd83495018bcd0514e91856c1388d0236a88d689410a021140520a00eaa8caa2c040aa80809822a8140b231ed3b8c9408238bd264299020ce572c020b76488b689410a021140520a00eaa8caa240c0aa80809822d315101bc4e5a989010278b148814e62340f7096908f4a48d689410a021140520a00aaa8caa2c0c0aa80809822e495800b4cb3be0a40c82894d05350478ce9704405b2b81b8689410a021140520a00aaa8caa240c0aa80809806e4ac2861e22801e46954649cb01adc17b1401122869998444689010a021140500a00eaa98aa2c0c55000aa90148185a012cae33e0c3c489114c86915104067485eb73169c8a689010a021140500a00eaa98aa242c55000aa900000000000000000000000000000000000000000000000023fe689010a021140500a00caa9ca2242c55000aa90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "7699410a021140500a00eaa9caa0d20580102f907699410a021140500a00eaa9caa0d60580100f906699410a021140520a00eaa9caa2c0c0aa8080988699410a021140120a00ea89caa2d4800b902a487699410a021140520a00eaa9c822c1c05520aa10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8699010a021140500a00eaa9caa2d60550000f906699410a021140500a00eaa9caa0d28580102b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7699010a021140500a00eaa9caa2c2855000ab907699010a021140500a00eaa9caa2d28550002b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "86990102021140500a00eaa9caa2c2c55400aa9086990102021140500a00eaa9caa2c2855400ab9086990102021140500a00eaa9caa2d28554002b907699010a021140500a00eaa9caa2c2c55000aa90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "86994102021140500a00eaa9caa2d68154000b9086994102021140500a00eaa9caa2d60154000f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S111.C045
