import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 402319 through 402382 of forest segment 196 (10 roots,
walk cost 710). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S196.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "18a3200748dc46962b78602284693c4905b98f321401340246b491450a021100420e0528a900f558052b04d01020652009389c17962b691832c4e91848f639703080a4340246b491450a021100420e0528a900f51845aa04d010"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8491450a021100420e0528a900fd1845ab04f0108491450a021100420e0528a900fd3845ab04e0108491450a021108420e0528a900fd1845aa04f0108491450a021108420e0528a900fd3845aa04e010"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6491450a021100420e0528a900fd5845ab04d010"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495450a020100400e0528a900ff7840ab019508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7495450a021100420e0528a900fd5841ab04d010"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "749d4702120108400e8528a900fa6842809157007499450a021108420e8528a900fa68428095aa008495470a021100400e0528a900fd58412f04d010"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S196.C007
