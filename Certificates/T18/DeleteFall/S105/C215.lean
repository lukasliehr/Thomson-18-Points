import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 217032 through 217084 of forest segment 105 (8 roots,
walk cost 654). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C215
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "1ffe699450a023140540200e0a88a82c200a5102b8820f70911498a71900d6054b6460f20c015b50a498ee1163fdb6699450a023140540200e0a88a82c200a5102b80000000000000000000000000000000000000000000000001ffe691450a023140540200e8a88a82c200a5102b88000000000000000000000000000000000000000000000001ffe691450a023140540200e0a8ca82c200a5102b880000000000000000000000000000000000000000000000023fe689450a023140540200e0a88a82c2008590aa8004e09d9050083444c55b52f330101346b09dc5225117aa7c9c4689410a023140540a00e8a88a82c2808380aa080000000000000000000000000000000000000000000000023fe689410a023140540200e8a88a82c2008590aa800400b60b5311138dc53112f434057298b0a4e3208d17c26cc92299450a023140540200e8a88a82c2802b80a118000000000000000000000000000000000000000000000001bfe299450a023140540200e8a88a82c200a5102b8820f709674a0b11900d605464460f20da15a980498ee1162c9b6299450a023140540200e8a88a82c200a5102b801ee430a0208f06c56132543322303b8a113d236ac0a2320259f299410a023140540200e8a8ca82c2808380aa08000000000000000000000000000000000000000000000001ffe291450a023140540200e8a8ca82c200a5102b881ee09d82281313410a5b48341a3013464495c75840c7a9e95c4289450a023140540a00e8a88a82c2808380aa081ee430a0208f06c56132543322303b8a113d236ac0a2320299f289410a023140540a00e8a8ca82c2808380aa08167234d02bc4a025c81859103145706283120d5bc6911df25c5289410a023140540a00e8a8ca82c0808390aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7699450a023140540a00e8a8ca82c2000790aa187699450a023140540a00e8a8ca80c2c58010aa908699450a023140540a00e8a8ca80d60580100f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "1699450a023140540a00e8a8ca82c2008590aa88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "6699450a023140540a00e8a8ca82c2802b80a1188699450a023140540a00e8a8ca82c200a5102b888699450a023140540a00e8a8ca82c2008510ab88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6699450a023140540a00e8a8ca82c2808390aa08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S105.C215
