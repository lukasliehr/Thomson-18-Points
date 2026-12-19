import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 317562 through 317567 of forest segment 155 (5 roots,
walk cost 910). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S155.C019
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe49d4702120108540a8aa00e9a80212285205550000000000000000000000000000000000000000000000001bfe49d4702120108540a8aa00e9a80212285205450000000000000000000000000000000000000000000000001bfe49d4502120108540a8aa00e9a80a122852054501ea72ce249a01881a428d883a62f285d0581aa1904c41b0047149d4502120108540a8aa00e9a80a102852054500a36096f240110b8c86a4ea429861bda0110258ae0e3a400c124954702120108540a8aa00e9a802122852055501608898e2406f519213950d7a90c036272846612d2e2437dc624954702120108540a8aa00e9a80212285205450000000000000000000000000000000000000000000000001bfe4954502120108540a8aa00e9a802122852055500000000000000000000000000000000000000000000000023fe491070212010854028aa00e8a80aaa484228508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "549d4702120108540a8aa00e8a80aba484228508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4702120108540a8aa00e9a00aba285201428"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d4702120108540a8aa00e9a00aba285009428"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "749d4702120108540a8aa00e9a80a1a285205510"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "749d4702120108540a8aa00e9a80a12285205550"⟩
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
end Thomson18.Deletion.Images.Fall.S155.C019
