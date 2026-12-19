import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337770 through 337778 of forest segment 164 (4 roots,
walk cost 473). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C170
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1bfe7190508121148500a8ab9049c002aa1180070280000000000000000000000000000000000000000000000023fe7190502101148520a8ab0149e00860450403c1012c53cc2281638222e21da129dc40c12f8984d58d0c028a31087190502101148520a8aa8149e00860450403c100d02b5225016161e2e221e32c02471d2b688d178c0c428a31083190502121048520a8aa8149e00860454403c100000000000000000000000000000000000000000000000023fe3190502121048520a8aa8149e00860454401c300000000000000000000000000000000000000000000000023fe3190502101148520a8ab8149e00860450403c100000000000000000000000000000000000000000000000023fe3190502101048520a8aa8149e00860454403c30"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7719050a121148520a8ab9049c002aa138007028"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "87190502121148520a8ab9549e0086002810343877190502121148520a8ab9549a0086002810b438"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "67190502121148520a8ab8149e00860454403c30"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S164.C170
