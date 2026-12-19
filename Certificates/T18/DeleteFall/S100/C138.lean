import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205603 through 205609 of forest segment 100 (3 roots,
walk cost 194). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C138
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1ae140a3501e1899874ad043b9308944b184866818f42be342f6990502020140520a40e8a84aa25541550540080000000000000000000000000000000000000000000000023fe6990502020140520a40a8a84aa25541550540080000000000000000000000000000000000000000000000023fe6990502020140420a40e8a94aa255415505400822d21c45301c37a60a62161894e980c24309cb63d0d029cf0492990502020140520a40e8a94aa25541550540080000000000000000000000000000000000000000000000023fe2990502020140520a40a8a94aa25541550540080000000000000000000000000000000000000000000000023fe2990502020140500a40e8a94aa25541550540080000000000000000000000000000000000000000000000023fe2990502020140420a40e8a94aa2554155054008"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "76998502020140520a40e8a94aa2d54155054008"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "76998502020140520a40e8a94822d5455500552076998502020140520a40e8a94a22d54555001520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C138
