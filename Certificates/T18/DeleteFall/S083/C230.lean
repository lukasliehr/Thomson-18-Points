import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 171947 through 171948 of forest segment 83 (2 roots,
walk cost 317). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C230
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1e9119b05c54e2a02321c0c53228681698184e38c8f28429d95495450a221140500a00e8284aa37001a4002e800ed4a8865858088a0870de5394238256e7922c0344652172d82495450a221140500a00e8284aa37001840027880000000000000000000000000000000000000000000000023fe495450a221140500a00e8284aa36001a4002f800000000000000000000000000000000000000000000000023fe495450a221140500200e8284aa37001a4002f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "5495c50a221140500a00e8294aa37001a4002f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495c50a221140500a00e8294aa37001ad000b88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C230
