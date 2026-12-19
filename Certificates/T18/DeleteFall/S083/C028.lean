import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 170266 through 170267 of forest segment 83 (2 roots,
walk cost 661). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "13fe69dc10a020140500a00e8284aa05421b5002b800000000000000000000000000000000000000000000000013fe69dc10a020140500a00e0284aa15421b5002b800000000000000000000000000000000000000000000000023fe69dc00a020140500a00e8284aa05421b5002b800000000000000000000000000000000000000000000000023fe69dc00a020140500a00e0284aa15421b5002b800000000000000000000000000000000000000000000000013fe69d410a020140500a00e0284aa15421b5002b800000000000000000000000000000000000000000000000023fe69d400a020140500a00e0284aa15421b5002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "569dc10a020140500a00e8294aa15421b5802a88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669dc10a020140500a00e8294aa15421b5002b88"⟩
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
end Thomson18.Deletion.Images.Fall.S083.C028
