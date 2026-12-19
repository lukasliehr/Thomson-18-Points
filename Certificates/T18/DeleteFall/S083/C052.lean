import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 170455 through 170455 of forest segment 83 (1 roots,
walk cost 499). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C052
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "16033db1831444950119c4e62dc06aa293944f32061242e0063691c10a121140500a00e8094aa25425a8000f8016033db1831444950119c4e62dc06aa293944f3206124049140691c10a121140500a00e8084aa25425a8000f800000000000000000000000000000000000000000000000023fe691c10a121140500a00e8084aa25424a80107800000000000000000000000000000000000000000000000013fe611c10a121140100a00e8294aa25425a8000f800000000000000000000000000000000000000000000000017fe611c10a121140100a00e8284aa25425a8000f800000000000000000000000000000000000000000000000023fe491c10a121140500a00e8084aa35425a8000f800000000000000000000000000000000000000000000000023fe491c10a121140500a00e8084aa35424a80107800000000000000000000000000000000000000000000000017fe491c10a121140100a00e8284aa35425a8000f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6691c10a121140500a00e8294aa35425a8010f80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C052
