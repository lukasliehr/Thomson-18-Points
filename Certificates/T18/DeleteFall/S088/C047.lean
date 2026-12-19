import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 181545 through 181546 of forest segment 88 (2 roots,
walk cost 510). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S088.C047
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "17fe491410a221140540a00e8284a837015a5002b800000000000000000000000000000000000000000000000023fe491410a221140540a00e8284a837015a1002b800000000000000000000000000000000000000000000000023fe491410a221140540a00e8284a837005a5002b800000000000000000000000000000000000000000000000023fe491410a221140540200e8284aa37005a5002b800000000000000000000000000000000000000000000000023fe491410a221140440a00e8284a837015a5002b800000000000000000000000000000000000000000000000023fe091410a221140540a00e8284a837015a5002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7491410a221140540a00e8284aa37415a5002b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491410a221140540a00e8284aa374158500ab88"⟩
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
end Thomson18.Deletion.Images.Fall.S088.C047
