import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 317238 through 317238 of forest segment 154 (1 roots,
walk cost 249). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C111
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe49d470a020100540a8aa00e9a00950295201750000000000000000000000000000000000000000000000001bfe49d450a020100540a8aa00e9a00950295201750000000000000000000000000000000000000000000000001bfe49d450a020100540a8aa00e9a0095029520155010a3bc60489c169a2b61604285c938c905c5e6101aa43011875495450a020100540a8aa00e9a0095029520175010a3bc60489c169a2b61604285c938c905c5e6101aa432624a4495450a020100540a8aa00e9a00950295201710121781cc3c51012c655188d521ed030c38a562204a783b1f186495450a020100540a8aa00e9a00950295201550"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d470a020100540a8aa00e9a009d0295201750"⟩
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
end Thomson18.Deletion.Images.Fall.S154.C111
