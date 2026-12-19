import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 207016 through 207021 of forest segment 101 (2 roots,
walk cost 134). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C030
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1ffe6890502021140520a00e8a98aa241c55400aa10000000000000000000000000000000000000000000000001ffe6190502021140520a00e8a98aa281c55400aa101103946b629a9709e1880c41c0a74ad8a445e1701a620b144224990502021140520a00e8a8caa2c1c55400aa000085259122dcd38cc28142f60c094354f740e512cc40c44a08c4990502021140520a00e8a8caa241c55400aa100085259122dcd38cc28142f60c094354f740e512cc40c4759ab4990502021140520200e8a8caa241c55400aa10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8699450a020140500a00e8a9caa2d0c115102a9086990502021140520a00e8a9caa2c1c55400aa10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C030
