import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 176110 through 176110 of forest segment 85 (1 roots,
walk cost 301). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C115
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "23fe499450a221140420a00e82912a2c0c45020aa800000000000000000000000000000000000000000000000023fe499450a221140420a00e82912a2c0845020aa90008111832ba2f3c0ca4ac2d4990a034441c0e55b98f0c6e75b3499450a221140420a00e82912a240c45020aa900000000000000000000000000000000000000000000000023fe499450a221140420a00e82912a240c45020aa800000000000000000000000000000000000000000000000023fe489450a221140520a00e82912a2c0c4d000aa800ac5a00a491c169a2778a03284693c1ec5b8868a80243531d50489450a221140520a00a82852a2c0c4d020aa8020c514c172de86c46411c093452b3c14f0204d710a3604e15c4489450a221140420a00e82912a2c0c4d020aa800000000000000000000000000000000000000000000000023fe489450a221140420a00e82912a2c0c4d000aa800000000000000000000000000000000000000000000000023fe489450a221140420a00e82912a2c084d020aa90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "5499450a221140520a00e82952a2c0c4d020aa90"⟩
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
end Thomson18.Deletion.Images.Fall.S085.C115
