import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214815 through 214815 of forest segment 104 (1 roots,
walk cost 109). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C205
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1a18950f4ad4e1306401e0678588899495b440710a780fd01a0499450a021140540200e8a89aa2c20087802a080000000000000000000000000000000000000000000000023fe499450a021140540200e8a89aa282008790aa000000000000000000000000000000000000000000000000023fe499440a021140540200e8a89aa2c2008780aa081a5090718312e3890a301eb62c288a804494e3839a6789cf5b5489450a021140540200e8a89aa2c2008780aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "4499450a021140540a00e8a8daa2c2008790aa08"⟩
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
end Thomson18.Deletion.Images.Fall.S104.C205
