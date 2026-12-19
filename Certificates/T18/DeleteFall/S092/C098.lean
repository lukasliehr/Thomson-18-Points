import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 189159 through 189171 of forest segment 92 (4 roots,
walk cost 154). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S092.C098
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "1eb700d022221515a3624474b22f28e071280d32c8143bac5b6495470a200140540a00e8289a001e80b5200a9000223cd129c6862a0e68569615c419c260214d5bd3014614c8e495470a200140540a00e8289a001dc22500b428"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "6495470a220140540a00e8289e009e8235200b906495470a220140540a00e8289a009fc22500b4286495470a220140540a00e8289a009e82b5200b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8495470a220140540a00e8289c009e8275200b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S092.C098
