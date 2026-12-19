import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 188862 through 188866 of forest segment 92 (2 roots,
walk cost 71). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S092.C074
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1035362721981589c07960968465724ef0458a12e064114688c495450a220140540a00e8289a80d682a4200b801ea180d021e2959582685c84b221194f04014d32de41390208c495450a220140500a00e8289a00da8295202b800000000000000000000000000000000000000000000000023fe495450a220140500a00e8289a00da8295002b8006a2a1d05be22230e14b4c04b14d119701b8a179e28203349c4495440a220140500a00e8289a00da82b5002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7495450a220140540a00e8289a00da82b5202b907495450a220140540a00e8289a80de82a5200b90"⟩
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
end Thomson18.Deletion.Images.Fall.S092.C074
