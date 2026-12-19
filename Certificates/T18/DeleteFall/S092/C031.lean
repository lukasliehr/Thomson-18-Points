import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 188533 through 188533 of forest segment 92 (1 roots,
walk cost 97). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S092.C031
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "690b110236265156201dcf4b001538a78344832e2478ed548b495450a220140540a00e8289a0015419510b5200000000000000000000000000000000000000000000000017fe495450a220140540a00e8289a0015409590b52003062c4f28e204a8c43b50e4c18013dc6384655914d8a1705c4495450a220140540a00e8289a0015409510b5201481bc24481c269e2b61a05285c938c915c0c2031e86ab6e4a3495450a220140500a00e8289a00154195129520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495450a220140540a00e8289a0055419592b520"⟩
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
end Thomson18.Deletion.Images.Fall.S092.C031
