import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 212957 through 212965 of forest segment 103 (7 roots,
walk cost 190). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C091
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "1ffe699450a020140440a00e8a88aa2c80095102b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8699450a020140540a00e8a8caa2de0007800e188699450a020140540a00e8a8caa2c800bd100b887699450a020140540a00e8a8caa2c800b5102b887699450a020140540a00e8a8caa2c800b5902a888699450a020140540a00e8a8caa2c8009410af888699450a020140540a00e8a8caa2c8009510ab88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699450a020140540a00e8a8caa2da0007802e18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S103.C091
