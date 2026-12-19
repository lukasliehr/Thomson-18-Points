import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 293675 through 293675 of forest segment 143 (1 roots,
walk cost 94). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S143.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "12a889a6386056396f190087a48669cb08816c4086e5066fc164914312122150140a00d3a0b400ac025a401f8016a8bd03602042b827488cd7a5c602e301b4813a1822a9d38894914312122150140a00d3a0b400ac025a001f801818a1601aa047b52e394c27a4e4345aa2b86112160832d58914914312122150140a00d3a0b400ac024a401f8014589d20589e121a0e40dac795240817168dc681c4a432b40904914312122150140a00d3a0b400ac021a401f8012a8b046386052340e5bc687a444338708816c41c2d516308894914312122150140a00d3a0b400ac005a401f800a483da31322909d68329c04bdc16a8a2410c38c18b382c44914914312122150140a00d380b400ac025a401f8012a8b046386052340e5bc687a444338708816c41c2d517895a14914312122150140a00d380b400ac005a401f8012a8bda63860563962190087a5c669cb08816c40864506a18934914312122150140a00d2a0b400ac025a401f8012a8bda63860563962190087a5c669cb08816c40864507f7dc44914312122150140a00d2a0b400ac024a401f8012a88c46385e52320d5b80879522218708816c41dcd50474da74914312122150140a00d2a0b400ac005a401f8008553d874262b8384d0046649dc62350f52d808442510ca688b4914310122150140a00d3a0b400ac025a401f8016a8bd03602042b827488cd7a5c602e301b4813a1822aa825a14914310122150140a00d3a0b400ac025a001f8012a8b046386052340e5bc687a444338708816c41c2d517885a14914310122150140a00d3a0b400ac005a401f800a40bda312e2981d8e3290049dc469542404c38c18b7829f9b64914310122150140a00d380b400ac025a401f800a40bda312e2981d8e3290049dc469542404c38c18b78110a7b4914310122150140a00d380b400ac005a401f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64914312122150540a00d3a0b400ac025a401f90"⟩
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
end Thomson18.Deletion.Images.Fall.S143.C014
