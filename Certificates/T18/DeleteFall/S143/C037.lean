import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 294106 through 294107 of forest segment 143 (2 roots,
walk cost 133). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S143.C037
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "4b0bd83028c93c1b1415c4219c12b60a40ce9101917ac7a0874914112122150140a00d340b5008e80ba400b900000000000000000000000000000000000000000000000013fe4914112122150140a00d340b5002e80ba400b9002932e20110e5729af622036848728dc68092f4280b8b2be1944914112122150140a00d340b5002e80ba000b901074c563208ae3354c7860070468311a57c6074ad8a1015b4d24914112122150140a00d300b5008e80ba400b900000000000000000000000000000000000000000000000023fe4914112122150140a00d300b5002e80ba400b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84914112122150540a00d340b500afc23a00b04874914112122150540a00d340b500ae82ba400b90"⟩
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
end Thomson18.Deletion.Images.Fall.S143.C037
