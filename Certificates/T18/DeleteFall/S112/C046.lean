import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229651 through 229655 of forest segment 112 (5 roots,
walk cost 478). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C046
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1ac7054f440f132ca3208094298f8c0cd02d2728c827073f01169d4302020140500a00eaa8caa015c1601055081a713ca3401c18998a5a604385c98946412e066818f42b3948569d4302020140500a00eaa8caa015c1401055080ab609ed3c4d00a8092206e521a063e062096988c2e3947d02069d4302020140500a00eaa8caa015c1201055081c70b065311a0889e942a0b384b14b80220e0b629a67a22843469d4302020140500a00eaa84aa015c1601055081915810a1406f238a7684c9829061c5ec0348129d2b13a80c9769d4302020140500a00eaa84aa015c120105508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "769d4302020140500a00eaa9c82015c175105520769d4302020140500a00eaa9c02015c175145520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "769d4302020140500a00eaa9caa015c161105508869d4302020140500a00eaa9caa0148175100b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302020140500a00eaa9caa015c160105518"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C046
