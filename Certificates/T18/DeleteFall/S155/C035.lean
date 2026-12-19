import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 318672 through 318687 of forest segment 155 (5 roots,
walk cost 423). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S155.C035
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "16163942224a831daf8022308c8e2be2d520c74ac0c80aaf0384954302120100540a8aa00e9e00ad023500174018930e2a72da5410e00bc506804b4c54c81caf419c1192e34214954302120100540a8aa00e9e00a502350017500000000000000000000000000000000000000000000000023fe4954302120100540a8aa00e9e00a502350015500000000000000000000000000000000000000000000000017fe4954302120100540a8aa00e9e002d02350017500000000000000000000000000000000000000000000000023fe4954302120100540a8aa00e9e002502350017500000000000000000000000000000000000000000000000017fe4954302120100540a8aa00e9c002d02352017500000000000000000000000000000000000000000000000023fe4954302120100540a88a00e9e00ad02350017400000000000000000000000000000000000000000000000023fe4954302100100540a8aa00e9e00ad02350017400000000000000000000000000000000000000000000000023fe4954302100100540a8aa00e9e00a502350017500000000000000000000000000000000000000000000000023fe4954300120100540a8aa00e9e00ad023500174008e0196a60da22a42f440f1008904adac30c2e3c5482bf8ac9a4954300120100540a8aa00e9e002d0235001750"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "84954702120100540a8aa00e9e00ad2235201550"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64954702120100540a8aa00e9e00ad0235201750"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "74954702120100540a8aa00edea0a5005210174874954702120100540a8aa00edea0a5005250154874954702120100540a8aa00e9c00ad0275201750"⟩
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
end Thomson18.Deletion.Images.Fall.S155.C035
