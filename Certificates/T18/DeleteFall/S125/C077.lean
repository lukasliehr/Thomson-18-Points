import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 257753 through 257773 of forest segment 125 (10 roots,
walk cost 1566). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S125.C077
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "8a5990008ca96c5d061de23102538df04344e4c5405b1e898e695c10a021140500a00eaa84aa0d2002e0003880000000000000000000000000000000000000000000000023fe695c10a021140500a00eaa84aa0d0002e100388110481870b44e1bc9151566240c8534237c580114e95bb31811695c10a020140540a00f8a84aa09a01a0102f801c41a1716c12f1282501ccc62911581a64b841241e728ca2410695c10a020140540a00eaa84aa09a01a0102f801c41a1716c12f1282501ccc62911581a64b841241e728d53010695c10a020140540a00daa84aa09a01a0102f8004f7194008ce96a190895641920f3942d4192e101515b168853695c10a020140540a00caa84aa09a01a0102f801001c4cf8392750961230ad72d8a008a74c50d08de624121c4a695c10a020040540a00eaa84aa09a01a0102f800000000000000000000000000000000000000000000000023fe695c102020140500a00f8a84aa09d01a010178000d321441944b0b0f1741e9208238190d038af531693c63cd3d695c102020140500a00eaa84aa09d01a01017801a21a5717410c21ca1028cf6280b8a1a2724c129df020e9d440695410a020140540a00f8a84aa09a01a0102f8011078ca71192e5349158181241e8304674c58a695cb00bbb478495c10a020140540a00f8a84aa09a01a0102f80161025b05448c19506138ef530026a22b71424324e383fc6879495c10a020140540a00daa84aa09a01a0102f801107988208ce9729ab895801c1e7284864452e1354c5816a06c295c10a020140540a00eaa84aa09a01a0102f800000000000000000000000000000000000000000000000023fe295c102020140540a00eaa84aa09d01a0101780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c10a021140540a00fa084aa0d700aa400790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695c10a021140540a00faa84aa0d2002b802518"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6695c10a021140540a00faa84aa0d2002e100788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "8695c10a020140540a00faa84aa05c0190101f908695c10a020140540a00faa84aa05a8190102b908695c10a021140540a00faa84aa0d6000f800c18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6695c10a020140540a00faa84aa09d01a0101790"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8695c10a020140540a00faa84aa09f01a0100790"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7695c10a020140540a00faa84aa09a01a0102f90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "8695c10a020140540a00faa84aa09a81a0102b90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S125.C077
