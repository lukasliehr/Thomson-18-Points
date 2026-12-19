import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205970 through 205984 of forest segment 100 (11 roots,
walk cost 870). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C221
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1c641551641af3a4231100b629114ac0d33cf070883287a681269dc50a020140500a00e8a90820da0055202f80000000000000000000000000000000000000000000000001ffe69dc50a020140500a00e8a90820ca0055202b900000000000000000000000000000000000000000000000013fe69dc50a020140500a00e8290820da0055202f800000000000000000000000000000000000000000000000017fe69dc50a020140500a00e0a94820da0055202f80186129d05c4ed0a0a30248f5300d4456e119302848f38c8443069dc50a020140500a00e0a90820da0055202f80000000000000000000000000000000000000000000000001ffe69dc50a020140500200e8a90820da0055202f800cf6a407405c58114c88d6219e097902572d91418405375f82269dc50a020040500a00e8a90820da0055202f800000000000000000000000000000000000000000000000017fe29dc50a020140500a00e8a94a20da0015202f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "869dc50a020140500a00e8a94a20da8015202b90869dc50a020140500a00e8a94a20dac015202a90869dc50a020140500a00e8a94aa09a81a0102b90869dc50a020140500a00e8a94aa09e81a0100b90869dc50a020140500a00e8a94aa09a01a0102f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669dc50a020140500a00e8a94a20da0015202f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "869dc50a020140500a00e8a94a20dd0015201790769dc50a020140500a00e8a94a20dc0015201f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "869dc50a020140500a00e8a94820da8055202b90869dc50a020140500a00e8a94820dac055202a90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "669dc50a020140500a00e8a94820da0055202f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C221
