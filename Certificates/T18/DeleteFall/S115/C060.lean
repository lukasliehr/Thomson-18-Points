import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 236526 through 236545 of forest segment 115 (11 roots,
walk cost 1082). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S115.C060
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "13fe69dc10a020140540a00e2a84aa0d8002f8034100000000000000000000000000000000000000000000000013fe69dc10a020140540a00e2a84aa0d8002b8034181ae3916f4c1111b0061142a42990899a05a5e4138e30964e44269dc10a020140540a00e2a84aa0d8002b802418000000000000000000000000000000000000000000000001ffe69dc10a020140540a00e2a84aa0c8002b803418000000000000000000000000000000000000000000000001ffe69dc10a020140540a00e2a84a80d8002f80341010e21d51641af1a4450182b629104ac0d345c223ce508e4e44269dc10a020040540a00e2a84aa0d8002f803410"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869dc10a020140540a00ea884aa0dd002a401790769dc10a020140540a00ea884aa0dc002a401f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869dc10a020140540a00ea084aa0da00aa402f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "869dc10a020140540a00eaa84aa0da800b902818869dc10a020140540a00ea084aa0dc00aa401f90869dc10a020140540a00ea084aa0de00aa400f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "869dc10a020140540a00eaa84aa0da8029100b88769dc10a020140540a00eaa84aa0d8002b803518"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869dc10a020140540a00eaa84aa0da000f902818"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "869dc10a020140540a00eaa84aa0da002f802418"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "669dc10a020140540a00eaa84aa0d8002f803418"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S115.C060
