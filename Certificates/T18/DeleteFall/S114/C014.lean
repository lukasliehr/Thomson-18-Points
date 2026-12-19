import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 234876 through 234902 of forest segment 114 (9 roots,
walk cost 954). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S114.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d410a021140560a40eaa80aa32090a8018a88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d410a021140540a00eaa80aa32091a8010f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "869d4102120148540a00eaa80aa32091a8015780869d410a120140540a00eaa80aa32091a8011f80869d410a020140540a00eaa80aa32091a8011f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d410a021140540a00eaa80aa32090aa018788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d410a021140540a00eaa80aa32091aa010788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d410a020140540a00eaa80aa32091aa011788"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "869d410a020148540a00eaa80aa32091aa011780"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S114.C014
