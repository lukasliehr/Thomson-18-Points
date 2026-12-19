import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 234911 through 234937 of forest segment 114 (3 roots,
walk cost 410). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S114.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1a61ad0e53e3061c81288094a14c89dcb034d0195e2204ec8ac69d0102020140560a40aaa80aa32010aa8155000000000000000000000000000000000000000000000000013fe69d0102020140460a40eaa80aa32010aa8155000000000000000000000000000000000000000000000000017fe699410a020140540a00e2a80aa32010aa8195800000000000000000000000000000000000000000000000013fe699410a020140540a00aaa80aa32090aa8195800000000000000000000000000000000000000000000000023fe699410a020140540a00aaa80aa22090aa8195800000000000000000000000000000000000000000000000023fe699410a020140440a00eaa80aa22090aa8195800000000000000000000000000000000000000000000000023fe699410a020140440a00e2a80aa32010aa81958020763823016247a1a9329624c4ee2bc2221a03521806af7dda86954102020140460a40eaa80aa32010aa8155000000000000000000000000000000000000000000000000017fe68d410a020140540a00e2a80aa32010aa81958002a3987148a007ad04731a5624e3088d0595ee011aa8a17b99f68d410a020140540a00a2a80aa32090aa8195800000000000000000000000000000000000000000000000023fe68d410a020140540a00a2a80aa32090aa8095800000000000000000000000000000000000000000000000023fe68d410a020140540a00a2a80aa32010aa8195800000000000000000000000000000000000000000000000023fe299410a020140540a00aaa80aa32090aa819580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d410a020140540a00eaa80aa32090aa819588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4102020140560a40eaa80aa32091aa815500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d410a021140540a00eaa80aa32091ad000b88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S114.C016
