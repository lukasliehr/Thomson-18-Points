import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 322704 through 322719 of forest segment 157 (10 roots,
walk cost 867). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S157.C025
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "187195af8b96832424128105818a6c52232207711e3286429514914112122100540a8aa00edc02d4011a4015400000000000000000000000000000000000000000000000017fe4914112122100540a8aa00edc02d4005a4015480000000000000000000000000000000000000000000000017fe4914112022100560a8aa00ede02d40155010a50000000000000000000000000000000000000000000000001bfe4914112022100560a8aa00ed602d40155010a50000000000000000000000000000000000000000000000001ffe4910512122100540a8aa00e9e02d405580007480000000000000000000000000000000000000000000000023fe4910512122100540a88a00e9e02d4055a0017400000000000000000000000000000000000000000000000023fe4910512122100540a88a00e9e02d4055800074814b7b462224a831d8e8062008de471611520c74adac103ecc4c4910512122100540a82a00e9e02d4055a0017400000000000000000000000000000000000000000000000023fe4910512122100140a82a00e9e02d4055a00174002b7b404114ea3258e8222308de471608309275300b8b77fc774910512102100540a8aa00e9e02d4055a0017400000000000000000000000000000000000000000000000023fe4910512102100540a8a200e9e02d4055a0017400000000000000000000000000000000000000000000000013fe4910112122100540a88a00ede02d4055a0017401003b1311406f238ad0acca62906238406c5e129d2b1c319c774910112022100560a8aa00ede02d40155010a50"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "64910512122100540a8aa00ede02d4055a00174884910512122100540a8aa00ede02d4055e00074884910512122100540a8aa00ede02d40558001f4884910512122100540a8aa00ede02d4055c000f4874910512022100560a8aa00ede02d40555010b508481451a023100560a8aa00e5e02d404c0310b50"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64914512122100540a8aa00ede02d40055014b48"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74914512022100560a8aa00ede02d40155010b50"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74914512122108540a8aa00ede02d40057414208"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "64914512122100540a8aa00ede02d4015a401548"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S157.C025
