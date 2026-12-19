import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 315398 through 315415 of forest segment 154 (9 roots,
walk cost 829). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "e6481b12b82f1406a42c8c6190a6804478e30584a74b9c1c01699450a120100540a8aa00e8aa2d40017411a08164808ad0b0111b92f51d0643c8662a23284406c0ee5a508008699450a120100540a8aa00e8aa2d400174112081ac381701c48e2bc283244a530c88c1a0111e33a5612b94c40c699450a120100540a88a00e8aa2d40017411a081496010f0c0511b88d598a74298623c7183402094e95ba2906e699450a120100540a88a00e8aa2d40017411a001cf2060b4c50d3b0c32880a53611419805a4e51bc827070904e699450a120100540a88a00e8aa2d400174118081c58048c034d13ad0a7892343c71530c4094e98340272f0904e699450a120100540a88a00e8aa2d4001741120814b4018e2c4901bc474982d520cc036111bc825a4e50ba2906e699450a120100540a88a00e8aa2d40017401a080e6411905b4ae0bc0912871030c85356223e304b8233969c84b699450a020100540a8aa00e8aa2d40015410a48"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "76994502120100540a8aa00ecaa2d4015a401548"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699450a120108540a8aa00ecaa2d40015411248"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7699450a120108540a8aa00ecaa2d400174112086699450a120100540a8aa00ecaa2d40015411a48"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7699450a120100540a8aa00ecaa2d40017411a08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "7699450a121100540a8aa00ecaa2d40007410e088699450a120100540a8aa00e8a82d4011f4605208699450a120108540a8aa00e8a82d401174605207699450a020108540a8aa00ecaa2d40117410a10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C002
