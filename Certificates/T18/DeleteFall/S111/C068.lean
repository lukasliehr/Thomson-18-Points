import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228845 through 228863 of forest segment 111 (7 roots,
walk cost 1044). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C068
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe699410a020140500a00eaa9ca22d8003e000788000000000000000000000000000000000000000000000001bfe699410a020140500a00eaa9ca22d8002e100788000000000000000000000000000000000000000000000001bfe699410a020140500a00eaa8caa2c800b5102b800000000000000000000000000000000000000000000000017fe699410a020140500a00e8a8caa2c800b5102b801cd3916f4c1111b0061142a42991819a05a5e4138e309415cb8699410a020140500a00caa8ca22d8002e1007880000000000000000000000000000000000000000000000017fe689410a020140500a00eaa8caa2c800b5102b8004c6a8813016381de88a5c519ca17c12e110cb0351162a170a1689410a020140500a00e2a8caa2c800b5102b800683c029795c4682226196a2b96938c20641e25222469ad20c5689410a020140500a00caa98aa2ca000790aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7699410a020140500a00eaa9caa2d8003e100788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7699410a020140500a00eaa9caa2c800bc100f887699410a020140500a00eaa9caa2c800b5102b88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7699410a020140500a00eaa9caa2da0007802e18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7699410a020140500a00eaa9caa2ca000790aa187699410a020140500a00eaa9caa2ca000780ae18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6699410a020140500a00eaa9caa2da000f802c18"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S111.C068
