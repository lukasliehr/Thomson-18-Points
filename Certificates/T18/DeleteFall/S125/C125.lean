import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 257982 through 258001 of forest segment 125 (9 roots,
walk cost 1477). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S125.C125
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe695c302020140540a00fa884aa09c0150100f90023111e7320a9029905b62e091a0114664298b4ba0f89c81c7d695c300020140540a00daa84aa01d01701017800000000000000000000000000000000000000000000000023fe695c202020140500a00fa204aa09e01a84007901e0434b08a5c438d8112cca5b2297144053ce16a0c32427689f695820a020140500a00fa204aa09e01a8400790090520c0185257adcc89da21c0e5090cf4b84d445605317f0436954302020140540a00fa884aa09c0150100f9012012daf8394819c860b0b102d8a689c98a0c4094ef1c1b18bf6954302020140540a00f2884aa09c0150100f90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c302020140540a00faa84aa01c0170101f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6695c302020140540a00faa84aa01d0170101790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695c302020140540a00faa84aa09e0150100f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7695c302020140540a00faa84aa09d01501017906695c302020140540a00faa84aa09c0150101f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695c20a020140540a00fa284aa09e01a8400f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "8695c30a020140540a00f8084aa09fc4a8040a488695c30a020140540a00f8084aa09fc4a8400a48"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7695c30a020140540a00f8284aa09e84a8400b90"⟩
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
end Thomson18.Deletion.Images.Fall.S125.C125
