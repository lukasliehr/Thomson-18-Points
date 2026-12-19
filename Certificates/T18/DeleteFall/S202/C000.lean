import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 413841 through 414840 of forest segment 202 (27 roots,
walk cost 1651). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S202.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "1c53a58b8bda83082302890581514b582721e78048628c8b02a69d4302020150400f80201e55003e0054c00f10168894625112c835e6704e079ca33222b4c024729ac103e106469d4302020150000f80201e55403e0054c00f10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7695410a020140400f95201fd540540194100f18769d430a020110400f95201f404955013c000f08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8699010a021150420f95201e5542540550050b10869d4702020150400f81201e4540bc0454801f107695410a020140400f95201fd040da00aa202f10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7699410a021150420f81201e5142d580a824548076990102120158420f91201e5542d40555005480"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d410a020150400f95201e5540d4000f111418"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869d420a020150400f95201e514017813411a820"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d430a020150400f95201e5540078134102818"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "669d4302020150400f80201e5540be0454c00f10"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨5,hex% "8691010a221150420f95201e15034415ab0550008695410a020150400f95201ed5405580851194088695410a020150400f95201ed5405580811195088695410a020150400f95201ed54054008b119508769d4302120150400f81201e554007815c145480"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨9,hex% "7695410a220150400b95201ad5005581951007507695410a220150400f95201ed5005580951190088695410a221150420f81201ed50055818114548086954102221150420f95201ed50055818111540086910102320158420f91201ed502d405550054808695410a221150400f95201e95030410ab0185088699410a221150420f81201e5502c1845480aa1086990102320158420f81201e5502d405550454808691410a220150400f95201e15034415b4002f08"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "769d4702220150400f81201e2f002a0444901f20"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "761c4302028140500f9517035540950152101708"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 27 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S202.C000
