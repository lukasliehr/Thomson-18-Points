import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 154174 through 154210 of forest segment 75 (11 roots,
walk cost 916). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C087
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "13fe41d0702120148540a00d70145426a801781504816f490ec1354e89601301033960853229785a33380b20b2bc0741d0702120140540a00d70145426a814a40578010281547685c07912b1b2260bce95888d2c58071870521cf86b41d0702120140540a00d60145426a814a40578020c40cd14ade4701a1288ea645272c1405bc2d1a1c2219cf86b41d0702120140440a00d70145426a814a40578002b1b1463945103c888392d40cc203a0d0916c515e989f5743841d0702120140140a00d70145426a814a40578006e0c1a92200f144e562cca3391068c40628a122e277a75743841d0602120140540a00d70145426a814a405780110196271192f5116d701816c103204a74c58a719eb00b0f4eb4154702120140540a00d701454368805c0007880000000000000000000000000000000000000000000000023fe4154702120140500a00d701454368805c000788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "641d4702120140540a00d70145436a815e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "741d0702120140540a00d70145436a814a405788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "841d4702120148540a00d70145436a8007815608"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "741d0702120148540a00d70145436a8017815248"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "841d4702120148540a00d7014542680157829510841d4702120148540a00d70145426a0157828510841d4702120148540a00d70145422a0157868510841d470a120148540a00d70145436a8112801588841d470a120148540a00d7014542680117829510"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "741d4702120148540a00d70145436a8152801588"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "841d0702120148540a00d70145422a0157c68510"⟩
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
end Thomson18.Deletion.Images.Fall.S075.C087
