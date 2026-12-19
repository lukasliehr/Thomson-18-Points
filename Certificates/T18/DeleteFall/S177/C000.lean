import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 362508 through 362530 of forest segment 177 (11 roots,
walk cost 525). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S177.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "23fe6194112128148000e01e8511542d4054010570002d629030104b3c4d02bdc93104183d0e034e51a9898af5f0636194112128140400e01e8511542d4054011570013179ca0188885396d8198180de6204a78a1c26a56a032b258c611c112128140400e01e8515502d405401117001c21a9908bda8324243940b5b1514b40e32067111f028786ca1419c112128140400e01e8515502d40540111700"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7695c312128140400e01e851554340101f0158088691c112128140400e01e85155434015a8015f00"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6619c112128148420e01e8515542d40540115500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "86998112128148420e01e8515542d4055401050876998112029140420e01e8515542540554050b108619c11a029148420e01e8515542540540110a187619c112128148400e01e8515542d40540115700"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "76998112028140420e01e8515542540555050b1076998112028148420e01e8515542540555050a1076998112128148420e01e8515542540555050810"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "76998112028148420e01e8515542d40555010a10"⟩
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
end Thomson18.Deletion.Images.Fall.S177.C000
