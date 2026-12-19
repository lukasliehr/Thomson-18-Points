import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 197087 through 197199 of forest segment 96 (10 roots,
walk cost 824). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S096.C034
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "13fe495011a023140560a00e8289c010c21aa80703018834423209475b60e495e071424344e91c10f12d8a680b5d90495011a023140560a00e8289c010c218a807030000000000000000000000000000000000000000000000001bfe491411a023140560a00e8289c010c21aa8078300000000000000000000000000000000000000000000000013fe491411a023140560a00e8289c010c21aa8068301ca3bccb2300d1451018525311d142990095ed02c67124ee985491411a023140560a00e8289c010c21aa80603018834423209475b60e495e071424344e91c10f12d8a680c5190491411a023140560a00e8289c010c218a8068300000000000000000000000000000000000000000000000017fe491410a023140560a00e8289c010c21aa8068300c229c8a88e00685c84b1eb5a4253880c191d17b55032293520491011a023140560a00e8289c010c21aa807030"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74954112022140560a40e8289f010c31aa815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495411a023140560a40e8288b010c31aa84a820"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495411a023140560a40e8289c010c21aa807830"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨6,hex% "84954312122148540a40e8289f010c314180550884954312122148540a40e8289c010c215580783074954312122148540a40e8288b010c315584a8208495411a023140560a00e8289c010c21ab80783084954112022140560a00e8289f010c31ab8155008495411a023140560a40e8289d010c21aa805830"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "84910112223140560a40e828cb02d5455404a820"⟩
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
end Thomson18.Deletion.Images.Fall.S096.C034
