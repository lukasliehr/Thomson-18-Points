import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 197340 through 197467 of forest segment 96 (16 roots,
walk cost 1382). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S096.C049
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "17fe4954112222140560a00e8289c00d541550078201485c08208cc963e2e395a02b8c409df1440691354c58296074491011a023140560a40e8089d010825a8805870"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84954112222140540a40e828df00d5414180550884954112222140540a40e8289d00d54155825820"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74954112222140560a40e828cb00d5415504a820"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74954112222140560a40e8289c00d54155027820"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "84954312322148540a40e8289c00aac27800602884954112222140560a00e828cb00d5c15504a8208495411a223140560a40e8289c00d54278006028"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7491411a023140560a40e8289c010825aa807870"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨7,hex% "84910112022140560a40e828df0ad5455401050884954312122148540a40e8289c0108215580787084954312122148540a40e8288b0908315584a8208495411a023140560a40e8289d010821aa8058708495411a023140560a40e8289c010821aa8078708495411a023140560a40e8288b090831aa84a8206491411a023140560a40e8289d010825aa805870"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "74910112023140560a40e828cb0ad5455404a820"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 16 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S096.C049
