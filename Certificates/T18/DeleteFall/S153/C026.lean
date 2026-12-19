import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 315189 through 315377 of forest segment 153 (36 roots,
walk cost 1388). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S153.C026
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "209605ed344ea42c441940e545a063cc881d2b110657078d07249d4302120100540a8a200ecaa150405a00174818b4062f6c0ca2a48219c0e6a9805c60833c49394647060ece549d4302120100540a8a200eca8150405a0017481ea0b50272623801652198749e2b704b05340220d0c79b07c5849d4302120100540a88a00eca8150415a001748000000000000000000000000000000000000000000000001bfe4950702120108540a8aa00e8aa35010174152080058b0c7705a82246a1416f7880b4b8243218d81ca3546b8c4e4950702120108540a8aa00e8aa3501015415208"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "74954702120108540a8aa00e8aa350915240154884954702120108540a8aa00e8aa350914240554874954702120108540a8aa00e8aa3509017415208"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨10,hex% "869d4302020100540a8aa00ecaa150417c000f48869d4302020100540a8aa00ecaa1504178001f48769d430a020100540a8aa00ecaa150413c000f48869d410a021100540a88200ecaa15041af402ac08699410a021108540a8aa00ecaa15045aa0107407699410a020108540a8aa00ecaa15045aa0117408699410a020108540a8aa40ecaa15045aa0115408699410a121100540a8aa00ecaa15045a8010f408699410a120100540a8aa00ecaa15045a8011f408699410a120108540a8aa00ecaa15045a8011740"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "869d4302120100540a8aa00ecaa150414a005748869d430a120100540a8aa00ecaa150411a001748869d4302120100540a8aa00ecaa150401f415808769d4302120100540a8aa00ecaa150400f415c08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4302120100540a8aa00ecaa150415a001748"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "869d4302120108540a88200ecaa1504157402ac0769d4302120108540a8aa00ecaa1504017415208869d4302120108540a8aa00ecaa1504007415608769d4302120100540a8aa00ecaa150415e000748"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨5,hex% "86990502121108540a8aa00ecaa2d4055401074076990502121100540a8aa00ecaa2d40554010f4076194502120108540a8aa00ecaa2d4054011574076194502120108540a8aa40ecaa2d40540115540869d4302120108540a8aa00ecaa1504152401548"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨5,hex% "86990502120108540a8aa00ecaa2d4055600074886990502120108540a8aa40ecaa2d4054040554886990502120108540a8aa40ecaa2d4055040154886990502020108560a8aa40ecaa2d40555010a1076990502120108540a8aa00ecaa2d40554010748"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "86990502120108540a8aa00ecaa2d4055240154876990502120108540a8aa00ecaa2d40552001748"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "66990502120108540a8aa00ecaa2d40542405548"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "76994502120108540a8aa00ecaa2d40055014348"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 36 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S153.C026
