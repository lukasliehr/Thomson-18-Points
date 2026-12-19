import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 271660 through 272343 of forest segment 132 (23 roots,
walk cost 995). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S132.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "8a3390008ca95c18f89da21988e094f04344f4c5405b1dfc10695430a020150540a00caa8d00a2a813c000f800c51422d3b02b0286923d0e6b840629062057180caf49d84807695430a020150540a00caa0d00a2a813c000f880902b4e008d2853d6e899821c0c4704a74a1a27c5405b10b062695430a020150540200caa8d00a2a813c000f8014361d0f83969208a1034d102d8a13d31435c129e0620ddc030695430a020150540200caa0d00a2a813c000f88205520f17b56c218610244e645605212f139a681ca120db6860695410a020150540a00caa8d00a2a813c000f80205520f17b56c218610244e645605212f139a681ca120d34539695410a020150540200caa8d00a2a813c000f800cc72481381a58adea80d0238caf4c0c4705714344062871918691410a021150540200caa8d00a2a81ac000f800000000000000000000000000000000000000000000000023fe691410a021150540200caa0d00a2a81ac000f800ac8204d79a215814321d2e4bd60640e50b84a88c8d418e00226154302120150540a00caa8d00a2a8017815808000000000000000000000000000000000000000000000001ffe4954302122150140a00c2a8d00b2a115e000780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "7695410a021150540a00caa8d00b2a81a4002f888695410a021150540a00caa8d00b2a81a5002b8886954302022150540a00caa8d00b2a017c000f888695430a022150540a00caa8d00b2a013c000f8884954302122150540a00caa8d00b2a115e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "7695430a021150540a00caa8d00b2a812c000f887695430a020150540a00caa8d00b2a802f8134088695410a020150540a00caa8d00b2a81b8001f887695410a020150540a00caa8d00b2a81b4002f886695410a021150540a00caa8d00b2a81ac000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6695430a020150540a00caa8d00b2a813c000f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "8695430a120150540a00caa8d00b2a811e00078876954302120150540a00caa8d00b2a801f8158087695430a120150540a00caa8d00b2a800f811c0876954302020150540a00caa8d00b2a8178001f887695430a020150540a00caa8d00b2a8138001f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨7,hex% "74954312122150540a00caa89a0908300f815c088495431a022150540a00caa89a0908313c000f888495411a023150540a00caa89a090831ac000f888491411a023150540a00caa89a090835a4002f888491411a023150540a00caa89a090835a8010f888491411a123150540a00caa89a090835a8010f8076954302120150540a00caa8d00b2a815a001788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 23 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S132.C018
