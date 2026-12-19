import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 327763 through 327770 of forest segment 160 (5 roots,
walk cost 733). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S160.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1bfe5118312100148500a82a854d8126a01a8a1a510000000000000000000000000000000000000000000000001bfe5118312100148500a82a854d8126a01a8a1a5001016960478dc089d66129893b569784a2044c473143820c60695118312100148500a82a85498126a01a8a1a5001d068c2a3a4d12bc8b40182440d17848c50d69395c06885d84d5118312100148500a02a854d8126a01a881a5100000000000000000000000000000000000000000000000023fe5118312100148500a02a854d8126a01a881a500000000000000000000000000000000000000000000000001bfe1118312100148500a82a854d8126a01a8a1a5100a78a14358182819ed0a5c479ca12256d13a06881881a87647e1118312100148500a82a854d8126a01a8a1a50016f61c081a4902c4ce505a2322040be23531c53a560135c8c6b1118312100148500a82a854d8126a01a881a5100000000000000000000000000000000000000000000000023fe1118312100148500a82a854d8126a01a881a500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "75118312100148520a82a854d8126a81a8a1a11075118312120148520a8aa854dc1268012100b518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "75118312100148520a82a854d8126a01a8a1a510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "65118312120148520a8aa8549c022a8260a5a110"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "75118312120148520a8aa8549c026a8260a1a110"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S160.C007
