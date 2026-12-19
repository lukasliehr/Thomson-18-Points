import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 268841 through 268867 of forest segment 131 (7 roots,
walk cost 452). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S131.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "f0795a2185064b94c891601c1e6690253a6287096c503c4825495c31a022150540a00c2a098481e0130100f8009049dc008ca853d6d899821c0cd204a77a1c24c5405b078992495c31a020150540a00c2a098481e0130100f800000000000000000000000000000000000000000000000017fe495431a022150540a00c2a8d8081e0130100f800ac322240242a3add0689e3690251c0c8538ef8b0024ae31556495431a022150140a00c2a8d8081e0130100f8012112c907a903381a53399103162285ca8a4e32350f8183f188495431a022050540a00c2a8d8081e0130100f800ee6a8a2185064b20b79220094707988e3a6286896c502c8c38495431a020150540a00c2a8d8081e0130100f900ee6a8a2185064b20b79220094707988e3a6286896c501a94e2495431a020150540a00c2a8d8081e0130100f800000000000000000000000000000000000000000000000023fe495431a002150540a00c2a8d8081e0130100f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495c312022150540a00c2a8d848160174100f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "7495c31a023150540a00c2a8d84896000b9005188491c21a023150540a00c2a8d8489605a0400f907495c31a022150540a00c2a8d848960114100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495c31a023150540a00c2a8d84896000b800d18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6495c31a022150540a00c2a8d8481e0130100f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8495c312022150540a00c2a8d8481e8170100b90"⟩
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
end Thomson18.Deletion.Images.Fall.S131.C010
