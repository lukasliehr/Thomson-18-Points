import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245248 through 245262 of forest segment 119 (5 roots,
walk cost 1132). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C184
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1bfe69c4302122140500a00eaa8ca8025414810559000b519e41a4500c4ae61da8321a408e0f5004e2b1693c5f2c6169c4302122140500a00eaa8ca80254148105580000000000000000000000000000000000000000000000001bfe69c4302120140540a00eaa8ca802541481055901e870cb18314d498413900b62e2f428093c066689c5204734b261d4302122140500a00eaa8ca808c0150100790000000000000000000000000000000000000000000000001bfe61d4302120140540a00eaa8ca808d0150101790000000000000000000000000000000000000000000000001bfe61d4302120140540a00eaa0ca808d01501017901e849891641aa70ce01142b62a274ac087c0ae134c30933157161d4302120140540a00eaa0ca808d0150100790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d4302122140540a00eaa8ca808f0150100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302122140540a00eaa8ca808d0150101790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d430a122140540a00eaa8ca808d0007901418"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d430a122140540a00eaa8ca808d0016100788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d4302122140540a00eaa8ca80254148105590"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C184
