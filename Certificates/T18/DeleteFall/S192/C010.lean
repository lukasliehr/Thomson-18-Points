import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 393636 through 393656 of forest segment 192 (6 roots,
walk cost 873). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S192.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "2112bc4a3382d0306b22127845ca4188c0880b78cad49e19804615c30a029140500d702951c0001780aa2480281f05b8286349102849198e54422e52de6230220246569cfd00d615c30a029140500d702950c0401780aa2480280000000000000000000000000000000000000000000000023fe615c302128140500d70285155400380581014180000000000000000000000000000000000000000000000017fe615c10a029140500d7029519540d0002b0025180000000000000000000000000000000000000000000000017fe615c00a029140500d7029519540d2002b0021180000000000000000000000000000000000000000000000017fe615c00a02914050057029519540d2002b0025180000000000000000000000000000000000000000000000017fe615c00a029100500d7029519540d2002b0021180203a151290c358a0d63dc96144120ced039e95a9068c1fad49615c00a02910050057029519540d2002b002518000000000000000000000000000000000000000000000001bfe6154302128140500d702951c04007815c14aa202112bc4a3382d0306b22127845ca4188c0880b78cad49c64819215c30a029140500d702951c0001780aa248028"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6615c10a029140500d702951d540d2002b002518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7615c30a029140500d702951c04097848220aa086615c30a029140500d702951c0409780aa248028"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7615c302128140500d702951d54007801c115808"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7615c302128140500d702951d540078158101418"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7615c302128140500d702951c04007815c14aa20"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S192.C010
