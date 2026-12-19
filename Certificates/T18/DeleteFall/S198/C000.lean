import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 405531 through 406600 of forest segment 198 (23 roots,
walk cost 764). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S198.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8491411a029158520e8508809c092835aa022a408490411a029158520e8508a81c092835aa05c0208495c11a028150500e8508a89c092031b0003f0874954312128150500e8500a89c00af82526020687495411a029150520e8500a89c08d582024250688495411a028150500e8500a89c08d50117125260"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8491411a029158520e8508a89c0928358200aa087491411a029158520e8508a89c012835aa002070"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495411a028150500e8508a89c092831aa011708"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8495411a029158520e8508a89c012821aa006070"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6495411a029150520e8508a89c092830ab018108"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨9,hex% "84954712128150500e8508a89a00a502b02057108495431a128150500e8508a89a008f823060a0287495411a028150500e8508a89c00dc0270601f108495411a028150500e8508a8de089c01a0101f108490411a029158520e8508a84e0ad505c000e0288495c312128150500e8508a8dc08a500171050187495c212028150500e850828d808bd01a86017108495c212028150500e850828d808b501a86057108491c112028158500e8508a8dc0ad50117015008"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "8695c312128150500e8502a8504b40101f0158088691410a029150520e8502a8504b40165085ab008695c312028150500e8502a8104b411178001f08"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 23 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S198.C000
