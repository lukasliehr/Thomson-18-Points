import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 376110 through 376393 of forest segment 183 (24 roots,
walk cost 845). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S183.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1bfe69d4302028140400e01f81155401f81700450401913a481308a86ba0a78d60814663c424721eb4b44a6021948069d4302028140400e01f81055401f81700450400ca8202d8b98f5a4a3208075bd0a624f03381128c826855a81a69d4302028140400e01f80055401f81700454400c86a8b08bd8e3a4231100b5b1487a40e340f168883287e741969d4302028140400e01f80055401781701454400020b2041954679dc84c5ab134e50b809190c8531707c55d01a691410a021140420a01f951d500540181100b98000000000000000000000000000000000000000000000001bfe68d4302028140400e01f81155401f81700450400000000000000000000000000000000000000000000000023fe68d4302028140400e01f81055401f8170045040000000000000000000000000000000000000000000000001ffe681410a0281404206017951d04255811580aa20100291891056651dcf1c5b0100850b527644c87b86b5413a88a681410a028100420601f951d04255811580aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4302028140400e01f81155401f8170145440"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d420a028140400a01f95151409e81a8200b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "8691410a028140420601f951d142d580a82115807691410a128140400e01f951d042d4011f00aa20869d430a128140400e01f81155400f8118145440769d430a028140400e01f81155409d0454401710769d430a028140400601f95150409d801590aa20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨10,hex% "8695410a128140400e01f951d040d4011f00aa208695410a028140400e01f951d040d4011f10aa208695410a029140400a01f951d540d4010d100b887695410a028140400e01f951d54054008b1195088695410a028140400e01f951d54054018a1117088691410a028140400e01f951d042ca80aa20ab108691410a028140400e01f951d142ca80a820ab107691410a029140420a01f951d542c0800b90a8188691410a028140420601f951d542c1811580aa108691410a028140420601f951d042d5811580aa20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8695410a029140400a01f951d540540185100b987695410a029140420a01f951d540540181100b98"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "8695410a028140400601f951d5405581811115887695410a028140400a01f951d540540195100b98"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "8695410a028140400e01f951d440558195102a207695410a029140400e01f951c14055818514a8207695410a029140400a01f951d540548185100b90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 24 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S183.C002
