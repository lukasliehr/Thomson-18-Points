import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 362982 through 363068 of forest segment 177 (22 roots,
walk cost 1149). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S177.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "13fe6954102128148000e01e850d5432821a80057000000000000000000000000000000000000000000000000023fe6918112128148420e01e8519100d4045500a82004389587405a0711ea4ae06784a74b4441ad8071a1152051918691411a029140420e01e85055432800a80189080000000000000000000000000000000000000000000000023fe691411a028140420e01e85195032800a8018b080000000000000000000000000000000000000000000000023fe691411a028140420e01e85055432800a8018b081036858a49604881c2798eb3a4657b40c5c42252204718834ce691410a028140420e01e850d5432820aa018108000000000000000000000000000000000000000000000001bfe690c112128148420e01e8519542540055014108000000000000000000000000000000000000000000000001ffe6908112128140400e01e8519542d405430055081e91858a81624681c2418eb4ae253b40c80c22521e471b448384918112128148400a01e850d542d405430055081e2311518240e6a0670b0ab62e283880d5188f0b8b01a43fc8e4918112128148000e01e850d542d4054300550816579d202046654191721a2219e309627689c882d20530f04874918112128140400e01e850d542d40543005508000000000000000000000000000000000000000000000001bfe4918112128140000e01e850d542d4054a005708"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "86954102128148400e01e851d5432821a80157008695410a029140400e01e851d5432820a8018f08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "7695410a029140420e01e851d5432820ab0181088695410a029140400e01e851d5432820aa0187087695410a029140420e01e851d5432820aa018308"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695410a029140400e01e851d5432820ab018508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "5695410a029140420e01e851d0432821ab00aa20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨7,hex% "8611c112128140400e01e851d542d40540115f006611c112128148420e01e851d542d405401155008695411a029140420e01e851d0432801ab00aa207695411a029140400e01e851d5432800ab0185087695411a029140420e01e851d5432800a8018b088691411a029140420e01e851d1432805ab00a8208695410a029140400e01e851d0432821af00aa20"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "86918112128148420e01e851d542d4055100150816918112128148420e01e851d142d4055500a82086918112028148420e01e851d542d40555010a10"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "76918112128148420e01e851d042d4055500aa20"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "66918112128140400e01e851d542d4054b00550886918112128140400e01e851d542d4054a00570886918112128148400e01e851d542d40543005508"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7691c112128148420e01e851d542d40055014108"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S177.C008
