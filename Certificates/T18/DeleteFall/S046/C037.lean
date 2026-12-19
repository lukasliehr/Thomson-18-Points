import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94349 through 94439 of forest segment 46 (18 roots,
walk cost 1407). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C037
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1e8890c038dc96c18a1156179a29394244416d139430330e83c7118112120108520a40a85551526a012900a4180000000000000000000000000000000000000000000000017fe7118112120108520a40a855515268002d00a4180000000000000000000000000000000000000000000000017fe3118112020108520a40a855d0126a00aa80ab100ec810651190d4ba2f0a9602bc86440223a62a639ab181f149a3118112020108520a40a855c0126a00aaa0ab100000000000000000000000000000000000000000000000023fe3118112020108520a40a855c0122a00aaa0ab100000000000000000000000000000000000000000000000023fe3118112020108520a40a855c0106a00aaa0ab100000000000000000000000000000000000000000000000023fe3018112020108520a40a855d0126a00aa80ab10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "87118112120108520a40a855d55268012d00b41877118112120108520a40a855d5526a012d00a41887118112120108520a40a855d5522a048411ad08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77118112020108520a40a855c0526a04aa21af10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77118112020108520a40a855c0527a04aa212f10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "87118112020108520a40a855c0527e04aa210f10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "77118112020108520a40a855c0527404aa215f10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "77118112020108520a40a855c0126a04aaa1af10"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "77118112020108520a40a855c0127a04aaa12f10"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "87118112020108520a40a855d0526a00aa21af1077118112020108520a40a855c0127404aaa15f1087118112020108520a40a855c0127e04aaa10f10"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "77118112020108520a40a855d0527a00aa212f10"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨3,hex% "87118112020108520a40a855d0527c00aa211f1087118112020108520a40a855d0527e00aa210f1087118112020108520a40a855d0527800aa213f10"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "87118112020108520a40a855d0527400aa215f10"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "67118112020108520a40a855d0126a00aaa1af10"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 18 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S046.C037
