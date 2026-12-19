import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 97429 through 97443 of forest segment 47 (13 roots,
walk cost 1469). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S047.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe5118112020108520a40a855c850aa84aa14aa000612a62871da2601643414f6880b49ca17314379228819314275118112020108520a40a855c8122a81aa10aaa00000000000000000000000000000000000000000000000023fe5118112020108520a40a855c050aa84aa14aa000000000000000000000000000000000000000000000000017fe5118112020108520a40a8559810aa84aa10aaa0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "55118112120108520a40a855dc122a85a9102aa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "85118112120108520a40a8554952aa85a814e820"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "65118112120108520a40a8554852aa85a814ea20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "75118112120108520a40a855c852aa85a814aa20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "85118112120108520a40a855c812aa85a814aaa0"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "75118112120108520a40a855d812aa85a810aaa0"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "85118112120108520a40a855dc12aa85a8102aa0"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "85118112020108520a40a855c952aa85aa14a82075118112020108520a40a8554852aa85aa14ea2075118112020108520a40a8554952aa85aa14e820"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "75118112020108520a40a855c852aa85aa14aa20"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "75118112020108520a40a855d812aa85aa10aaa0"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "85118112020108520a40a855dc12aa85aa102aa0"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S047.C016
