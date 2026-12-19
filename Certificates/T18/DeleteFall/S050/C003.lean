import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103054 through 103074 of forest segment 50 (10 roots,
walk cost 1641). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C003
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨20,hex% "1ffe59581120201005208c0a854955320455500aa80000000000000000000000000000000000000000000000001ffe59581120201005208c0a854855320555500aa800000000000000000000000000000000000000000000000023fe5918112020108520ac02854955320415504aa000000000000000000000000000000000000000000000000023fe59181120201085208c0a854955320415504aa000678a901715a26020f4ac867948b49c4e1b60050628618169ae5918112020108500ac0a854955320415504aa001095b0061346e23d5039621090c8539e58446c11d2b035c4c815118312120108500ac0a854955320445505a100000000000000000000000000000000000000000000000001bfe5118312120108500a40a8549553204da1045500000000000000000000000000000000000000000000000001bfe5118312120108500a40a8549553204ca10455080000000000000000000000000000000000000000000000023fe5118312120108500a40a8549553204ca10055080000000000000000000000000000000000000000000000023fe5118312120108500a40a8549553204ca00055080000000000000000000000000000000000000000000000023fe5118312120108500a4088549553204ca100550808573c4d0c4101ad0a61d26521cf60cc409440844ed5a5e199851183121201085008c0a8549553204ca10455000000000000000000000000000000000000000000000000023fe51183121201085008c0a0549553204ca10455000000000000000000000000000000000000000000000000023fe51183021201085008c0a8549553204ca10455001023308b4c46f0382d814ea50d06239805c42f1353029d9b0605118112120108520ac0a854955320405505a8080000000000000000000000000000000000000000000000023fe5118112120108420ac0a854955320405504a9080678a961315026020f4b48e7948011dae1a60b5062861be69c24918112020108520ac0a854955320415504aa000000000000000000000000000000000000000000000000023fe4118112120108520ac0a854955320405505a8080000000000000000000000000000000000000000000000023fe1118312120108500ac0a8549553204ca10455000000000000000000000000000000000000000000000000023fe1118312120108500ac0a8549553204ca1005508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "75118312120108500ac0a8549553205da1045508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "75118112120108500ac0a854955320592d04f408"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "85118112120108500ac0a85495532059ad04d408"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "85118112120108500ac0a85495532059a904d508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "75118312120108520ac0a854955320545505a108"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "75118112120108520ac0a854955320545505a908"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "85118112120108520ac0a854955320555505a808"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "45918112020108520ac0a854955320555505aa00"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "85958112020100520ac0a854955320555501aa80"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "85118312120108520ac0a85495532054d501a108"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S050.C003
