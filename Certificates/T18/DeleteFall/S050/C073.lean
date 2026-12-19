import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103634 through 103652 of forest segment 50 (7 roots,
walk cost 1217). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C073
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "23fe7158112020100520a80a8549542aa812a8402a00867020778e22605a55212b4b56f29c030899024548338aecb87158112020100520a80a0541542aa81aa8602a00000000000000000000000000000000000000000000000023fe7158112020100520a80a0541542aa812a8602a00000000000000000000000000000000000000000000000023fe71581120201005208c0a8549542aa80aa8402a018d48d0a580c23ba250920f284068456c7b4e9209c81aac668371581120201005208c0a0541542aa80aa8602a014802daf340b1224613b04e42980689d13406b49ca123dbc4227058112020100520ac0a85490526a81aa80aa200e11914983628619c512de04ac2551c4d62226239e38011c59e7058112020100520ac0285490526a81aa80aa2016051dc1499e5812231358829d2d1062f581ca418836417e4817058112020100520a40a854d0526a81aa80aa200000000000000000000000000000000000000000000000023fe7058112020100520a40a854d0126a81aa80aa2008231628725a3601613c14f6880b49ca15306f7451021a2c0eb70581120201005208c0a85490526a81aa80aa2020d13c8603071539270ad05445c6828472848c0352f1ac9d18a3158112020100520ac0a8549542aa80aa8602200000000000000000000000000000000000000000000000023fe3158112020100520ac0a8549542aa80aa8202a00000000000000000000000000000000000000000000000023fe3158112020100520ac0a8541542aa81aa0402a00000000000000000000000000000000000000000000000023fe3158112020100520ac028541542aa80aa8602a02280b06733c0e12daa49490881482b8c41c18b105a77a54b9a93158112020100520a80a8549542aa81aa8402a0082696066062078dc83a92b4b4e57ac020906c744d0521cd5863058112020100520ac0a85490526a81aa80aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118112120108520ac0a854d5526a01a9008518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "87158112020100520ac0a854d552ea01aa81051087118112020108520ac0a854d052ea81aa10aa20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "47158112020100520ac0a8549542ea81aa8602a0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "77158112020100520ac0a854d052ea81aa80aa20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "87158112020100520ac0a854d5526a01aa818510"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "77158312020100520ac0a8549542ea812a8602a0"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S050.C073
