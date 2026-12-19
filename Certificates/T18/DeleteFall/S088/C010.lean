import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 180652 through 180684 of forest segment 88 (10 roots,
walk cost 1067). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S088.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "929dec22e2a40cc28382d48da20314881dc57acc40c52319e491450a221140560a00a8280a8270948180aa880b06b00f20d2238511329cb241817b802494e38ad483363a08a491450a221140540200e8280aa27095a4002f800000000000000000000000000000000000000000000000023fe491450a221140540200e8280aa27095a40027800a94401120d42785c66acec638e51804983c248ad48334585c2491450a221140540200e8280aa27085a4002f800000000000000000000000000000000000000000000000023fe491450a221140540200e8280aa27085a40027800000000000000000000000000000000000000000000000023fe491450a221140540200e8280aa27085840027880000000000000000000000000000000000000000000000023fe491450a221140540200e8280aa25095a4002f800000000000000000000000000000000000000000000000023fe491450a221140440200e8280aa27085a4002f8008d2a8d10a18703c501a5cb610c18240e1290d7c46559eec5bd491450a201140540200e8280aa27095a4002f800a94401120d42785c66acec638e51804983c248ad48334f3e82491450a201140540200e8280aa27085a4002f800000000000000000000000000000000000000000000000023fe491450a201140540200e8280aa25095a4002f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8491450a221140560a00e8280aa37095a1802a888491450a221140560a40e8280aa27005aa82613084910508221140560a40e8280aa37095aa85502084914502220140540a40e8280aa37095aa815580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8491450a221140560a00e8280aa370958180aa88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "1491450a221140540a00e8280aa37095ac000f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "1491450a221140540a00e8280aa37095a4002f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "8491450a221140540a00e8280aa37095a5802a888491450a221140540a00e8280aa370958500ab888491450a221140540a00e8280aa37095a5002b88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S088.C010
