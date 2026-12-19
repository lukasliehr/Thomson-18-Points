import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 181974 through 182068 of forest segment 88 (15 roots,
walk cost 1371). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S088.C064
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨26,hex% "496122f5386d020a70acd06818a43c4b818812b93119cd0c08495c30a220140540a00e8284aa274000f8134080496122f5386d020a70acd06818a43c4b818812b93119da3c33495c30a220140540a00e8284aa274000f80340808c405ed344b002c4a19d2e521a0640c40bc4b4c46571f66c19495c30a220140540a00e82842a274000f8134080206a5841944641e0e7aa2b094647b40271cc8531698c0d0973495c30a220140540a00e82842a274000f8034081661a1f16c18a394440a40e629a05a628138f0311e51841f468495c30a220140540a00e8280aa3700134000f880ed125717b1c640ca02283060169829a271e2828ccf09353c4c495c30a220140540a00e8280aa274000f813408000000000000000000000000000000000000000000000001bfe495c30a220140140a00e8284aa274000f813408000000000000000000000000000000000000000000000001bfe495c30a200140540a00e8284aa274013c000f880000000000000000000000000000000000000000000000013fe495c30a200140540a00e8284aa274013c000f80062795c80a40a22db061a27091ed28cc85300271e305a610018495c30a200140540a00e8284aa274002f8134000000000000000000000000000000000000000000000000023fe495c30a200140540a00e82842a274013c000f8006b3a5b07c54c11025020ce531606a209709e121a2728c36552495c30a200140540a00e82842a274002f8134000e81ae0e6bd89308a00a8910354c5a5c244227285e6191b819a495c30a200140540a00e8280aa274002f8134000000000000000000000000000000000000000000000000013fe495c308220140540a00e8284aa274000f8134080000000000000000000000000000000000000000000000023fe495c308200140540a00e8284aa274013c000f8004951e0d6390f08cc402cb10350a62c4f825c5090d138cfc8db495c308200140540a00e8284aa274002f81340002e82900208a75bd91325a323cd0094ee135034ac0a8b319d56491c30a020140540a00e8284aa27025a0010f800c04bd4c6adc5391030c051009c95b14d794f1418811c37c848491830a120140540a00e8284aa35425a0011780162225b17b20750ca03202e625606aa27709032bcd0092a8d59491830a120140540a00e8284aa35405a00117800000000000000000000000000000000000000000000000017fe491830a120140540a00e8284aa35025a001178002b80de71380d230b13254823daa41a011018329dcb8a6abc844918302120148540a00e8284aa35425a00155800d1501270b4ae23c7060968810c850c2f6819149ca25b86d5184918302120148540a00e8284aa35405a001558002b80de71380d230b13254823daa41a011018329dcb8a4651144918302120148540a00e8284aa35025a00155800000000000000000000000000000000000000000000000023fe4918302120148540a00e0284aa35425a00155800000000000000000000000000000000000000000000000017fe4918302020148540a40e8284aa35425a00155801002c56d71de6809211a88c71d2b601a22c548784662429a0e24918302020148540a00e8284aa35425a0015580"⟩
def reply (i : ℕ) : Bool := frcN (table.word i) (Flexible.ticket Whole.census)
theorem v : allBelow reply 0 = true := by decide +kernel
theorem v0 : allBelow (fun i => reply (0+i)) 25 = true := by decide +kernel
theorem v25 : allBelow (fun i => reply (25+i)) 1 = true := by decide +kernel
theorem valid : Flexible.accepted table Whole.census = true :=
  show allBelow reply 26 = true from
  (Slices.join 25 1 26 rfl (Slices.join 0 25 25 rfl v v0) v25)

def data0 : Packet := ⟨1,hex% "8495c10a220140540a00e8284aa37401b0003f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495c10a220140540a00e8284aa37401bc000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7495c30a220140540a00e8284aa374002b8135088495c10a220140540a00e8284aa37401b8001f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7495c30a220140540a00e8284aa374002f813408"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8495c30a221140540a00e8284aa374012c000f888495c302220140540a00e8284aa374002f817408"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7495c30a220140540a00e8284aa374013c000f88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "8495c30a220140540a00e8284aa3740138001f88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "74918302120148540a40e8284aa37425a0055580"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "8491c302120148540a40e8284aa37425a0015580"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "8491c30a020140540a00e8284aa37425a0013f807491c30a120140540a00e8284aa37425a0011f80"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "7491c30a021140540a00e8284aa37425a0012f80"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "7491c10a021140560a40e8284aa37425a0012a88"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S088.C064
