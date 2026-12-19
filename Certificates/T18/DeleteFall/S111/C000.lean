import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 227391 through 228117 of forest segment 111 (74 roots,
walk cost 5249). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨28,hex% "1ea0b40b6160488dc249d063a62572d9018440520c47b5e846069d4302120140500800e2a94aa540210a8055880028ada131ca82386f4c14c78886681c11a14b49cb0645f3c5a69d0302120140500800e2a94aa540214a80558822b3200a48a03791c561da18a4e508e0c5b84f2190a0359c81a69d0302120100500a00e2a94aa540214a805588000000000000000000000000000000000000000000000001ffe6990102120148500a40eaa98a20d4045580152004479d850ac101c50e53526321e413543095c0640f15a73e8576990102120148500a40eaa8ca20d40455801520007891660b0501bd0e6a9257a0c41a9a20960c038e95c42b9866990102120148500a40e2a8ca20d404558015200000000000000000000000000000000000000000000000017fe6990102120148500a40caa9c880d404558054200000000000000000000000000000000000000000000000023fe6980102120148500a40caa9c880d404558054200000000000000000000000000000000000000000000000023fe6980102120148400a40eaa988a2d40455805420000000000000000000000000000000000000000000000001bfe695430a020140500a00ea89ca2340213c000f8820a09cb1731eb491001984d6452b02910395c26986179148861695430a020140500a00ea89ca2340203c000f88000000000000000000000000000000000000000000000001bfe6954302120140500a00caa98aa340215a00178808960a050a80f1c50d72ce63350323c4a81420644ee5a7b607d6954302120140500a00caa98aa340205a00178818d0242b8960679dc24106a5a4e58458070cc8508246be6ed306944302120140500a00caa98aa340205a0017880000000000000000000000000000000000000000000000013fe6890102120148500a40eaa8ca22d40455801520000000000000000000000000000000000000000000000001ffe6190102120148500a40eaa988a2d405550054200616a20a22c0c144ee2bcc9334447a14c038a11ae278248e84c6190102120148500a40eaa8ca22d405550015200000000000000000000000000000000000000000000000023fe6154302120140500a00eaa18aa340215a00178008960a050a80f1c50d72ce63350323c4a81420644ee5a7b647d6154302120140500a00caa98aa340215a0017881c90ac4d89e0878d40218ac5a4f1601c58214208ccd792c5c976154302120140500a00caa98aa340215a0017800000000000000000000000000000000000000000000000023fe6154302120140500a00caa982a340215a001780000000000000000000000000000000000000000000000001bfe6154302120140500a00caa8caa340215a0017881643b82c8960050928199ed5a42e03227291e2540666a3169656154302120140500a00caa8caa340215a0017800000000000000000000000000000000000000000000000023fe6154302120140500a00caa84aa340215a0017800000000000000000000000000000000000000000000000023fe6154302120140100a00caa8caa340215a0017801237058a2c08f0444d418eb3290f2340c88c225a60571f814304990102021140520a00eaa8caa2540554010b900000000000000000000000000000000000000000000000023fe4990102021140520a00eaa8caa25405540103900000000000000000000000000000000000000000000000023fe4990102020148520a40eaa8c8a2d40155005420"⟩
def reply (i : ℕ) : Bool := frcN (table.word i) (Flexible.ticket Whole.census)
theorem v : allBelow reply 0 = true := by decide +kernel
theorem v0 : allBelow (fun i => reply (0+i)) 25 = true := by decide +kernel
theorem v25 : allBelow (fun i => reply (25+i)) 3 = true := by decide +kernel
theorem valid : Flexible.accepted table Whole.census = true :=
  show allBelow reply 28 = true from
  (Slices.join 25 3 28 rfl (Slices.join 0 25 25 rfl v v0) v25)

def data0 : Packet := ⟨5,hex% "869d430a121140500a00e2a9c82540210f805520869d4302020140500a00e2a9caa540217a001788869d4302020140500a00e2a9caa540216a805588869d430a021140500a00e2a9c82540212f805520869d430a021140500a00e2a9c0a540212f845420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d4302120140500a00e2a9caa540214a805588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "869d4302120148500a00e2a9c825402157805520869d4302120148500a00e2a9c0a5402157845420769d4302120140500a00e2a9caa540215a001788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨7,hex% "8695430a021140500a00e2a9caa740212e0007888695430a021140500a00e2a9caa740212d000b8886954302020140500a00e2a9caa740202f8174088695410a021140500a00e2a9caa74021ad000b887695410a021140500a00e2a9caa74021a5002b887695410a021140520a40e2a9c8274021aa80552086954102020140520a40e2a9caa74021aa815500"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695430a020140500a00e2a9caa740213c000f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨5,hex% "86954302020140500a00e2a9caa7402178001f8886954302020140500a00e2a9caa740217a00178886954302020140500a00e2a9caa740216a0057888695430a020140500a00e2a9caa740213a0017888695430a020140500a00e2a9caa740213e000788"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "86954302020140500a00e2a9caa740217c000f88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "8695430a120140500a00e2a9caa740211e00078876954302120140500a00e2a9caa740200f815c08"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "86954302120140500a00e2a9caa740215e00078876954302120140500a00e2a9caa740215a001788"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨6,hex% "7695430a020140500a00eaa9caa340202b8135088695410a020140500a00eaa9caa34021b5002b888695410a021140500a00eaa9caa34021ad000b887695410a021140500a00eaa9caa34021a5002b8876954102020140520a40eaa9caa34021aa81550076954302120148500a00e2a9c827402157805520"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨5,hex% "7695430a020140500a00eaa9caa340213d000b888695430a021140500a00eaa9caa340212e0007888695430a021140500a00eaa9caa340212d000b8886954302020140500a00eaa9caa340212b81550886954302020140500a00eaa9caa340202b817508"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "7695430a020140500a00eaa9caa340213c000f88"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨3,hex% "86954302020140500a00eaa9caa340216a0057887695430a020140500a00eaa9caa340213a0017887695430a020140500a00eaa9caa340213e000788"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "76954302020140500a00eaa9caa340217a001788"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨4,hex% "86954302120140500a00eaa9caa340210b81550886954302120140500a00eaa9caa340200b815d088695430a120140500a00eaa9caa340200b811d0886954302020140500a00eaa9caa3402178001f88"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨1,hex% "76954302120140500a00eaa9caa340200f815c08"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨2,hex% "86954302120140500a00eaa9caa340214b8055088695430a120140500a00eaa9caa340211e000788"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨1,hex% "76954302120140500a00eaa9caa340215a001788"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨3,hex% "76954302120148500a00eaa9c82340215780552086954302120148500a00eaa9c8a340215780542086954302120140500a00eaa9caa340215e000788"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def data19 : Packet := ⟨3,hex% "8699010a021140500a00eaa9caa2d40550010f908699010a021140520a00eaa9caa2d40550010b9086954302120148500a00eaa9caa3402143805508"⟩
theorem hit19 : Packet.valid table data19 = true := by decide +kernel

def data20 : Packet := ⟨3,hex% "86990102021140520a40eaa9caa2540554050a9086990102120148500a00eaa9caa2d405500117888699010a121140500a00eaa9caa2d40550010f80"⟩
theorem hit20 : Packet.valid table data20 = true := by decide +kernel

def data21 : Packet := ⟨1,hex% "66990102021140520a00eaa9caa2d40554010b90"⟩
theorem hit21 : Packet.valid table data21 = true := by decide +kernel

def data22 : Packet := ⟨1,hex% "86990102121140520a00eaa9caa2d40554010b80"⟩
theorem hit22 : Packet.valid table data22 = true := by decide +kernel

def data23 : Packet := ⟨1,hex% "76990102121140500a00eaa9caa2d40554010f80"⟩
theorem hit23 : Packet.valid table data23 = true := by decide +kernel

def data24 : Packet := ⟨1,hex% "76990102120148500a00eaa9caa2d40554010788"⟩
theorem hit24 : Packet.valid table data24 = true := by decide +kernel

def data25 : Packet := ⟨1,hex% "76990102121148520a40eaa9c822d40554005520"⟩
theorem hit25 : Packet.valid table data25 = true := by decide +kernel

def data26 : Packet := ⟨3,hex% "86990102120140500a00eaa9caa2d40555010b8886990102120140520a00eaa9caa2d40555010b8086990102020148520a40eaa9caa2d40555010a10"⟩
theorem hit26 : Packet.valid table data26 = true := by decide +kernel

def data27 : Packet := ⟨1,hex% "66990102120148520a40eaa9c8a2d40555005420"⟩
theorem hit27 : Packet.valid table data27 = true := by decide +kernel

def data28 : Packet := ⟨3,hex% "86990102020148500a40eaa9caa2d40555810a1086990102120148520a40eaa9c822d4055500552076990102120148520a40eaa9c0a2d40555045420"⟩
theorem hit28 : Packet.valid table data28 = true := by decide +kernel

def data29 : Packet := ⟨1,hex% "66990102120148500a40eaa9c8a2d40555805420"⟩
theorem hit29 : Packet.valid table data29 = true := by decide +kernel

def data30 : Packet := ⟨1,hex% "86990102120148500a40eaa9ca22d40555801520"⟩
theorem hit30 : Packet.valid table data30 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18,data19,data20,data21,data22,data23,data24,data25,data26,data27,data28,data29,data30]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append ((single data18 hit18).append ((single data19 hit19).append ((single data20 hit20).append ((single data21 hit21).append ((single data22 hit22).append ((single data23 hit23).append ((single data24 hit24).append ((single data25 hit25).append ((single data26 hit26).append ((single data27 hit27).append ((single data28 hit28).append ((single data29 hit29).append (single data30 hit30)))))))))))))))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 74 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S111.C000
