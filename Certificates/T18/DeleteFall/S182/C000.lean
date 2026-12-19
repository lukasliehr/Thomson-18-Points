import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 372789 through 373841 of forest segment 182 (81 roots,
walk cost 6068). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S182.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨26,hex% "18e4c4074184d1bc9051561710d0444237ad8a114e903674805695c10a021150400a01e950950056800b960a20171718907a90c1b407114298316f3222a0248e134e309668c49695c10a021150400a01e950950056800b920a2002e7a08d899875c06950045599f0624e32390a034a188916028695c10a021150000a01e950950056800b960a200000000000000000000000000000000000000000000000023fe695c10a021150000a01e950950056800b940a200aa481b182de470ce24182c62d276815078ca28a0c40bacc8a8685c10a021150000a01e950950056800b960a200c520a0b53121781c3434f1034e51298b48c3183c8e41803caf615c10a021150000a01e950950056800b960a201867448209c0b2c12f521a37188f0c503289503b40c5a716853605830a028150400e01e9509502e0111f0608201703c4094284f0b8ad31183741062062a62de3288093b48803a495c10a021150400a01e950950056800b960a2010d824ac89d6e23c0a184465bcc8831247454069c6111417120495c10a021150400a01e950950056800b860a201a672c613944c4c550411e03102f8a1c538d70509a9600bf46f491c10a029150420a01e950dd0240010990a818000000000000000000000000000000000000000000000001bfe491c10a029140420e01e9509402c0826a20ab1018140e0a2a564881a2338ef3b4022c52c53c235a1c481867c784918102028150420e01e95015036415a90554001870154f7220189964688693a58b1c4ad02a067102243d69c3d4918102028150420e01e95015034415a90555001c76a481308a85bd5060e20090d178ce57220b4b44a600f196c491410a229150420a01e9505d0240010b90a810224824462b02d0386f5a1478bc86428617080c5c0ad49efe8cd4910102228150420e01e9505d02c1055500a810224824462b02d0386f5a1478bc86428617080c5c0ad49eff8cd4910102228150020e01e9505d02c1055500aa100000000000000000000000000000000000000000000000023fe4910102228150020e01e9505d02c1055400aa102216a06b2b09003c4e324ea8a0c47a980138235a5a581d049534908102228150420e01e9509d02c1055500a810205101cc59a217910351d2d4c4ed031630944a8188f43abb4844908102228150420e01e95015026415a90555000000000000000000000000000000000000000000000000023fe4908102228150420e01e95015026415a90554001822920e425a3881613a8cf3b40c4c4a252c617b910218ee0834908102028150420e01e95015036415a90555000000000000000000000000000000000000000000000000023fe4908102028150420e01e95015036415a90554001a7440860ac0c1c52e129e5338248a1422be0c034e35a71f41f411c10a029150420a01e950dd02c0010b80a818000000000000000000000000000000000000000000000001ffe411c10a029150420a01e950dd02c0010980a81818743c860ac101c52d129c5321c1245422be0c034e35a5a6197411c10a029150420a01e950dd02c0010380a8180000000000000000000000000000000000000000000000017fe091c10a229150020a01e950d50250022a110398"⟩
def reply (i : ℕ) : Bool := frcN (table.word i) (Flexible.ticket Whole.census)
theorem v : allBelow reply 0 = true := by decide +kernel
theorem v0 : allBelow (fun i => reply (0+i)) 25 = true := by decide +kernel
theorem v25 : allBelow (fun i => reply (25+i)) 1 = true := by decide +kernel
theorem valid : Flexible.accepted table Whole.census = true :=
  show allBelow reply 26 = true from
  (Slices.join 25 1 26 rfl (Slices.join 0 25 25 rfl v v0) v25)

def data0 : Packet := ⟨4,hex% "869dc10a029150400a01e9505540548185100b90869dc10a029150400a01e9505540540185100b98869dc10a029150420a01e9505540540181100b988699c10a029150420e01e9505142c080a820ab10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8605c30a029150420e01e9509502e0112b060a20869dc302028150400a01e9505540b4000b805d18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6605c30a028150400e01e9509502e0113f060a20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨7,hex% "8691c102128158420e01e950d502d40155020a2086918102128158420e01e950d502d40555020a2086918102129158420e01e950d142d4055400a8207695c302128150400a01e950954301115d000b888695c30a029150400a01e950954301112d000b888695c10a029150400a01e95095430111ad000b8886058302128150400e01e9509502e0115f160a20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6691c10a029150420a01e950d542c0010b90a818"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "8691c10a029150420e01e950d542c080ab0081188691c10a029150420e01e950d102d580a8220a2086918102028150420e01e950d142d5855500a820"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7695c10a029150400a01e950d540d48105100b90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "7695c10a029150400a01e950d5409681a0100b908695c10a029150420e01e9509500d5820a0608288695c102029150420e01e9509500d58154060a20"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7695c10a029150400a01e9509500d6800b960a20"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨3,hex% "7491c10a029150420e01e950d942c080a820ab1084918102028158420e01e9509c02d50555026a2084918102028150420e01e950dd42540555050b10"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨2,hex% "8495c10a029150420e01e9509d0054018b124a207491c10a029150420e01e9509c02c0826a20ab10"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "7495c10a029150420e01e950c900d5820a24a820"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "7495c10a029150420e01e9508900d584a8224a20"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨5,hex% "86918102228150420e01e95015034415ab0555008605c302328158400e01e95015034415c01157008605c302328150400e01e95015034415c0115f008495c10a028150400e01e950dd00d8020a203f108495c10a029150420e01e9509c00d5824a202828"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "74918102229150420e01e95015036415ab055400"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨1,hex% "64918102228150420e01e95015036415ab055500"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨8,hex% "8605c302328158400e01e950c102e0115700a83086058302328150400e01e950d502e0115a1017088605c302328150400e01e950c102e0115f00a8308605c30a229150400a01e950d502e0112d000b888605c302328158400e01e9509502e016082157008605c302328150400e01e9509502e01608215f008605c30a229150420e01e9509502e01608212b00869d410a228150400e01e95055032020ab019508"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨1,hex% "7691c10a229150420e01e950950304158100ab08"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨5,hex% "7490c10a229150420e01e95015012415ab05c0308495c10a229150420e01e950950224124811ab008491c10a229150420e01e950950224124815ab008695c102229150420e01e95095030411ab0154008695c10a229150420e01e95095030410ab018108"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def data19 : Packet := ⟨2,hex% "8495c30a228150400e01e950950324112f0114087495c10a229150400a01e95095032411ad000b88"⟩
theorem hit19 : Packet.valid table data19 = true := by decide +kernel

def data20 : Packet := ⟨1,hex% "7495c30a229150400a01e950950324112d000b88"⟩
theorem hit20 : Packet.valid table data20 = true := by decide +kernel

def data21 : Packet := ⟨3,hex% "8695430a229150400a01e950d50320212d000b888695410a228150400a01e950d5032021bd000b888695410a229150400a01e950d5032021ad000b88"⟩
theorem hit21 : Packet.valid table data21 = true := by decide +kernel

def data22 : Packet := ⟨1,hex% "6695430a228150400a01e950d50320213d000b88"⟩
theorem hit22 : Packet.valid table data22 = true := by decide +kernel

def data23 : Packet := ⟨6,hex% "74918102228150420e01e9509d012415ab05550084918102229150420e01e9509d012415ab0554008691c10a229150420e01e950d502c080ab00811886918102228158420e01e950d502d40555010a108611c10a229158420e01e950d502540540110a188611c102328158400e01e950d502d40540115700"⟩
theorem hit23 : Packet.valid table data23 = true := by decide +kernel

def data24 : Packet := ⟨3,hex% "84918102229158420e01e9509c02d5055402682084918102229150420e01e950dd025505540503107495c10a229150420e01e9509c012411ab002830"⟩
theorem hit24 : Packet.valid table data24 = true := by decide +kernel

def data25 : Packet := ⟨1,hex% "74918102228158420e01e9509c02d50555026820"⟩
theorem hit25 : Packet.valid table data25 = true := by decide +kernel

def data26 : Packet := ⟨1,hex% "84918102228150400a01e950dd02d40555010b98"⟩
theorem hit26 : Packet.valid table data26 = true := by decide +kernel

def data27 : Packet := ⟨1,hex% "6491c10a229150020a01e950dd02d0022a110398"⟩
theorem hit27 : Packet.valid table data27 = true := by decide +kernel

def data28 : Packet := ⟨1,hex% "7491c10a229150420a01e9509c02d4010b926820"⟩
theorem hit28 : Packet.valid table data28 = true := by decide +kernel

def data29 : Packet := ⟨1,hex% "6491c10a229150420a01e950dd02c0010b90a818"⟩
theorem hit29 : Packet.valid table data29 = true := by decide +kernel

def data30 : Packet := ⟨1,hex% "7490c10a229150420e01e9505d02c085c020ab10"⟩
theorem hit30 : Packet.valid table data30 = true := by decide +kernel

def data31 : Packet := ⟨4,hex% "84918102229150420e01e9509c02d5855402682084918102229150020e01e950dd02d18554022a1084918102229150420e01e950dd025585540501107490c10a229150420e01e9505d02c185c020aa10"⟩
theorem hit31 : Packet.valid table data31 = true := by decide +kernel

def data32 : Packet := ⟨1,hex% "74918102229150420e01e950dd02c1855400aa10"⟩
theorem hit32 : Packet.valid table data32 = true := by decide +kernel

def data33 : Packet := ⟨2,hex% "64918102228150420e01e9509c02d5855502682074918102228150020e01e950dd02d18555022a10"⟩
theorem hit33 : Packet.valid table data33 = true := by decide +kernel

def data34 : Packet := ⟨1,hex% "64918102228150420e01e950dd02c1855500aa10"⟩
theorem hit34 : Packet.valid table data34 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18,data19,data20,data21,data22,data23,data24,data25,data26,data27,data28,data29,data30,data31,data32,data33,data34]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append ((single data18 hit18).append ((single data19 hit19).append ((single data20 hit20).append ((single data21 hit21).append ((single data22 hit22).append ((single data23 hit23).append ((single data24 hit24).append ((single data25 hit25).append ((single data26 hit26).append ((single data27 hit27).append ((single data28 hit28).append ((single data29 hit29).append ((single data30 hit30).append ((single data31 hit31).append ((single data32 hit32).append ((single data33 hit33).append (single data34 hit34)))))))))))))))))))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 81 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S182.C000
