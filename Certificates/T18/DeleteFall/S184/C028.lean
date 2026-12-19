import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 378173 through 378819 of forest segment 184 (42 roots,
walk cost 2535). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S184.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "cb2b82322811640ef6a5024188e19e0a104b17ad806a630d986994508228040400e01f110b5000b81183154400000000000000000000000000000000000000000000000013fe6994502328150400601f150b500898150101590000000000000000000000000000000000000000000000001bfe695430a328150400201f950d5000c801590039018530d316ba07589400a08f6240a5c4e56890f805c6191f381f6950302328140400601f950d50089815010159006a01e0d63964895261202f3b40a62d30289c4322230bd6c0d56114102221150420a01e950d502d40154000b90000000000000000000000000000000000000000000000001bfe2994502328150400601e950b500898150101590"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7699410a228150400601f9505502c1811590aa108699410a228150400201f9505502d48115900b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "869d430a328150400201f95055008c8015900b90869d4302328150400601f95055008d81501015908699410a228150400a01f9505502dc000b801d18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695410a228150400e01f95095030410ab019508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨7,hex% "86910102228150420601f950d502d585500115888691410a228150420201f950d502d40115810b9086914102228158400e01f950d502d5011701500886914102229150420a01f950d502d40154010b908691410a229150400a01f950d502d4010d100b888691410a228150400e01f950d502d40114100f1886914102328158400e01f950d502d40117015008"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "76914102229150420a01f950d502d48154000b90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "6691410a228150420201f950d502d48115800b90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "8695410a228150400601f950d5005581801115988691410a228150400a01f950d502dc000b801d188691410a228150400201f950d502d48115900b90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7695410a228150400a01f950d500568194100b90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "76954302328150400601f950d5008d8150101590"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "7695430a328150400201f950d5008c8015900b90"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨5,hex% "86994502328158400601f950b50089815010159086990502328050400e01f910b502ad001710544886990502328150420201f950b502a80115910b808699050a328150400a01f950b502a8011d000b888699050a229150400a01f950b502a8010d200b88"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "76994502328150400601f950b5008d8150101590"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨2,hex% "7699450a328150400201f950b5008c8015900b9076994508228150400e01f910b5000f8118315440"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨4,hex% "86994502228158400601f950b5408981501015907699450a228150400a01f950b5008a100b800d388699450a228150400a01f950b5008e100b800d1886994508228150400a01f910b5008e9154400b90"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨2,hex% "8699450a228150400601f810b4008ad454402b3086990502229150420a01f950b522a80114100ba0"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨2,hex% "869d450a228150400a01f9501500c29114100bb0869d450a228150400a01f9501500429194100bb0"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨3,hex% "869d470a228150400a01f95005a0981014300ba0869d4702228150400a01f95005a0921154100ba0769d450a228150400a01f950360005c02d301428"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨1,hex% "769d4702228150400a01f95001a0aa1128300ba0"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨1,hex% "769d4702228150400a01f95005a0b0100ba05430"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append (single data18 hit18)))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 42 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S184.C028
