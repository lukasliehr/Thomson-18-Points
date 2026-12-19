import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 221241 through 222578 of forest segment 108 (44 roots,
walk cost 2175). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S108.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "16b143208a9321d03c5eb110257b80d418674ad8a8476c02069dc302020140400800eaa940702a913800178802640d60110e5731f16a60a204a7199a013d30429cb8b14247169dc10a021140400800eaa940702a912c000b88164488c018545831ed8a1c719ca121a297880d4416e5329ec4b69dc10a020140400800eaa940702a902b8135000ce5a9116c18f29c8208c09629105a5ee034d1394441851758569dc10a020140400800eaa940702a102b81350022a41cad731eb811201844689d2b629102bdc069861111c584469d4302120140000800eaa940722a915a001780127580a2185468ba0d431e439426209e988e086816c5384f0d569d41020201005008408aa9007d2a81aa8055800000000000000000000000000000000000000000000000013fe699c10a021140420800eaa940702a95a0002b880c55a90f741b161c61208094298b49dee034d180ca22068843d699c10a021140420800eaa940602a958080aa880697ac2a716248018269d0649deb195cc804405222469813459699c10a021140420800aaa940702a950180aa880e92bd686c1d1328231100c429c9581a683227788832844f0d56994102020100500840eaa900762a81aa015580143305e2024b0745ab21d88321a7284915004f48e0c72e74054691c10a021140420800eaa940702a958180aa800854096008cec8b60e325ea39424321a013d238454e5b27e83d499c10a021140420800eaa940702a950180aa88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "66998102020140420840eaa940712a95aa855500769d4302120140400800eaa940732a915a001788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "6699c10a021140420800eaa940712a95a1002b888699c10a021140420800eaa940712a95a9000b887699c102020140420840eaa940712a95aa815500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6699c10a021140420800eaa940712a958180aa88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨7,hex% "769dc10a021140400800eaa940712a91ad000b88869dc10a021140400800eaa940712a91a4002f88669dc10a021140400800eaa940712a91a5002b88769dc102020140420840eaa940712a91aa815500769dc102020140400840eaa940712a91aa815580869dc10a020140400800eaa940712a90aa819588669dc10a021140400800eaa940712a90aa818588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "869dc10a020140400800eaa940712a91b8001f88869dc10a020140400800eaa940712a91bc000f88869dc10a020140400800eaa940712a91b4002f88769dc10a020140400800eaa940712a91b5002b88769dc10a021140400800eaa940712a91ac000f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨4,hex% "769dc302020140400800eaa940712a902f817408769dc302020140400800eaa940712a912b815508769dc302020140400800eaa940712a902b817508669dc30a020140400800eaa940712a902b813508"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "669dc30a021140400800eaa940712a912c000f88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "669dc30a020140400800eaa940712a913d000b88"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨6,hex% "769dc302120140400800eaa940712a910b815508769dc302120140400800eaa940712a900b815d08669dc30a120140400800eaa940712a900b811d08869dc302020140400800eaa940712a916a805588869dc30a020140400800eaa940712a913a001788669dc30a020140400800eaa940712a9138001f88"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "769dc302120140400800eaa940712a915a001788769dc302120140400800eaa940712a914a805588"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "86994102120108500840eaa9007f2a85a8015580"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨5,hex% "8699410a021100500800eaa9007f2a85a8010f888699410a121100500800eaa9007f2a85a8010f808699410a120100500800eaa9007f2a85a8011f808699410a120108500800eaa9007f2a85a801178086994102120108500800eaa9007f2a85a8015780"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "7699410a021100500800eaa9007f2a85ac000f88"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "7699410a021100500800eaa9007f2a85a4002f88"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨2,hex% "769d410a021100500800eaa9007f2a80aa8185887699410a021100500800eaa9007f2a858580aa88"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨1,hex% "769d4102020100500840eaa9007f2a81aa815580"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "869d410a021100520840eaa9007f0281aa845410"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append (single data16 hit16)))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 44 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S108.C002
