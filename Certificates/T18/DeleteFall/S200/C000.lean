import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 409786 through 411196 of forest segment 200 (63 roots,
walk cost 2138). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S200.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe695c10a020150400a95201ed540928114102b1004b1bc2501c88625b053a26091c229e0332140625f16af61c1d695c10a020150400a94201ed540928114102b10000000000000000000000000000000000000000000000001bfe695c10a020150400a94201ed5405580851114080000000000000000000000000000000000000000000000023fe695c10a020150400a94201e9540928114102b10000000000000000000000000000000000000000000000001bfe605c10a021150420e95201e95026011ab06082010f634605248e2c4d0584e23120873c6b544253a5a01327f46b605410a021150420e95201e95026011ab060820"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨10,hex% "7605810a021150420e95201ed5426011ab01d0108491c10a021140420e95201fc842d584a8200a2874918102021148420e95201fc942d5055404a82084918102121148420e95201fd842d4055400aa2084918102121148420e95201fc842d4055404aa2084918102121148420e95201fc942d4055404a8206691c102120118420e95201f404b5505a80155008691c102220118420e95201f404b5405aa0155008691c102320118420e95201f404b5405a80155008491c102320118420e95201f404b7405a8015500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7605c10a021150420e95201e9502e011ab060a20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "7691c102120158420e95201ed502d40155020a2086918102120158420e95201ed502d40555020a207605c10a021150400e95201e9502e011af060a20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695c10a020150400e95201ed540558085119408"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8695c10a020150400e95201ed54017819410a0187695c10a020150400e95201ed540558095119008"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7695c10a020150400e95201ed540d28114102b10"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "7695c30a020150400e95201ed500178134120a207695c30a020150400e95201ed5401581251114088695c10a021150400a95201ad540d2802b1007487695c10a021150400e95201ed5409281a0102b10"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨7,hex% "8611c10a321150400e95201ed502d40540110f008611c102320158420e95201ed502d4054011550086058302320150400e95201ed502e0114b10550886058302320150400e95201ed502e0100f015c1876058302320158420e95201e9502e016082155108605c10a221150400e95201e9502e0160821af007605c10a221150420e95201e9502e0160821ab00"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨9,hex% "8691c10a029150520e9502a8504a40160035ab00869dc302028140500e952a0805e0b8101430aa40769dc302028140500e952aa801e00211741028388495c302220150000e95201edd00ba022a1007188495c102220158020e95201edd00d10155022a108695c302320150400e95201ed500a1810a1055108611c102220158420e95201ed502d505401155008691c102220158420e95201ed502d40155010a1086918102220158420e95201ed502d40555010a10"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "8681c202128158520e9502a8d048aa85a0448028769dc302028150500e9502a85048bc001c100f08"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨8,hex% "8699c10a029150500e950aa82022c0110520ab3086998102028158520e950aa83540c015801555008691c102028158500e950aa8d008d505801157008691c102028158520e950aa8d008d505801155008611c10a028158500e950aa8d00ad505401117008611c102028158520e950aa8d00ad5054011550084148302128158520e950aa8900be006007155107491c10a029150520e9502a8c84ad58080648028"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨3,hex% "8605c10a029150500e9512a0380a2031af060a40869dc002028150500e950a282d40d421203057208699c10a029150500e950aa81562c01105100138"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨2,hex% "8605c10a029150500e9512a0b80b0021af020a507605c10a029150500e95182838022031af00a870"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "8405810a029150520e9512a8980b2121ab01d020"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨2,hex% "7605810a029150500e951aa89808d581d02105107605810a029150500e951aa898085581d0218510"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨7,hex% "8695c30a029150500e951020c00897820a64a8408691c10a029150500e9512a0c00ad4010f120a608695c30a029150500e9512a0800b01112f000a708695c30a029150500e9512a0800b00112f020a708604c30a029150500e9512a0c043e0212f040a608605c10a029150500e951820b808d7820a40a8607605c10a029150500e9510a0a808d781a0660a40"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append (single data15 hit15))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 63 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S200.C000
