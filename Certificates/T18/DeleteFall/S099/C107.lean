import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 204093 through 204784 of forest segment 99 (69 roots,
walk cost 2668). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C107
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨17,hex% "1bfe69dc51a020140500a00e0a902a0da002d100b8822b325af8394c29c23110088ad8a6a209700cf388832850e86a69dc51a020140500a00e0a902a0da002d000b88069814e0209485bd8e899a11bcc4094e9821a272e2a030aa83a69dc51a020140500a00e0a902a0da000d100b880000000000000000000000000000000000000000000000023fe69dc51a020140500a00e0a902a0d2002d000b880000000000000000000000000000000000000000000000013fe69dc51a020140500a00e0a902a0ca002d100b880000000000000000000000000000000000000000000000023fe69dc51a020140500a00e0a902a0c2002d100b8822b325af8394c29c23110088ad8a6a209700cf388832871995169dc51a020040500a00e0a902a0da002d000b880000000000000000000000000000000000000000000000023fe69dc51a020040500a00e0a902a0da000d100b881860a1f16c0eb128650248e629a05c50613930204a778ee48b769dc51a020040500a00e0a902a0ca002d100b8820b3258e7b55129c23110084456c53609700cf388832871b15169dc51a000140500a00e0a902a0da002d000b880000000000000000000000000000000000000000000000013fe69dc41a021140500a00e0a902a0504185102a900000000000000000000000000000000000000000000000023fe69dc41a021140500800e0a902a0504185102a900000000000000000000000000000000000000000000000023fe69dc41a020140500a00e0a902a0da002d000b880000000000000000000000000000000000000000000000023fe69dc41a020140500a00e0a902a0528194102b800000000000000000000000000000000000000000000000023fe695c51a021140500a00e0a902a010c185102a9017019dd1634af328440a0096410d52e26009c7491e51872d4c6495c10a021140500800e0a94aa770002a808588000000000000000000000000000000000000000000000001bfe495c10a021140500800e0a94aa76020aa818588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769dc51a021140500a00e8a942a0550082918588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "869dc51a021140500a00e8a942a0550185900298769dc512020140520a00e8a942a0550183915500869dc512020140520a40e8a942a0550182915500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "869dc512020140500a40e8a942a0d50102915580769dc51a020140500a00e8a942a0550194100798669dc51a021140500a00e8a942a0550184100798"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "869dc512020148500a40e8a942a0d50055814088869dc512020148500a00e8a942a0d50142805588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "869dc51a021140500a00e8a942a0554085918408869dc51a021140500a00e8a942a0554081918508769dc51a020140500a00e8a942a0554180911588"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "869dc51a021140500a00e8a942a0554185100198869dc51a020140500a00e8a942a0554185911408869dc51a020140500a00e8a942a0554085919408"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "569dc51a021140500a00e8a942a050c185102a90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨5,hex% "869dc51a021140500a00e8a942a0568184100b90869dc51a021140500a00e8a942a052c184102a90869dc51a020140500a00e8a942a0548195100b90769dc51a020140500a00e8a942a050c195102a90769dc51a021140500a00e8a942a0548185100b90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "769dc51a020140500a00e8a942a0528194102b90869dc51a020140500a00e8a942a052c194102a90"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨3,hex% "869dc51a020140500a00e8a942a0d8002a901598869dc51a020140500a00e8a942a0da002a802598769dc51a020140500a00e8a942a0568194100b90"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨5,hex% "8699c50a120100500800c8a94aa501e5a8011f808699c502120108500840c8a94aa501e5a801558086998502120108500840c8a94aa501e5a8055580769dc51a020140500a00e8a942a0dc001e100788769dc51a020140500a00e8a942a0da002d100b88"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨12,hex% "8699c50a121100400800e8a94aa401f5a8010f808699c50a120100400800e8a94aa401f5a8011f808699c50a120108400800e8a94aa401f5a80117808699c502120108400800e8a94aa401f5a80157808699c502120108400840e8a94aa401f5a801558086998502120108400840e8a94aa401f5a8055580869dc70a020100500800c8a94aa501e13c000f88869dc50a020100500800c8a94aa501e1b8001f88869dc50a020100500800c8a94aa501e1b4002f88869dc50a020100500800c8a94aa501e0aa819588769dc50a021100500800c8a94aa501e0aa8185888699c50a121100500800c8a94aa501e5a8010f80"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨6,hex% "8699c50a021100400800e8a94aa401f5a5002b888699c50a021100400800e8a94aa401f5ac000f888699c50a021100420800e8a94aa401f58180aa8886998502021100420840e8a94aa401f5aa8554007699c502020108400840e8a94aa401f5aa0155808699c50a021100400800e8a94aa401f5a8010f88"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "8699c50a021100400800e8a94aa401f58500ab88"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "7699c50a021100400800e8a94aa401f58580aa88"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨8,hex% "8491c10a021140500a00e0a94aa77025a8010f888491c10a121140500a00e0a94aa77025a8010f808491c10a120148500a00e0a94aa77025a801178074918102120148500a40e0a94aa77025a8055580869dc50a021100400800e8a94aa401f1a5002b88869dc50a021100400800e8a94aa401f1a5802a88869dc50a021100420800e8a94aa401f1a1802a88769dc50a021100400800e8a94aa401f0aa818588"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨4,hex% "8491c10a021140520a00e0a94aa77025a1802a888491c10a020140500a40e0a94aa77025aa81158074918102021140520a40e0a94aa77025aa8554008491c10a020148500a40e0a94aa77025aa011580"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨1,hex% "6491c10a021140520a00e0a94aa770258180aa88"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨1,hex% "7491c10a021140500a00e0a94aa770258580aa88"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def data19 : Packet := ⟨2,hex% "8495c10a020140500a00e0a94aa77020aa8195887495c10a021140500a00e0a94aa77020aa818588"⟩
theorem hit19 : Packet.valid table data19 = true := by decide +kernel

def data20 : Packet := ⟨2,hex% "8495c10a020140500a40e0a94aa77021aa8115807495c10a020140500a00e0a94aa77021aa811588"⟩
theorem hit20 : Packet.valid table data20 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18,data19,data20]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append ((single data18 hit18).append ((single data19 hit19).append (single data20 hit20)))))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 69 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S099.C107
