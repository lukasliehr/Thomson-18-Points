import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 206366 through 206727 of forest segment 100 (31 roots,
walk cost 2022). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C271
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "23fe69dc700120140500a00e8a10aa02d0017801218000000000000000000000000000000000000000000000001bfe69d4702120100500800c0a9c2a501e15a0017880616aa0813c0e244ac3acc9335487904e0306129e2b8254006a6190502120148500a40e8a98a22d405550015200616a20a22c0c144ee2bcc9334447a14c038a11ae27825d20306190502120148500a40e8a8ca22d40555001520061626081380d244ab3a8cf3340a43c827306129e2b827ee9516190502120148400a40e8a98a22d405550015200000000000000000000000000000000000000000000000013fe29dc702120140500a00e8a942a02d00079014180000000000000000000000000000000000000000000000013fe29dc702120140500a00e8a942802d00079014180000000000000000000000000000000000000000000000013fe29dc702120140500a00e8a942202d00079014180a15a120110ea339917b60320466115e86b9278a80b830f302229dc702120140500a00e8a14aa08d00178012180201314428cc93c1117b5cb218611380d414e95b14f8c1700a929dc702120140500a00e88942a02d000790141817132130729a5610e008c4f8300b49e2a6b8af418411905108629dc702120140100a00e8a942a0ad001780121810348564028503b1ed899c51a0a1219aa7c4e20320972c8951029dc702120140100a00e8a942a02d00079014180e2415430242d3398f8ae04184864144d53e27701904aca921329dc702120140100a00e8a942a025000790141800309d8a49105134d1741eb208233340c5a5c542a077c73755b29dc700120140500a00e8a14aa02d0017801218"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "569dc702120140500a00e8a94aa0ad0007901418"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨6,hex% "86994502120108500800c8a9caa501e5a801578076994502120108500840c8a9caa501e5a8015580869dc702120148500a00e8a94a20a14015205590869dc702120148500a00e8a94aa0094152101590869dc702120148500200e8a94a2003c156101530669dc702120140500a00e8a94aa0ad0017801218"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "769d450a021100500800c8a9caa501e0aa8185888699450a021100500800c8a9caa501e58580aa8876994502020108500840c8a9caa501e5aa015580"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4502020100500840c8a9caa501e1aa815580"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "869d450a020100500800c8a9caa501e1b4002f88769d450a021100500800c8a9caa501e1ac000f88669d450a021100520840c8a9c0a501e1aa845420"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d450a020100500800c8a9caa501e1bc000f88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "869d470a120100500800c8a9caa501e11a801588769d4702120100500800c8a9caa501e00f815c08769d470a020100500800c8a9caa501e13c000f88769d450a020100500800c8a9caa501e1b8001f88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "769d4702120100500800c8a9caa501e15a801588769d4702120100500800c8a9caa501e14a805588"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨4,hex% "76990502120148500a00e8a9caa2d405500117888699050a120148500a00e8a9caa2d40550011780869d4702120108500800c8a9caa501e152801588769d4702120100500800c8a9caa501e15a001788"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "76990502021140520a00e8a9caa2d40554010b90"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "76990502121148520a40e8a9c822d40554005520"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨4,hex% "86990502120148500a40e8a9c0a2d4055584542086990502120148500a40e8a9ca22d4055580152086990502120148520a40e8a9caa2d4054100550876990502120148520a40e8a9c822d40555005520"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 31 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C271
