import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 131136 through 131188 of forest segment 64 (13 roots,
walk cost 2816). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S064.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨18,hex% "23fe695c11a023140500800600fd500d6000ac0019820f485b1639475a082194066460a6ace979900114647062dd86695c11a023140500800600fd50056000ac009981f1499705308d03848184e583226429ab7902e0246511ee81f6695c11a023140500800600fd50056000ac001981ec72170498aa1c401111a73322f0c1a85b80a488e3214dcdb4695c11a023140500800600f554056000ac009980000000000000000000000000000000000000000000000023fe695c11a023140500800600f550056000ac009981f149d70530ad238081844683226429ab791c049c6111595d11695c11a023140500800600e5540d6000ac009980000000000000000000000000000000000000000000000023fe695c11a023140500800600e5540d4000ac00d98000000000000000000000000000000000000000000000001bfe695c11a022140500800a00fc540da0005c02a98000000000000000000000000000000000000000000000001bfe695c11a020140540800a00fc540da0005c02a980623a820311898a20e6ade5394241a44e419eb02a306b3d2cc7295c11a023140540800a00fc540d20001d02a881ea1b5702440e0a4c8114ec53228701b03102512de33a5ab4ec295c11a023140540800a00f5540d20001d02a880000000000000000000000000000000000000000000000017fe295c11a023140540800a00f5540520001d02a980000000000000000000000000000000000000000000000017fe295c11a022140540800a00fc540da0005d02a880000000000000000000000000000000000000000000000017fe295c11a022140540800a00fc540da0005c02a98000000000000000000000000000000000000000000000001bfe295c11a022140540800a00f5540da0005d02a880000000000000000000000000000000000000000000000017fe295c11a022140540800a00f5540da0005c02a980000000000000000000000000000000000000000000000023fe295c11a022140540800a00f55409a0005d02a880000000000000000000000000000000000000000000000023fe295c11a022140540800a00f55409a0005c02a98"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "5695c11a023140540800600fd540d6000ac00d98"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6695c11a023140540800a00fd540d20005d02a98"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8695c11a022140540800600fd540da800ac029988695c11a023140540800e00fd540d2000f9028188695c11a023140540800a00fd540d60005c00e98"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695c11a022140540800600fd540da000ac02d98"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695c11a022140540800600fd540de000ac00d98"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8695c11a022140540800600fd540dc000ac01d98"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7695c11a022140540800a00fd540da0005d02a98"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "5695c11a022140540800a00fd540da0005c02e98"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7695c11a022140540800a00fd540de0005c00e98"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "7695c11a022140540800a00fd540dc0005c01e98"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "8695c11a022140540800e00fd540da002d100b88"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S064.C002
