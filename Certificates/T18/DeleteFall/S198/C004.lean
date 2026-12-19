import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 406840 through 407173 of forest segment 198 (14 roots,
walk cost 1018). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S198.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1aa780a881a2e4b044584674ade8898703b00a690251394a0774954312008150500e850a80d8080f8158112a401874006a83d2e1342432cb102d483444c4be03091a72b9a599b4954310008150500e850a809a080f8158112a400000000000000000000000000000000000000000000000017fe4910112028150520a850aa8da0281855500aa1004d3209059621781c3624ea4b0e580d601382f5349141ab685f4910112028150520a8502a8ca0ac1855500aa100704142c71e22581447992d4c06b030e50bd4271228699ec43a4910112028140520a850aa8ca0ac1855500aa100683b82c81542581e68b5241acae130e90c1e450228699e31b14910112028140520a850aa8ca0ac1855500aa000000000000000000000000000000000000000000000000023fe4910112028140520a850aa8ca0ac1855100aa100704142c71e22581447992d4c06b030e50bd42712286990814c4910112028140520a850aa8ca0a81855500aa100000000000000000000000000000000000000000000000023fe4910112028140520a850aa8c80ac1855500aa100000000000000000000000000000000000000000000000023fe4910102028140520a850aa8ca0ac1855500aa100000000000000000000000000000000000000000000000017fe4810112028150520a850aa8da02c1855500aa10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c312028150500e8502a8d0480f8170102818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨6,hex% "7691410a029150520e850aa8d00b28458300aa087491c112128158500e8502a8d84ad4011701500874818112128158500e8502a85848d4055705c03084954312028150500e8502a8d849281168005f0884914112128158500e8502a8d8492815a80157008695c312028150500e8502a8d048b50017105018"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "66954102028158520e850aa8d00b2841aa015500"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "84910112028150520e850aa8da0ad505550103108481411a029158520e850aa85a0ac104c030aa108695c212028150500e850a28d0081f817011a840"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "64910112028150520e850aa8da0ac1855500aa10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "84954312128150500e850a00da082f814812aa4074954312108150500e850a88da080f8158112a40"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S198.C004
