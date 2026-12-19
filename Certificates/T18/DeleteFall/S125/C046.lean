import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 257485 through 257519 of forest segment 125 (11 roots,
walk cost 1121). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S125.C046
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1bfe691c10a021140540a00eaa84aa054018a1107880000000000000000000000000000000000000000000000023fe691c10a021140540a00caa84aa054018a1107801450b86b69a22801e449d0c49cae581911844a811a879b2c951691c10a021140540a00caa84aa054018a10078822a580e91406f238ad604c88a90620df0601a129d2b138b1c6b691c10a021140440a00eaa84aa282808390aa0822c3914d4386f0402b114c98990a6408d02de11392329f12d56691c10a021140440a00eaa80aa282808390aa0822c3852b3404f0388d1950a8a90624180685eb1146971f81d13691410a021140440a00eaa84aa282808390aa0804763c865860088dc86a9253a5c51bd620920c034d1522ccd13681c10a021140540a00f2a84a82c2808380aa0822b5052c3b4ce2bc1020868890c85320f6816938c2271458d8a681c10a021140540200f2a84aa2c2808380aa0822f390d04ad0c1b40e1142a8b204321405a5ed138e30973c90d681c10a021140500a00f2a84aa2c2808380aa0800142d263958488e026bdca394411a5c06bd6c520c48479025d681c10a021140500200f2a84aa2c2808380aa080000000000000000000000000000000000000000000000023fe681c10a021100540a00f2a84a82c2808380aa080000000000000000000000000000000000000000000000023fe681c10a021100540200f2a84aa2c2808380aa0804663c8a59601881c36a0e93a5c51bd6c0083053491419844d4291c10a021140540a00eaa84a8282808390aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8691c10a021140540a00faa84aa2d2800b802918"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6691c10a021140540a00faa84aa2c2808390aa08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8695c10a021140540a00faa84aa054008a118788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695c10a021140540a00faa84aa054018a110788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "5695c10a020140540a00faa84aa054018a111788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "7695c10a021140560a00f8084aa054018b94aa407695c10a021140560a00f8284aa054018b94a8407695c10a020148540a00faa84aa054018a111780"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "8695c10a021140540a00fa084aa054018f90aa408695c10a021140540a00f8084aa054018f94aa408695c10a021140540a00f8284aa054018f94a840"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S125.C046
