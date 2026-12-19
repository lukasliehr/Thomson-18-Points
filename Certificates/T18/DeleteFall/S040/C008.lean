import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 82520 through 82572 of forest segment 40 (18 roots,
walk cost 635). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S040.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "1603a5aa8960460cc27a02e5a46069e2c709e5520c40c31a453511051a221100520a40a85541527804ea014280"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨10,hex% "8511051a221100520a40a85541537804e0017a888511051a221100520a40a85541537805d080aa888511051a221100520a40a85541537805d280aa088511051a221100520a40a855415378055084aa888511051a221100520a40a855415378055284aa085511051a221108520a40a85541537804e8015a088511051a221108520a40a85541537804e0017a088511051a221108520a40a85541537805d200aa088511051a221108520a40a855415378055204aa088511051a221100520a40a85541537805f0012a88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7511051a221100520a40a85541537804ea0152886511051a221100520a40a85541537804e8015a88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8511451a221100520a40a85541537804e0016a888511451a221108520a40a85541537804e0016a08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6511451a221100520a40a85541537804e8014a88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8511451a221108520a40a855415378054a04a8087511451a221100520a40a85541537804ea014288"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8511451a221100520a40a855415378054a84a808"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 18 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S040.C008
