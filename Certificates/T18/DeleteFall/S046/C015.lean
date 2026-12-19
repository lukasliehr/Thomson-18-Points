import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94305 through 94318 of forest segment 46 (7 roots,
walk cost 722). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "161621e250204895a61b8e93a5a22be2b038243206c829230557118112120108520a40a855c0127804aa803d0002d3c071230051190e5a5ea6382482860115e642da78a5e187a7118112120108520a40a855c0127804aa802d10000000000000000000000000000000000000000000000001bfe7118112120108520a40a855c0126a04aa812d100000000000000000000000000000000000000000000000023fe6118112120108520a40a855c0127404aa8115100ae0bc702440c135065a4ea531d032060114248ada77a58fc6b6118112120108520a40a855c0126a04aa81a9100453c1ca49100685861c56f1380d3942c5a5e482871320d087f6118112120108520a40a855c0126a04aa812d100a25a1e950e0088586234ee3a5a0115eb6382488d503237cc386118112120108520a40a855c0126a042aa1a910"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118112120108520a40a855c0126a04aaa1ad10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77118112120108520a40a855c0127a04aaa12d10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "77118112120108520a40a855c0127c04aaa11d1087118112120108520a40a855c0127004aaa17d1077118112120108520a40a855c0127804aaa13d10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "77118112120108520a40a855c0127404aaa15d10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "87118112120108520a40a855d0522a00aa25ad10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S046.C015
