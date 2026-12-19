import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 383994 through 384286 of forest segment 187 (34 roots,
walk cost 1673). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S187.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "23fe61d401a029140500570285115432800a5002b08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "861d411a029140520d70285155432801a1002b08561d411a029140520d70285154432801ab002a20841d431a029140500d7028515542280690112f00841d0302128148520d7028515543682055810188"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "661d411a029140500d70285155432801a5002b08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨8,hex% "861d8112128148500d7028515540d40055810388861d8112128148500d7028515540d40150811708841d0312128148520d7028515543680055810188741d0312128148500d7028515543680103805588841d0312128148500d7028515543680117015088841d031a029140500d702851554368012f015080841d411a029140520d70285154436801ab002a20861d411a028140500d70285155432801b4002f08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨8,hex% "861dc11a029140500d7028515540d08105102b10861d811a029140520d7028515540d08150802b10561d811a029140520d7028515440d58150802a20861d811a029140520d3028515440d581d0802a20861d811a028140500d7028515540d50150811710861d8112028148500d7028515540d50150811708861d8112128148520d7028515440d40155802a20861d8112028148520d7028515540d40155810a10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "661d811a029140500d7028515540d28150802b10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "861d8312028148500d7028515540950117015088861dc11a028140500d7028515540da002b100518861d811a028140500d7028515540da0150802f10"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "761d8312028148500d7028515540950103805588"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "761d8312128140500d70285155400f8058114888761d8312028148520d7028515540950055810188"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "761d8312128140500d70285155400b8158900a18761d8312128140500d70285155400f8148905018761dc312108140500d70285154400f8158112a20"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "761d8312128140500d70285155400d0158901710"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨2,hex% "761d8312128140500d70285155402b8148900a18761d8312128140500d70285155408d0150901710"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 34 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S187.C022
