import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 91188 through 91202 of forest segment 44 (10 roots,
walk cost 1994). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C094
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "23fe7198112121108520a00a855141268002aa12c100cd8242801c4c2c56e1a9e433c24820a273151380696aeebd467198112021108520a40a05540527400aa215c0002c7446a22c06134f02a1e97102f3414c008a81ada78a6275957198112021108520a40a05450527400aa215c0014e8180c2347113d275850543cd0530712848e02d27137104777198102021108520a40a85550527400aa215c0012b898450286f441cc21da1799050920a89c4e60d2d02c535767198102021108520a40a85540527400aa215c000d07280b244ad0bce960903540cf40d8e204b14ac023b4269587198102021108520a40a85450527400aa215c000000000000000000000000000000000000000000000000023fe7198102021108520a40a85440527400aa215c00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77198112121108520a40a85550527800aa213c10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77198112121108520a40a85550527000aa217c10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "67198112121108520a40a85550527400aa215c10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "77198112121108520a40a85550127800aaa13c10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "87198112121108520a40a85550127000aaa17c10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "87198112121108520a40a855541268002aa1bc1077198112121108520a40a85550127400aaa15c10"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "77198112121108520a40a855541278002aa13c10"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "77198112121108520a40a855541270002aa17c10"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "87198112121108520a40a85554127c002aa11c10"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S044.C094
