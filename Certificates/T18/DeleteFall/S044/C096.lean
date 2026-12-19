import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 91208 through 91253 of forest segment 44 (16 roots,
walk cost 1911). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C096
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe7198112021108520a40a8551412ae002aa4a8000000000000000000000000000000000000000000000000017fe7198112021108520a40a85510527400aa215c100000000000000000000000000000000000000000000000013fe7198112021108520a40a85510527400aa214c100000000000000000000000000000000000000000000000023fe7198112021108520840a8551412ac002aa4a8000000000000000000000000000000000000000000000000013fe7198102021108520a40a85510527400aa215c10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "87198112121108520a40a855555270011c00781877198112121108520a40a855555270015c00681887198112121108520a40a855555270013c007018"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "77198112021108520a40a85550527c00aa211e1087198112021108520a40a85550527000aa217e1077198112021108520a40a85550527800aa213e10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "67198112021108520a40a85550527400aa215e10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "87198112021108520a40a8555012af00aaa4a81087198112021108520a40a85550527500aa215610"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "77198112021108520a40a8555012ab00aaa4aa10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "77198112021108520a40a85550127800aaa13e10"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "77198112021108520a40a85550127c00aaa11e1087198112021108520a40a85550127000aaa17e10"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "67198112021108520a40a85550127400aaa15e10"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "67198112021108520a40a85550127500aaa15610"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "17198112021108520a40a8555412af002aa4a810"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 16 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S044.C096
