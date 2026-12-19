import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 98682 through 98684 of forest segment 48 (3 roots,
walk cost 645). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S048.C013
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "187289488bd6e2340680c2958d483452d0320479c4e0970e0065118112021108520a40a855c8127804aa213e00000000000000000000000000000000000000000000000001bfe5118112021108520a40a855c8127800aaa13e00106031517b5271046572c90601635384d4c510204a733ff987e5118112021108520a40a855c0127804aa213e0012b030f17410a088a37988d6286b03a088a5a2284863bd84c785118112021108520a40a85588127804aa213e00187289488bd6e2340680c2958d483452d0320479c4e097538445118112021108520a40a85548127804aa213e0004b7b0e430c2a425d003625091e513a0831dab0315148e9c46c5118112021008520a40a855c8127804aa213e0014d59c081b88f2c0d1485822190a805f11b1c53a560135f8c485118110021108520a40a855c8127804aa213e0014119dec89a05491005b84d5a5a203071395ca419e1811a6c435118102021108520a40a855c8127804aa213e00000000000000000000000000000000000000000000000001bfe5118102021108520a40a855c8127800aaa13e001a0309eb80e2471501624ea4ada788d801142f3214e240694d45118102021108520a40a855c8127800aa213e0006b7b0e50904a425d003626091e513a0831da062a2958dbdd755118102021108520a40a85548127804aa213e000000000000000000000000000000000000000000000000023fe5118102021100520a40a855c8127804aa213e00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "85118112021108520a40a855c8126804aaa1be10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "75118112021108520a40a855c8127804aaa13e10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "85118112021108520a40a855c8127004aaa17e10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S048.C013
