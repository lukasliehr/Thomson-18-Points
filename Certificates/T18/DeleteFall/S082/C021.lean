import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 168276 through 168282 of forest segment 82 (4 roots,
walk cost 420). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S082.C021
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1bfe49d450a221140500a00e82942a26810aa810588000000000000000000000000000000000000000000000001bfe49d450a221140500a00e82942a26810aa0105880000000000000000000000000000000000000000000000023fe49d450a221140500a00e82942226810aa0105880000000000000000000000000000000000000000000000017fe49d450a221140500a00e82902a36810aa8105880000000000000000000000000000000000000000000000017fe49d450a221140500a00e82902a36810aa01058820a005af3c50c12c654988e545806a0d01a562204a773deac6249d450a221140500a00e82842a26810aa8105880ed2160c3442f038681292b53506830020922b73ca349e6714849d450a221140500a00e82842a26810aa0105880000000000000000000000000000000000000000000000023fe49d450a221140500a00e82842a26810a88105880000000000000000000000000000000000000000000000023fe49d450a221140500a00e82842a26810a28105880000000000000000000000000000000000000000000000023fe49d450a221140500a00e82842226810aa8105880000000000000000000000000000000000000000000000023fe49d450a220140500a00e82942a26810aa0105880000000000000000000000000000000000000000000000023fe49d450a220140500a00e82842a26810aa8105880000000000000000000000000000000000000000000000023fe49d450a220140500a00e82842a26810aa010588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d450a220140500a00e82942a36811aa011788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d450a221140500a00e82942a36810aa818588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "749d450a220140500a00e82942a36811aa811588849d450a220140500a00e82942a36810aa819588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S082.C021
