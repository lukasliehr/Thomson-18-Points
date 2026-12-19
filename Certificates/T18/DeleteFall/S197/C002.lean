import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 403841 through 403922 of forest segment 197 (11 roots,
walk cost 296). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S197.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "7499410a020100400e852aa900fb6845aa0117088499410a020108400e852aa900fb6845aa01170074994102020108400e852aa900fb6845aa01570074990102020108420e852aa900fb6845aa055500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "869d411a021100420e852a0900fb2801ab00aa4076994112120108400e852aa900fb2805a8015700749d4302120108400e852aa900fb684143005508849d4302120108400e852a0900fb68415700aa40749d4102020100420e852aa900fb6841ab015500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "869d4312120100400e852aa900fb28015a001708869d4312120100400e852aa900fb28014a005708"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S197.C002
