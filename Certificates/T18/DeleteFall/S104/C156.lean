import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214590 through 214594 of forest segment 104 (5 roots,
walk cost 480). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C156
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "17fe4994502020140540a40e8a89aa0d540550140881713a4065060278dc8611a5824e508e2b711ec008c8537940574994502020140500a40e8a8caa2d501550101881713a4065060278dc8611a5824e508e2b711ec008c853793c574994502020140500a40e8a8caa25541550101882112184f721a360165485478458b49ca11a80e23d0d11b4fd0d4994502020140500a40e8a8caa0d501550101881713a4065060278dc8611a5824e508e2b711ec008c8537948574994502020140500a40e8a85aa2d501550101881713a4065060278dc8611a5824e508e2b711ec008c8537944574994502020140500a40e8a85aa25541550101880000000000000000000000000000000000000000000000023fe4994502020140500840e8a8caa25541550101880a4609e60b4111c14859d2e419a053c650904c8c0ee5a76c4574994502020140440a40e8a89aa25541550101881ee33009411a58860750963396304b82362c8f428023376bc3c4994502020140440a40e8a89aa0d540550141880000000000000000000000000000000000000000000000023fe4994502020140440a40e8a89aa0d54055014108103606092381112ce56a8cf4340a1bcc2644a122e07725e29284994502020140440a40e8a89aa0d54055014088"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "74990502020140540a40e8a8daa2d5454180550884990502020140540a40e8a89a02d5455582952084990502020140540a40e8a88a82d54555868520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74994502020140540a40e8a8daa2d54055014188"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74994502020140540a40e8a8daa2d54155010188"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C156
