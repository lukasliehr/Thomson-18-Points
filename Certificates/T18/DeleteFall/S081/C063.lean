import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 166134 through 166139 of forest segment 81 (3 roots,
walk cost 241). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C063
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "892b9907c50b3a8231180d5316e03506824e27c483287b1c1f495c11a021140500a00e82942a224212b84a8101e3714e020968625b051a210922f29d23321a272e0a03175110495c11a021140500a00e82942a220212b84a8100072c54c699c1789234408b708e95b00d28e0a7848644510906495c11a021140500a00e80942a224212b84a8100000000000000000000000000000000000000000000000013fe095c11a021140500a00e82942a32421a984a8101e182500209475998e2c5a313e24094e9735061ac0a83163d09095c11a021140500a00e82942a224212b84a810"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8495c11a021140520a00e82942a37421a9000b888495c11a021140520a00e82942a37421a1002b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c11a021140500a00e82942a32421af84a810"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S081.C063
