import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 189300 through 189305 of forest segment 92 (6 roots,
walk cost 530). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S092.C104
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "13fe4954702320140500a40e8289a8020c2a50055100285022f4c04c19c865b4ae6a9801206f5c0c4094e98b90e01a4954702220148540a00e8289a80aa422500a4281446bc2819d267162b60202285c778c914b1483416068b991614954702220148540a00e8289a80aa42250084280000000000000000000000000000000000000000000000023fe4954702220148540a00e8289a80aa420500a4280000000000000000000000000000000000000000000000023fe4954702220148500a40e8289a8020c2a50055100000000000000000000000000000000000000000000000023fe4954602220148540a00e8289a80aa422500a4280000000000000000000000000000000000000000000000023fe4954502320148500a40e8289a8020c2a50055100000000000000000000000000000000000000000000000023fe4954502320140500a40e8289a8020c2a50055100000000000000000000000000000000000000000000000017fe4954302220148540a00e8289a00aac23500b028"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74954702320148540a40e8289a80a0c2a5205510"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64954702320148540a40e8289a80aac22500a428"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "84954702320148540a40e8289a00a0c2b520551064954702320148540a40e8289a00aac2b500902884954702320148540a40e8289a00aac23520a028"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "64954702320148540a40e8289a00aac23500b028"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S092.C104
