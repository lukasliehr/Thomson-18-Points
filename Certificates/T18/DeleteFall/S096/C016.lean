import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 196724 through 196731 of forest segment 96 (4 roots,
walk cost 331). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S096.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1100b80950d6231daf616240c08e28d2b644c7101487b55d84c491411a023140560a00e8289e011c2580008b880000000000000000000000000000000000000000000000023fe491411a023140560a00e8289e01143580008b88000000000000000000000000000000000000000000000001ffe491411a023140560a00e8289e001c3580008b880000000000000000000000000000000000000000000000023fe4910102023140560a00e8289e011c24a3855400"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7491411a023140560a00e8289c011c25ab80703084914112022140560a00e8289e011c35ab81550074910112023140560a00e8289e011c35ab855400"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6491411a023140560a00e8289e011c358100ab88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S096.C016
