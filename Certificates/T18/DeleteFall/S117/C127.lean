import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 240760 through 240760 of forest segment 117 (1 roots,
walk cost 53). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S117.C127
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1242ad107b467019811454e13160515c18b5067c12321efe48a491410a021140540200eaa88a82c2868520ab8000000000000000000000000000000000000000010aa8207c3ff489410a021140540200eaa88a82c2868520ab8000000000000000000000000000000000000000010aa8207c3ff489410a021140540200eaa88a82c2868500ab8000000000000000000000000000000000000000070aa82022fff489410a021140540200eaa88a82c2848520ab8000000000000000000000000000000000000000010aa8207c3ff489410a021140540200eaa08a82c2868520ab8000000000000000000000000000000000000000010aa8207c3ff489410a021140540200e2a88a82c2868520ab8000000000000000000000000000000000000000010aa8207c3ff489410a021140540200caa88a82c2868520ab80009430b10bd4258da4338f0601422b8e983c23690c85c7d8090489410a021140500a00eaa88a82c2868520ab8010550d3123d67619c1034506014511d2f6c50682dc120cf419f489410a021140500a00eaa88a82c2868120ab8000000000000000000000000000000000000000010aa8207c3ff489410a021140500200eaa88a82c2868520ab8000000000000000000000000000000000000000010aa8207c3ff489410a021140440200eaa88a82c2868520ab8000000000000000000000000000000000000000010aa8207c3ff481410a021140540200eaa88a82c2868520ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8499410a021140540a00eaa88a82c2868520ab90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S117.C127
