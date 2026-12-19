import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 195622 through 195681 of forest segment 95 (9 roots,
walk cost 157). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C105
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨8,hex% "8491410a223140560a00e8289a02d5c23c20a02884914102222140560a00e8289e02d5c155023c2084914102222140560a00e8289a02d5c15502bc2084910102223140560a00e828df82c0c55400aa9084910102223140560a00e8289c02d5c554027c2074910102223140560a00e8289e02d5c554023c208490410a223140560a00e8284782d5c5c000f0288490410a223140560a00e8284f82d5c5c000e028"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8491410a223140560a00e8289a02c082bc20ab90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S095.C105
