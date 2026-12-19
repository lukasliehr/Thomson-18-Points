import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 216065 through 216067 of forest segment 105 (2 roots,
walk cost 530). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C150
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe4914502020140540a40e8a88a8255415486a5000000000000000000000000000000000000000000000000017fe4914502020140540a40a8a88a8255415586a50002c501d1340af2206959c4d6290d0406f2184b49ca18bb360404914502020140540a40a8a88a8255415586a1201cc23c45301a38a20959d41395d14c0612184b63d0d02bef4384914502020140540a40a8a88a8255415584a520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74914502020140560a40e8a89a02d5415502b520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74914502020140540a40e8a88a82d5415586a520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S105.C150
