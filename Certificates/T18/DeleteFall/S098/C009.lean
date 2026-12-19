import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 201250 through 201254 of forest segment 98 (4 roots,
walk cost 146). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S098.C009
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "10678c82501258b60e0b0eb395e43080b4c430435cc1a91e9314890502023108560040e8a9007a6a04aa055400"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "84994502022108560840e8a9007b6a05aa01550074990502022108540840e8a9007b6a05aa05558064990502022108560840e8a9007b6a05aa05550064990502023108560840e8a9007b6a05aa055400"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S098.C009
