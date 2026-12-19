import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 85396 through 85396 of forest segment 41 (1 roots,
walk cost 355). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S041.C045
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe5190502021108520a40a855455368255204a808000000000000000000000000000000000000000000000001bfe5190502021108520a40a855455268255204a8080000000000000000000000000000000000000000000000023fe5190502021108520a40a855055368055c04a8000000000000000000000000000000000000000000000000023fe5190502021108520a40a855055368055204a80822223cad338280406a3ad2c899ca600440a06b6bcb049f68caa1190502021108520a40a855455368055c04a8000000000000000000000000000000000000000000000000023fe1190502021108520a40a855455368055a04a8001a553c671180e241710a588219c8884af1018a81dab1a4880991190502021108520a40a855455368055804a8080000000000000000000000000000000000000000000000023fe1190502021108520a40a855455368055804a800"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "75190502021108520a40a855455368255e04a808"⟩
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
end Thomson18.Deletion.Images.Fall.S041.C045
