import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 193341 through 193341 of forest segment 94 (1 roots,
walk cost 176). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S094.C037
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "23fe495430a223140540200e828ca8254100b8025082230a1cc5b482814ef4a8c089c8d531621b8a132608780e69b3495430a223140540200e8288a8354100b8025080000000000000000000000000000000000000000000000023fe495430a221140540a00e828ca8354000b8025080000000000000000000000000000000000000000000000023fe495430a221140540a00e828ca825410238025080000000000000000000000000000000000000000000000023fe495430a221140540a00e828ca8254100b8025080000000000000000000000000000000000000000000000023fe495430a203140540200e828ca8254102b8025080000000000000000000000000000000000000000000000023fe495430a203140540200e8288a8354102b8025080000000000000000000000000000000000000000000000023fe495430a201140540a00e828ca8354002b8025080000000000000000000000000000000000000000000000023fe495430a201140540a00e828ca8254102b802508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495430a223140540a00e828ca8354102b812508"⟩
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
end Thomson18.Deletion.Images.Fall.S094.C037
