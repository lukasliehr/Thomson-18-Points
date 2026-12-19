import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 340378 through 340378 of forest segment 166 (1 roots,
walk cost 102). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C092
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "1230c1b12ac0a13d06238ec638c2681488942458e077a45dc115190502021148520a8aaa049d026a815c00482802221a0d521271b00b7c4ae134606188b4a90e0bcf08977a80f5190502021148520a8aaa049d026a805e0048280a4119117c12b1b0075342e62960119034b48e8c0ef0977a80f5190502021148520a8aaa049d026a215c0048281cd5208159a27809e36012549cb180d6f0b90a03486608a88085190502021148520a8aaa049d026a205e0048280a4119f14ac6c03428538f0601a2321435902e8c12f29e8c0265190502021148520a88aa049d026a805e004828000000000000000000000000000000000000000000000001bfe5190502021148520a88aa049d026a215c0048281ed5a4072198e8a2032894139628825e17198a1ac82035cc8365190502001148520a8aaa049d026a815c0048281ed5a4072198e8a2032894139628825e17198a1ac82035cc4365190502001148520a8aaa049d026a805e004828004309ca8ada32a42863cf05804d48d4c3102f3c10e2c47547f5190502001148520a8aaa049d026a215c00482814b6a4c2281838a20e21de1394247a6117184d58d0c029cc8365190402021148520a8aaa049d026a815c0048280e62096f639a82a4238a8101818a4ada2322303bc8e2847547f5190402021148520a8aaa049d026a805e00482814b6a4c2281838a20e21de1394247a6117184d58d0c029cc4365190402021148520a8aaa049d026a215c004828000000000000000000000000000000000000000000000001bfe5110502021148520a8aaa049d026a805e0048280e22196e53c680342c4c4b01014c311ab1a22e0bd3029e8c0265110502021148520a8aaa049d026a215c004828"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "75190502021148520a8aaa049d026aa15e004828"⟩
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
end Thomson18.Deletion.Images.Fall.S166.C092
