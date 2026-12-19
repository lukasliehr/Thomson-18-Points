import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 85418 through 85444 of forest segment 41 (8 roots,
walk cost 435). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S041.C055
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "1860292e8351112c2438caf42c0c544ce6a470090472be3986a119050a021108520a40a855455368045204aa080000000000000000000000000000000000000000000000023fe119050a021108520a40a855455368045204aa00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7519050a021100520a40a85545536825f0012a888519050a021100520a40a85545536824f0013a888519050a021100520a40a85545536825d001aa88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7519050a021108520a40a855455368255a04a8087519050a021100520a40a85545536824f8011a88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6519050a021108520a40a855455368255204aa08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7519050a021108520a40a85545536824e0017a087519050a021108520a40a85545536825d200aa08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S041.C055
