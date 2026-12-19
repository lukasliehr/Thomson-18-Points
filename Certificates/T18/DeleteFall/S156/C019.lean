import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 320285 through 320424 of forest segment 156 (10 roots,
walk cost 384). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S156.C019
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "22d2ad2260e00785c621d488a4e582dc16804478d4c320480484990502120108540a8aa40eda82d404504015080000000000000000000000000000000000000000000000017fe4990102122108540a8aa40eda82d404504015081a74c02430183729f112d05238a78a4467860b031036a9db8854910502122108540a8aa40eda82d404504015080000000000000000000000000000000000000000000000023fe4910502120108540a8aa40eda82d40450401508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "84910502023108560a8aa40eda815015aa0554008491450a122100540a8aa00eda815015a8011f4084914502122108540a8aa00eda815015a801574084914502122108540a8aa40eda815015a8015540"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "84954702122100540a8aa00eda8150115a0017488495470a122100540a8aa00e9a0150011f4294308495450a022100540a8aa00eda815011bc000f488491450a023100560a8aa40e9a015005aa42943074914502022108540a8aa40eda815015aa015540"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "64990502122108540a8aa40eda82d40550401548"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S156.C019
