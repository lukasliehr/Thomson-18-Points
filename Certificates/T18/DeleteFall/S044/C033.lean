import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 90589 through 90589 of forest segment 44 (1 roots,
walk cost 66). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C033
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "70b94f340b1234686244b4298e30c0d1120b49ca17c4028863198312120108520a40a85545520284a11454100060b131540af22c677204d62903038cb6889049ca17c4371983198312120108520a40a85545520204a11454100862a13063d6e51c6168811031481ad276b8d07c4a220659ca43198312120108520a40a85145520284a11454100000000000000000000000000000000000000000000000013fe3198312120108500a40a85545520285a114541020658da260224715e90a1474c4a76ade120810321cc1a8850be3198312120108500a40a85545520285811454101a560a095aa23781c121cc84b4e58bd6a6004180d0e218185003198312120108420a40a85545520284a1145410000000000000000000000000000000000000000000000001ffe3198112120108520a40a85545520285a1145410000000000000000000000000000000000000000000000001ffe2198312120108520a40a85545520285a1145410"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "87198312120108520a40a85555520285a1145410"⟩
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
end Thomson18.Deletion.Images.Fall.S044.C033
