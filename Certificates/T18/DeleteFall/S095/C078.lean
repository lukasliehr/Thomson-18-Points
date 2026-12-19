import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 195236 through 195237 of forest segment 95 (2 roots,
walk cost 96). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C078
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "702e820327ff495450a223140540200e8289a00d200b4202f8008a3ba23015106a4cb605e26a02e38c90325e55458012ed0092495450a223140540200e8289a00d200b4202790000000000000000000000000000000000000000702e820327ff495450a223040540a00e8289a00d200b4202f80000000000000000000000000000000000000000702e820327ff495440a223140540200e8289a00d200b4202f8014923a2012c30330ed415e36a02e2195180ca713c0b4b06b1c5495440a223140540200e8289a00d200b42027900000000000000000000000000000000000000000000000017fe495440a223140500a00e8289a00d202b0202790000000000000000000000000000000000000000702e820327ff495440a223040540a00e8289a00d200b4202f80024580f07a18d8b86a2a4463b166425e4129a01c0a18ba4b5ae495440a223040540a00e8289a00d200b4202e90024580f07a18d8b86a2a4463b166425e4129a01c0a18ba4adae495440a223040540a00e8289a00d200b4202790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8495450a223140540a00e8289c00d7c2342050286495450a223140540a00e8289a00d202b4202f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S095.C078
