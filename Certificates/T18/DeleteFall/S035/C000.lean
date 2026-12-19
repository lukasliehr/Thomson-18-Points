import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 71682 through 71693 of forest segment 35 (2 roots,
walk cost 66). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S035.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "4951dc3680a40c4d07ad0c3106d5804f805c54a1913aa10889495430a322110140a80a0069d000f005c2007d0202234e84c4aa1bd8e58406544c4714685b1a04bcf0106b25c0495430a322110140a80a0069d000f005c2003d0000000000000000000000000000000000000000000000001ffe495430a322100540a80a0069d000f02542007d0023538c84c4ab141af610075188e28d0f5b00d48a0788442491495430a320110140a80a0069d000f025c2007d012e0b540588857c51030cec310f07016d894234244a7b0c80904954302322110540a80a0069d008b005c2007d01a41a80e118a74416f485910188c884ae19d0a4c1eb136a11a94954302322110540a80a0069d008b005c2003d014709002641a9899e8595c33a8a14ac71412061380c7b4fe48f4954302322110140a80a0068b80af04a82007c014709002641a9899e8595c33a8a14ac71412061380c7b4fe08f4954302322110140a80a0068b802f04a82007d014709002641a9899e8595c33a8a14ac71412061380c7b5fd1b64954302322110140a80a0068b802f04a82007c01c2214e84c1aa8b1e0584663a8b1498685b1a073c30112ef1ad4954302322110140a80a0068b802f04a82003d0000000000000000000000000000000000000000000000001ffe4954302320110540a80a0069d008b025c2007d0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84954302322110540a80a006cb80af04a82007d08495430a322110540a80a0069d008f025c2007d0"⟩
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
end Thomson18.Deletion.Images.Fall.S035.C000
