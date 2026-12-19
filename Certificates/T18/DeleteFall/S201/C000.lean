import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 411692 through 412371 of forest segment 201 (10 roots,
walk cost 378). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S201.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "23fe691410a029100420595201d40954021ab00aa100090acef40983812256a9c629d811a5c282da02190a7c4284c4689410a029100420d95200d40944124ab00aa10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8699410a021110420f80281d00995505ab0454a086954302320118400f80281d009b5401570454a0849d4302320118400f15281d009f4042a8015700849d4302120118400f15281d009f4042aa0157006699410a029100420d95201d40954125ab00aa10849d4302128108400d15201d4095552680a15700"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699410a128100400f15201dc0155525a8011f00"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "869d410a029100400f15201dc0154121af00aa10869d410a029100400f15201dc0155521a8010f088699410a029100400f15201dc0155525a8010f08"⟩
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
end Thomson18.Deletion.Images.Fall.S201.C000
