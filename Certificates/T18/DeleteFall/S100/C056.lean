import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205212 through 205226 of forest segment 100 (6 roots,
walk cost 319). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C056
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "101025b1838ef32cac50c4462d0a690c3745272804183ebd9c2695c700120148500a0068a90aa35000528015880e96060e6911132ca01a84f4340c5bcc2826272a861713a91b4695c700120148500800e8a90aa3500052801588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "8695c702120148500a00e8a94aa35001428055888695c702120148500a00e8a94aa35001438055087695c702120148500a00e8a94a235001578015208695c70a120148500a00e8a94aa35001128015888695c702120148500a00e8a94aa3500007815608"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6695c702120148500a00e8a94aa3500152801588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C056
