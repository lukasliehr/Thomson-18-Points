import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 340087 through 340088 of forest segment 166 (2 roots,
walk cost 554). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "16c7094482223680e1794c94ac6f3c22d028a11310e21928473519050a021140520a8ab8149d40a9045404044816c3854380a20711a57a4c84ac672c22d101e12198a722d8c6a519050a021140520a8ab8149540a9145404044816c7094482223680e1794c94ac6f3c22d028a11310e218d5c73519050a021108520a8ab8149d40a9045404044818d3856388a00791c5428c95a4e5845a200de12198a7227bc83519050a021108520a8ab8149540a914540404480000000000000000000000000000000000000000000000023fe519050a021108520a8ab81495402914540404480645c04d0b0112bd4833927438c2629e5090033c22d5a62f04e519050a021108520a8ab2149d40a904540404480000000000000000000000000000000000000000000000023fe509050a021108520a8ab2149540a91454040448"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7511040a021148520a8aaa048d40a914d546a060"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6519050a021148520a8aba149d40a91454040448"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S166.C015
