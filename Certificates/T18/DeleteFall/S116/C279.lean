import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239580 through 239582 of forest segment 116 (3 roots,
walk cost 516). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C279
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "a44b0e008d485be2e819a228cc40b8e97a1a28c1405b0f140d69d430a020140540200eaa8ca001f00079015281d043471629e9388c0090ab6413172c0a43ce5089a61912a00869d430a020140540200eaa88a201f00079015280044862b2a87013cee434cc6a0c41018a78ca15c12774563c7f69d430a020140540200eaa88a201f000790142814f42cd183927104650308d62e0a009d14bd0d204a730cdac8669d430a020140540200e8a88a201f00079015280264022d2b8ef1406a4ac8c6990a600441bd30584a78b80e87b69d430a020140540200e2a88a201f0007901528190519116bd692902301c4e641405c52f4344e3988128fc201169d430a020140500200eaa8ca201f000790152808013106284695aa0e7b62709464138e64340c5c52f5411bc6769d430a020140500200eaa8ca201f00079015080e628a2f4382d0306b225506818a4188112e3078cae49dbf47a69d430a020140500200eaa8ca201f000790052810e8096d3b1f14a8652040643d30629a63c56020cae106ecc3769d430a020140500200e2a8ca201f00079015281af3b0708a5c8308a00ac8a5b2098b840521e7285a61913902a695430a020140540200eaa8ca001f00079015280ac391f15b4ce0a00912870601a854162219e98b8233941b084695430a020140540200eaa88a201f00079015280c74348208de972a2b8158028d277048643e111354c58081c4129d430a020140540200eaa8ca001f0007901528"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d430a020140540a00eaa8caa09c001f801818869d430a020140540a00eaa8caa09c0017900a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d430a020140540200eaa8ca209f0007901528"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C279
