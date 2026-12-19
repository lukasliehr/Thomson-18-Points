import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214495 through 214501 of forest segment 104 (3 roots,
walk cost 548). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C131
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "23fe4990502020148460a40e8a89a00d504550215200000000000000000000000000000000000000000000000023fe4990502020148460a40e8a89a00d504550214200a27120c3343103c693a90b434cf530022046b8b8b049f5a45f4890502020148540a40e8a88a82d50555068420000000000000000000000000000000000000000000000001bfe4890502020148540a40e8a88a82d5045586852010069e0522c7113c2e624ca434c478d40145c162d272c0e24354890502020148540a40e8a88a82d5045586842002a401b15c0af238674984c62906681701bc8249ca18bb9b5864890502020148540a40e8a88a82d504548684200e05b1e90a8d02c48d13868321a2239ea60229394235c24b0334890502020148500a40e8a88a82d5055506852014d33c08489c18960b39183395c9804915b06f3080a436fac7b4890502020148500a40e8a88a82d50455868520000000000000000000000000000000000000000000000001bfe4190502020148540a40e8a88a82d5055506852010150e2c32cf013c092b88d6a0c20314f2452b185c7817754234190502020148540a40e8a88a82d50555048520000000000000000000000000000000000000000000000001bfe4090502020148540a40e8a88a82d5055506852010168e0b2b09103c4e324ea434c47a980144235a5c581f6a96d4090502020148540a40e8a88a82d505550485200000000000000000000000000000000000000000000000023fe0890502020148540a40e8a88a82d50455868420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64990502020148560a40e8a89a02d50555029520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74990502020148560a40e8a8daa2d50541005508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74990502020148540a40e8a88a82d50555868520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C131
