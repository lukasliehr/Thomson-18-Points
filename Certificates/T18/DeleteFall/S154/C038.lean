import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 316612 through 316622 of forest segment 154 (4 roots,
walk cost 491). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C038
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "23fe4990502120108540a8aa40e8a80d405550284200c38050d3b84f0448a4acac33d0a600441b5710960971cbbc834990502120108540a8aa40e8a80d40455468420066681514ac8c2b8283bc50600467a14d590703a6212bb0b8844990502120108540a8aa40e8a80d4045544852010180ccc3ac5103c89538ad43cc2031432456d095c981da986a4990502120108540a8aa40e8a80d404544685200297022c540af234674184b6a90f3300b80c8249ca18baf51144990502120108540a8aa40e8a80d4045446842010180ccc3ac5103c89538ad43cc2031432456d095c981f36d524990502120108540a8aa40e8a80d4045444852010180ccc3ac5103c89538ad43cc2031432456d095c981e5c63b4990502120108540a8aa40e8a80d404544085200000000000000000000000000000000000000000000000023fe4990502120108540a8aa40e0a80d404544485200000000000000000000000000000000000000000000000023fe4990502120108540a8aa40a8a80d404554684200000000000000000000000000000000000000000000000023fe4990502120108540a82a40e8a80d404544485200000000000000000000000000000000000000000000000023fe4990502120108540a0aa40e8a80d40454448520000000000000000000000000000000000000000000000001ffe4890502120108540a8aa40e8a82d40455468420066401715308d2b8293bc5060046429ab23c703a6212bb0c0844890502120108540a8aa40e8a82d404554485201486444048606795cb391a3724e50bc915c0683080d5314b86b4890502120108540a8aa40e8a82d404544685200000000000000000000000000000000000000000000000023fe4890502120108540a8aa40e8a82d40454468420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "74990502120108560a8aa40e8a82d4055506852074990502020108560a8aa40edaa2540555050a10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74990502020108540a8aa40edaa2540555450a10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "64990502120108540a8aa40e8a82d40555468520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C038
