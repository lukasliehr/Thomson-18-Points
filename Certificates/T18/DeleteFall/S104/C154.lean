import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214583 through 214583 of forest segment 104 (1 roots,
walk cost 164). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C154
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1e8624110accd38dc520a0a6062543d40740e920cc25b446c8c4890502020140560a40a8a81aa0d5455505c020000000000000000000000000000000000000000000000001bfe4890502020140520a40e8a85aa0d5455505c00016d3a80848dc27860661624094e980e2e5b1e410148336774664890502020140520a40e8a84aa0d5455505c02012042a27330ad2386f0c04b688864280e8bd8b49ca11c2780c14890502020140520a40e8a84aa0d5055505c02010f130a350201899a74adc43a6012b84b1c4866818f42be382f4890502020140520a40e8a84aa055455505c0300c37056f24011130ed4950a4298f219a0184b112e07726ea1854890502020140520a40a8a84aa0d5455505c0200c37056f24011130ed4950a4298f219a0184b112e07726ea5854890502020140520a40a8a84aa055455505c0301903a406505e270da8592250c1272c46b711ec008c85360ed304890502020140500a40e8a85aa0d5455505c00012813c6a2022e834e50b0cb49dc83080c8c0a122daf1a8d308e4890502020140460a40e8a81aa0d5455505c020000000000000000000000000000000000000000000000001bfe4890502020140460a40e8a81aa0c5455505c02003101da258de4815065392c81d2268163095c43214c8bdb145c4890502020140460a40e8a81aa055455505c0300c450a0d4386f02c274b0b10350a608cf1ac910c12e29fb410d4890502020140460a40e8a81aa0554555054030091028e5705e280d696a18681d2b184ae209a0644c853f45d5a4890502020140460a40e8a81aa015455505c030"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74890502020140560a40e8a85aa0d5455505c030"⟩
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
end Thomson18.Deletion.Images.Fall.S104.C154
