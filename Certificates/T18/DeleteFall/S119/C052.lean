import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 244496 through 244550 of forest segment 119 (11 roots,
walk cost 452). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C052
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "13fe699010a023140540a00e2a8ca80c1c55000aa100000000000000000000000000000000000000000000000023fe699010a023140540a00e2a8ca80c1c55000aa00182311ea4acb00446d0a0ee321a02454c5882f4b8b019d9e118699010a023140540a00e2a8ca80c1c550002a100000000000000000000000000000000000000000000000023fe699010a023140540a00e2a88a80c1c55000aa1020a581cc334b123c6848447444cd531f01900b49ca11394d105699010a021140540a00e2a8ca80c1c55000aa1006f62151201a2394cb4b830602024bc8d1b8e532e280a8fe9b5689010a023140540a00eaa88a82d08550002b8004b69d9128d203290e0bc90600447b606495c7585511a0e89b66890102023140560200eaa88a82d08554002b8010c53531105c679e0400d65614e97402f6c4c80104b50d759ab6890102021140560a00e2a8ca82c1c55400aa00008525b122dec3b8c28142360d266a14f740e512c040c7545ab6890102021140560a00e2a8ca8241c55400aa1010b209a609d4e63c118146920cc869e090454c13c2e594141bc6890102021140540a00eaa8ca82d08554002b800000000000000000000000000000000000000000000000023fe6890102021140460a00eaa8ca82d08554002b800000000000000000000000000000000000000000000000023fe289010a023140540a00eaa8ca82d08550002b800000000000000000000000000000000000000000000000023fe2890102023140560200eaa8ca82d08554002b800000000000000000000000000000000000000000000000023fe2190102023140560200eaa8ca82d08554002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "6699010a023140560a00eaa8ca82d08550002b908699410a023140560a00eaa8ca80d08580102b908699410a023140560a00eaa8ca82c1410190aa1086990102022140540a40eaa8ca82c1455580aa10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699010a023140560a00eaa8ca82c1c55000aa10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "86990102023140560a00eaa8ca82c0855400ab9066990102023140560a00eaa8ca82d08554002b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "7699410a023140560a00ea28ca82d480a8400b908699410a023140540a00eaa8ca82c0810510ab907699410a023140540a00eaa8ca82d08105102b9066990102023140560a00eaa8ca82c1c55400aa10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C052
