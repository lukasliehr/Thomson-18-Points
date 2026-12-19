import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 316658 through 316667 of forest segment 154 (8 roots,
walk cost 722). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C054
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "1bfe499450a120108540a8aa40e8a825400154685201f0608c53b90d49143881611c22a43c253a56d6188e0090b05e499450a120108500a8aa00ecaa2d4001540124817101e09729a460cc22a02f8340b49e2a609c51a0c40bd3a87b499450a120100500a8aa00ecaa2d4001541124815121902825e3701a55858782d27284715340e23d0c118eb03e499450a120100500a8aa00ecaa2d40015410a4820f289cc4452b5186121c0d5460d031074ac4678cae2072fc2f499450a120100500a8aa00ecaa2d40015401a48000000000000000000000000000000000000000000000001ffe499450a120100500a8aa00ecaa2d40005401a4817101e09729a460cc22a02f8340b49e2a609c51a0c40bd38c7b499450a020108500a8aa00ecaa2d4001541124819112565819e1681c33910a82d253c5a07046a6088f41946cc3499450a020108500a8aa00ecaa2d40015411208000000000000000000000000000000000000000000000001ffe499450a020108500a8aa00ecaa2d4001540124820a4016d2c48f1b8474982c54506601b01bc825a4e50bb1605a499450a020100540a8aa00ecaa2d40015410a48128505ed340f11300b1948e429a06188f8c12b104677172cc85499450a020100500a8aa00ecaa2d40015411a4815121902825e3701a55858782d27284715340e23d0c11ab68ed499450a020100500a8aa00ecaa2d40015410a480000000000000000000000000000000000000000000000023fe499450a020100500a82a00ecaa2d40015410a481a60218a82de5710e30a45102d278b54c138b0418811bd6383e4994502120100500a8aa00ecaa2d4011a4015480ac238c26862080de95a14749cae5c0612080d8bccc5208d115499410a020100540a8aa00ecaa2d40015410a48"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84994502120100540a8aa00e9a02d4015f42952074994502120100540a8aa00e8a82d4015f468520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64994502120100540a8aa00edaa2d4015a401548"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6499450a120108540a8aa00edaa2d40015411248"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6499450a120100540a8aa00edaa2d40015411a48"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "8499450a120100540a8aa00edaa2d40117410a087499450a120108540a8aa40e9a02d401154295207499450a120108540a8aa40e8a82d40115468520"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C054
