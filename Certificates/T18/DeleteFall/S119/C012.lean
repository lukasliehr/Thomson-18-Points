import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 243972 through 243994 of forest segment 119 (8 roots,
walk cost 663). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1a640deb2b0900444e0a4ea321a48a98013c305a5c519c84cf8499410a023140560a00e2a88a8302118280aa080000000000000000000000000000000000000000000000023fe499410a023140560a00e2288a830211aa80a8400000000000000000000000000000000000000000000000023fe499410a023140540a40e2a88a8302118280aa08000000000000000000000000000000000000000000000001ffe499410a023140540200eaa88a834214ad000b80000000000000000000000000000000000000000000000001bfe489410a023140560a00e2a88a8342158280aa080684bc2c59d4280224695c629dc11b1697c1401122869a9ec38481410a023140560a00eaa88a8342158280aa080684bc2c59d4280224695c629dc11b1697c14011228698fc4e2481410a023140560a00eaa88a8340158280aa080853344a7a5c38022159d8829d697046c5004f8450d21b40c66481410a023140540a40eaa88a8342158280aa0814540de66acf1140090b88c419a25815123d2c805c719547ca0481410a023140540a40eaa88a8340158280aa081c122cf02986f6200d145491311121dc1019aa5bd238143f19f481410a021140560a00eaa88a8342158280aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7499410a022140540a00eaa88a834215aa011788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8499410a023148560a40ea288a834215aa00a8407499410a023140540a00eaa88a834215aa010788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "6499410a023140560a40ea088a834215aa80aa407499410a023140560a40ea288a834215aa80a840"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7499410a023140560a40eaa88a8342158280aa08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8499410a023140540a00eaa88a834215ad000b881499410a023140540a00eaa88a834215ac000f88"⟩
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
end Thomson18.Deletion.Images.Fall.S119.C012
