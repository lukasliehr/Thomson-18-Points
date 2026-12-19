import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103488 through 103491 of forest segment 50 (3 roots,
walk cost 649). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C051
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe7118312120108500ac0a8549544d08402a455100000000000000000000000000000000000000000000000017fe7118312120108500ac0a8549544508402a455101897a8a1721b12406b38046419eb4c48e8286069ca1608bc46f7118312120108500ac0a8549540d08402a4551002e2b46f2401112cec520c942990710c3008a17ada78a7d4c807118312120108500a40a8549540d08602a455100000000000000000000000000000000000000000000000023fe71183121201085008c0a8549544508402a455100000000000000000000000000000000000000000000000017fe6118312120108500ac0a8549544d08402a455100000000000000000000000000000000000000000000000023fe6118312120108500a40a8541544d08602a4d4100000000000000000000000000000000000000000000000023fe3118312120108500ac0a8549540d08402a45510"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118312120108500ac0a8549544d08602a4d510"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "87118312120108500ac0a8549546d08602a45510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77118312120108500ac0a854d0549a80aa24f010"⟩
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
end Thomson18.Deletion.Images.Fall.S050.C051
