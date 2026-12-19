import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 326909 through 327020 of forest segment 159 (4 roots,
walk cost 359). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S159.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "23fe7994112020140520a0a8854541085015504a8100000000000000000000000000000000000000000000000023fe7994112020140420a0aa854541085015504a810000000000000000000000000000000000000000000000001bfe791c112020140520a0a8854541685015504a8100000000000000000000000000000000000000000000000023fe791c112020140520a0a8854541605015504a810000000000000000000000000000000000000000000000001ffe7914112020140520a0a8854541685015504a8100000000000000000000000000000000000000000000000023fe7914112020140520a0a8854541605015504a8100000000000000000000000000000000000000000000000023fe7914112020140420a0aa854541605015504a81016033d0e1346c244b00a547311cc522211340f29d2b1c3b790e7194112020140520a0a8854541685015504a8100e40c58a1a5a8740af02cc2718874b44c522212c16078fc1e447114112020140520a0a8854541685015504a810"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8711811a121148520a0aa85554134014e00178088711811a121148520a0aa85554134014e80158088711811a121148520a0aa85554134014a8055808"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "1799c112020140520a0aa855541685015504a810"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S159.C018
