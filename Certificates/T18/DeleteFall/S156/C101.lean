import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 321199 through 321204 of forest segment 156 (6 roots,
walk cost 751). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S156.C101
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "261b0e8789c96a8ab04490101693b886431b0285ea88c410014914502022108540a8aa00e9e82d5005541424812e01dea88d846950612c30581b03a44c895c4321430bd16c064914502022108540a8aa0069e82d500554142480c7209b07312b428232bc110304b6a90649e111bc8e28569c6e4914502022108540a8aa0069e82d50055414240000000000000000000000000000000000000000000000001ffe4914502022108540a8aa0069e82d500554102481075b464124ca715ec8062008ca7711e854609331ab102e647b4914502022108540a8aa0069e82d500554042480a65098f6acf00a00923871021825b54f2193088c2e3949cc4e4914502022108540a8aa0069e82d5005501424812e019ea88d846950112cf0581b03a44c8942e3214323cce0244914502022108540a8aa0069e80d50055414248000000000000000000000000000000000000000000000001ffe4914502022108540a8aa0061e82d500554142480ac129a6886075a08903c6e5a4406c0ee2190c8942f50dd50834914502022108540a0aa0069e82d500554142480000000000000000000000000000000000000000000000013fe4910502022108560a0aa40e9e02d501550214201910a163811e0709a72a4ca82d272c5a0138811a9867a2a204b4910502022108540a8aa0069e82d50055414248000000000000000000000000000000000000000000000001ffe4910502022108540a8aa0069e82d50055414240149638811950679e0d58a20094ee23c71824c853562600529204910502022108540a8aa0069e82d50055014248000000000000000000000000000000000000000000000001ffe4904502022108540a8aa0069e82d50055414248"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64914502022108560a8aa40e9e02d50155023420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74914502022108540a8aa40ede82d50055414048"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "64914502022108540a8aa00ede82d50055414248"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "7491450202210854028aa40ede82d5015142150884914502022100540a8aa40ede82d5015541025074914502022108540a8aa00ede82d50155410248"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S156.C101
