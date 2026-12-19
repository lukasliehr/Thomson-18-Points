import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 242029 through 242031 of forest segment 118 (3 roots,
walk cost 267). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C035
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "160225b07b145198470b911031626aa297048643ce51c05440149d4302120140540a00eaa89aa00d01581017901ca59c0d331e480e224850529d31629f0185cb020c41351381549d4302120140540a00eaa09aa00d0158101790000000000000000000000000000000000000000000000001ffe49d4302120140540a00eaa09aa00d01501017901ca59c0d331e480e224850529d31629f0185cb020c4136c746b49d4302120140540a00eaa09aa00d014810179013151ca31110b831e6685c081ca11990f8a5c46a98b102c3c6b49d4302120140540a00eaa09aa00901581017900000000000000000000000000000000000000000000000023fe49d4302120140540a00eaa09aa00501581017900a303106705a22257053e270904b4b8a33340c89e0853cf2c0b49d4302120140140a00eaa89aa00d0158101790000000000000000000000000000000000000000000000001ffe49d4302120140140a00eaa89aa00d015810178013151ca31110b831e6685c081ca11990f8a5c46a98b1017903849d4302120140140a00eaa89aa00d0148101790000000000000000000000000000000000000000000000001ffe49d4302120140140a00eaa89aa0050158101790143495d063d6821c06134310314d12d317a0c471e030966cc7b49d4302120140140a00e2a8d2a00d015810179006d601315bc8e2a0c23a8306014883d62698653a6240b995c0d4954302120140540a00eaa89a800fc1580285201634958e7b54821c06140310096c536297a0c471e03097810864954302120140540a00eaa89a800ec15802852014e1c0c020927431eb696210b8b01989149d0d12dea0330a0494954302120140540a00eaa89a800dc158028520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d4302120140540a00eaa89a800fc158128520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "649d4302120140540a00eaa8daa00d0158101790749d4302120140540a00eaa89a000fc158129520"⟩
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
end Thomson18.Deletion.Images.Fall.S118.C035
