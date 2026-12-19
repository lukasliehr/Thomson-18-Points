import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 81711 through 81732 of forest segment 39 (11 roots,
walk cost 541). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S039.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1b1590c30a4e862a0e115e08142489de65212d13983581ea0275110502321108520a40a85541537804d000ac080c2231317414b29c237a00d6286b03909688d13bc902855519a5110502321108520a40a85541536804d000ac081b1590c30a4e862a0e115e08142489de65212d13983581ea4275110502321108520a40a85541527824d000ac080000000000000000000000000000000000000000000000023fe5110502321108520a40a05541536824d000ac080e2238b05c4cd0a4086286f5300e40d62312296bc30394791145110502320108520a40885541527824d00135080870b0ad781cb4c4d01a9023116963902386056c4607a8419a05110502301108520a40a85541537804d000ac0812a88d82300a45b60e0a1e779424334f08880b4a1cc1abd50745110502301108520a40a85541527824d400ac080aa889a340121731eb21a07784a7698904ac0288d8e4290e4d25110502301108520a40a85541527824d000ac080a4140f16bd2a4186172c0c639435804849da68c0af20695c7c5110502121108520a40a85541527824d400ac080c2241116bd2a29c2372c0c63943580484b4d13bc90284db9475110502121108520a40a85541527824d000ac080000000000000000000000000000000000000000000000023fe5110102321108520a40a85541537804d000ac080000000000000000000000000000000000000000000000023fe1110502321108520a40a85541527824d000ac08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "85110502321108520a40a855415378255405a80875110502321108520a40a855415378245405ac0885110702321108520a40a855415378245405a40885110702320108520a40a85541537824e001750885110702320108520a40a85541537824f001350875110702320108520a40a85541537824d001b508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "75910502221100520a40a855415378255405aa8085910502221108520a40a855415378255405aa00"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "75950502221100520a40a855415378255401aa80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "85150502221108520a40a85541537825d401aa0065110502321108520a40a85541537824d401ac08"⟩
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
end Thomson18.Deletion.Images.Fall.S039.C028
