import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 195016 through 195035 of forest segment 95 (7 roots,
walk cost 308). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C039
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1e2711716c02a02468314ec62a2f581a831023138b049f740074910502223140560200e8289e82d08554002b9012b10e2609d90695cf510086a0853a6038814c309cf587090904910502223140560200e8289e82d08554002b801a03a60c344af238680a84b535068b002711eb49ca11c1074854910502223140560200e8289e82508554002b900000000000000000000000000000000000000000000000023fe4910502223140560200e8289e80d08554002b800000000000000000000000000000000000000000000000023fe4910502223140460200e8289e82d08554002b8012c28d0f09967041b15104e219802c1238b50a789c159ef508e4910502203140560200e8289e82d08554002b9012b10d1009987695d15100f230053a6038b50a309cf586d61ba4910502203140560200e8289e82d08554002b800c30a62e2bc9059d480304d6a14c008e5710d15a60178fae45b4910502023140560200e8289e82d08554002b900000000000000000000000000000000000000000000000023fe4910502023140560200e8289e82d08554002b800000000000000000000000000000000000000000000000023fe4110502223140560200e8289e82d08554002b800000000000000000000000000000000000000000000000023fe0910502223140560200e8289e82d08554002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8481450a223140560a00e8285e82c084c030ab908481450a223140560a00e8285e82d084c0302b907490450a223140560a00e8285e82c0c5c020aa908490450a223140560a00e8284e82d5c5c000e028"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8481450a223140560a00e8285e82c0c4c030aa90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "64910502223140560a00e828de82d08554002b9084910502223140560a00e8289c02d5c554027420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S095.C039
