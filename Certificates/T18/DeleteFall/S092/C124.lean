import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 190275 through 190463 of forest segment 92 (11 roots,
walk cost 425). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S092.C124
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "8008d104bd6e645aa29c463314829d245b4401c5c17c242091495410a221140560200e8288a8055c48422ad001427b4d122401740655a187619e7704715080d22cb042483c8d495410a221140560200e8288a8055c48420ad0808b0b0ef29868745aa14009309872ba04021aa5c523785f648a495410a221140520a00e8288a8055c48422a9080a75044e5b52c3450f20e003048c5216f4960788c4d703690914954102221140560200e8289a8055c15402ad00166412076bd8a2a4231440e135405a62833d903b88328736d4a4954102220140540a40e8289d00d500558215200000000000000000000000000000000000000000000000023fe4954102220140540a40a8289d00d500558215200000000000000000000000000000000000000000000000023fe4954102220140540a40a8289d005541558215200000000000000000000000000000000000000000000000023fe4954102220140500a40e8289d00d50055821520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74954102220140540a40e8289f00d54155821d20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨8,hex% "84954102221140540a00e8289e80d7c154022d208495410a220140540a00e8289e8057c194122d208495410a221140560a00e8289c00d5c23d0070288495410a221140560a00e8288a80d5c48422ad0884954102221140560a00e8289a80d5c15402ad208495410a220140540a00e8289e0055c195123d208495410a221140560a40e8288a80d5448422ad0874954102220140560a40e8289a80d5415502ad20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8495410a221140540a00e8289e00d7c205023c2884954102221140540a00e8289e00d7c154023d20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S092.C124
