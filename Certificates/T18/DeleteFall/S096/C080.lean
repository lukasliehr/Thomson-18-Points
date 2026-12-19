import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 197583 through 197687 of forest segment 96 (11 roots,
walk cost 439). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S096.C080
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "10950dc65b627808a00bc8c49c4d5016f8450c285c6193008694954310122140540a40e8289c002ac258406828048381ea5c18968c24338b1029a23a56c441e3090d12bb1e5174954310122140540a40e8289c002ac258402828000000000000000000000000000000000000000000000001bfe4950312122148540a00e8288108aac4a826506018a79007309c36a63041561291e93c43030d8b1390a037d5d304950312122148540a00e8288108aac4a82250200000000000000000000000000000000000000000000000023fe4950312122148540a00e8288100aac4a8245060007684515a588240af70cca618837a5605220129c4d744d14784950312122148540a00e8088108aac4a8265060006604508a1671bc8e6a8a95b0c41bd2202910094ed7479a9724950312122148540a00e8088108aac4a82450600000000000000000000000000000000000000000000000023fe4950312122148540a00e8080108aac4a82450601065844a80e20715ac23ce94ac47291ec0443030d4d720978664950312122148540a00e0288108aac4a8265060"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "74954312122148540a40e828ca08aac4a820086884954312122148540a40e8284b08aac4a824402884954312122148540a40e828ca082ac14094a860"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74954312122148540a40e8288108aac4a8265060"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "84954312122148540a40e8289c00aac25860282884954312122148540a40e8288008aac4a866506084954312122148540a40e828cb08a0c4a820551084954312122148540a40e8288900aac4a8225860"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "84918112223140560a40e8289c013415aa85540084954312122148540a40e8289d00a0c25860551074954312122148540a40e8289c00aac258406828"⟩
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
end Thomson18.Deletion.Images.Fall.S096.C080
