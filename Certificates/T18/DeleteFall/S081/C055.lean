import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 166102 through 166113 of forest segment 81 (6 roots,
walk cost 850). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S081.C055
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "a41414c6adc378101324f1038e95b14d114238c10f21aa8412495c11a021140500a00e82942a37400aa0087880e22452f721a360161328b07018b49ca26aa230bd1021a4dc30495c11a021140500a00e82942a37400aa0087800435b4a13810472a297b20628467709e6225606a21162aa206c495c11a021140500a00e82942a374002a0087881707010a1a48f0c4cc29da23410f0922c534451a5603b937c38495c11a021140500a00e82902a37400aa0087880000000000000000000000000000000000000000000000023fe495c11a021140500a00e82902a37400aa0087800000000000000000000000000000000000000000000000023fe495c11a021140500a00e82902a374002a0087880000000000000000000000000000000000000000000000017fe495c11a020140500a00e82942a37401a80017880000000000000000000000000000000000000000000000017fe495c112020140500a00e82942a37401aa011780047628a018526836287adc429c6133c4e49208681715333f849495c10a021140500a00e82942a37400aa0087880000000000000000000000000000000000000000000000023fe495c10a021140500a00e82942a37400aa00878014b29c0940e24830cd785c249c6121a1162dc57a140136538c3495c10a021140500a00e82942a374002a0087881ee0a9918352621c081944b62e305340e490c811c617946e076495411a021140500a00e82942a37400aa0087881cf219716c0ea0a4081146c62a11581a83112e13c23395ff997495411a021140500a00e82942a374002a0087880000000000000000000000000000000000000000000000017fe491c11a021140500a00e82942a37400aa018780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7491c11a021140500a00e82942a374258780aa08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c11a021140520a00e82942a37420aa018388"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6495c11a021140500a00e82942a37420aa018788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7495c11a020140500a00e82942a37421aa011788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "7495c11a021140520a00e82942a37420aa8181888495c112020148520a40e82942a37421aa015500"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S081.C055
