import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228167 through 228182 of forest segment 111 (8 roots,
walk cost 1181). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "20625e52186b141113b9aa219a20bd007146a62d278c31686c699410a120140500a00eaa18aa2d400178112080e2791810186d4453072d45311e34344129e2a0393062ff8838699410a120140500a00caa98aa2d40017811208170020d1731e45152119c4d6412b02a272b84d3206123c0a831699410a120140500a00caa98aa2d40017801a08000000000000000000000000000000000000000000000001ffe699410a120140100a00eaa98aa2d40017801a081237858b22810144ee434c5321e41358a88ca102e07725e1882699410a020140500a00eaa98aa2d4001781180810e12c8f8262368181394ca4ad90395c0544611350f21a1a434699410a020140500a00eaa18aa2d40017811a101d12284c5b60778d20404a6824f15316e28d000bccd110a5823699410a020140500a00eaa18aa2d40017811a08000000000000000000000000000000000000000000000001ffe699410a020140500a00eaa18aa2d40017810a180000000000000000000000000000000000000000000000023fe699410a020140500a00eaa18aa2d40017810a080000000000000000000000000000000000000000000000023fe699410a020140500a00eaa18aa0d40017811a080a160dc71180d245505bd283104d43c650818a89dcb827be037699410a020140500a00caa98aa2d40017810a180000000000000000000000000000000000000000000000023fe699410a020140500a00caa98aa2d40017810a080000000000000000000000000000000000000000000000023fe699410a020140100a00caa98aa2d40017810a180000000000000000000000000000000000000000000000023fe689410a020140500a00caa98aa2d40017810a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "6699410a120140500a00eaa9caa2d40015011b887699410a120148500a00eaa9caa2d40015011388"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699410a120140500a00eaa9caa2d40017811a08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6699410a020140500a00eaa9caa2d40017811a18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8699410a020148500a00eaa9caa2d40117810a107699410a020140500a00eaa9caa2d40117810a18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6699410a120148500a00eaa9c0a2d40117845420"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7699410a120148500a00eaa9c022d40117845520"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S111.C012
