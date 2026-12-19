import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 124194 through 124225 of forest segment 60 (9 roots,
walk cost 730). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S060.C055
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "974583208aa340ef0b50b7188f13408804a74ad8a1c56603d491411a122140540800e00f45027815a801178012c3956050a21219e8741a3488a30c1ab891e671c0a4306f88a491411a122140540800e00f44427815a8001f800000000000000000000000000000000000000000000000023fe491411a122140140800e00e45427815a8001f80000000000000000000000000000000000000000000000001ffe4914112122148140800e00f45435815a8005780000000000000000000000000000000000000000000000001ffe4914112122148140800e00f45427815a8005780000000000000000000000000000000000000000000000001ffe4914112122140540800e00f45436815a801178014119e307adc6409202b48c6b1691015129dc8185e6812f30754914112122140540800e00f45427815a8011780000000000000000000000000000000000000000000000001bfe4914112022140540840e00f45435815aa0155801006b149809e3710e50c4cb12d277b80d644a12190a1c1110154914112022140540840e00f45427815aa015580071514e81340c22d30705e681023520cf2b1a071e2b12499c804914112022140540840e00f45427815aa0055801c30960f8a5aa310e04304b5b5914880850ca771a01790b382d4914112022140540840e00f45425815aa01558004e62c830282f3c111499a5219100bdca194e2035914ad3d0674914112022140540840e00e45427815aa015580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8491411a122148540800e00f45437815a801178084914112122140540800e00f45437815a8015f8084914112122148540800e00f45437815a8015780"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6491411a122140540800e00f45437815a8011f80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "84914112022140560840e00f45437815aa81550074914112022148540840e00f45437815aa015580"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74914112022140540840e00f45437815aa815580"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "84954112022148540840e00f45437811aa0155808495411a023140540800e00f45437810aa018788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S060.C055
