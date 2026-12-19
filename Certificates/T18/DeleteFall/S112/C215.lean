import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 230301 through 230308 of forest segment 112 (7 roots,
walk cost 1222). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C215
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "102a1611186a23d31731a7240c3089a82b80a79d2b6479e47169d4302120140500a00ea098aa02d00a8401790000000000000000000000000000000000000000000000001bfe69d4302120140500a00ea094aa0ad00a8401790000000000000000000000000000000000000000000000001bfe69d4302120140500a00ea094aa0ad00a840178008f2a4e0185465b9906a22209206194e9709a87c560533ac82969d4302120140500a00ea094aa02d00a84017900714056d3b84f0408a498ac8190a601a41bd620962971c5d80769d4302120140500a00ea08caa025c0aa4055101a472caf8262860ce01182a4ad8f89dc0520a26c0c30927e05369d4302120140500a00ea084aa025c0aa405510000000000000000000000000000000000000000000000001bfe69d4302120140500a00ea01c2a0ad00aa4017900000000000000000000000000000000000000000000000017fe69d4302120140500a00ea014aa0ad00aa40179006f505c812410244ad599873220d2046f5300229e2b724a504669d4302120140500a00ea014aa0ad00aa40178000929da31102a33d6e8322808cc4688a8801c77a98b4c5f104569d4302120140500a00ea014aa02d00aa401790000000000000000000000000000000000000000000000001bfe69d4302120140500a00e8094aa02d00a84017901a16284e7a2078996028c893a56c8bcae029061844d8136641869d4302120140100a00ea09c2a0ad00aa4017801a65a42e79e0c89540208683a56c8a1e57015030c226934b86e69d4302120140100a00ea094aa0ad00aa40178020a11d71725e341025030cd6452b009b051dc12190f28f5352e69d4302120140100a00ea014aa0ad00aa401780071505a91380f240ac59cc88190a6906f6004129e2b726f688469c4302120140500a00ea08caa025c0aa405510000000000000000000000000000000000000000000000001bfe29d4302120140500a00ea014aa0ad00aa401790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d4302120140500a00ea09c820afc0aa405520869d4302120140500a00ea09c0a0afc0aa445420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302120140500a00ea09caa0a5c0aa405510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302120140500a00ea09caa0ad00aa401790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d4302120140500a00ea09caa0af00aa400790"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "869d4302120140500a00eaa9c020afc454040528769d4302120140500a00eaa9c020afc454200528"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C215
