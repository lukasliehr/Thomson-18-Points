import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205198 through 205198 of forest segment 100 (1 roots,
walk cost 151). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C050
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "20b034af72a2660502390694c58b71e0a014686882433ce606c695c70a120140500a00e0a90aa350001a00178822c024b07adc6685023906a8b1693c140714686882433f6a442695c70a120140500a00e0a84aa350001a001788047795a30202c339515a604205e66a06512a07701914af5501e695c70a120140500a00c8a90aa350001a0017880a68a844581816a1d03a5e3790253a56e118708b00d428c8881695c708120140500a00e8a90aa350001a0017881ac1c02e79e2658124289484b96c8c0e128148191e269861467695870a120140500a00e8a90aa350001a0017881ae22d308bd8838cc01142a5b1508a5c06a0e513cc309279461695470a120140500a00e8a84aa350001a0017880838342560162521d149de623c2572d2719840646086a983081295c70a120140500a00e8a942a350001a001788047795230202d3397162a04205e640ca26aa07701914af5481e295c70a120140500a00e8294aa350001a0017880258a120110ea3398f5b60378486114686b9278280b8b30ec86295c708120140500a00e8a94aa350001a001788089818e008ca853571731e223c23308a7821ae4c5405b3ff458295870a120140500a00e8a94aa350001a00178818d1a91183967308a00a48f62c0a8452e13507285e61936b480295470a120140500a00e8a94aa350001a001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6695c70a120140500a00e8a94aa350011a001788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C050
