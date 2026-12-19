import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 290038 through 290046 of forest segment 141 (8 roots,
walk cost 964). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S141.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "f01852e6bcc8589402b0910414c588e56a229185e6710b5015495c11a023150540a00d120348254204a4027a010a83963110e933cb16858023cce185b0445272a98b101b4c4c495c11a023150540a00d120348254204a402780025721a25012659d8f8122308c8f694eb4b8c88080c8aa59411495c11a023150500a00d120348254224a4027a01e11c00e89d825a0a95188d5ba2c024e321942285e8835e7069495c11a023150500a00d120348254224a4027800f01852e6bcc8589402b0910414c588e56a229185e6711e7069495c11a023150500a00d12034825422484027a004b6bd801850649d4e8162408dc47b6053a4c810171532ef954495c11a023150500a00d1203482542248402780000000000000000000000000000000000000000000000001bfe495c11a023150140a00d120358254204a400fa00c57b142184eb44131691c0219e11b90d29d318096c5028e448495c11a023150140a00d120348254204a400fa012e110f17b54858cc02b03060170508e98a1a51b8cf09365475495411a023150540200d928348254200b80252816e205317b4ca39500130706017050a28694e933c237125b4ae495411a023150540200d928348254200b8025081036bcc020927539718158120dc6784a74c50d12e0a033fe994495411a023150540200d928348254000b802528"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495c11a023150540a00d120348254224a402fa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c11a023150540a00d120358254224a400fa0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8495c11a023150540a00d92834a254202b8021286495c11a023150540a00d928348254202ba005288495c11a023150540a00d12035c254224a4007a0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6495c11a023150540a00d928348254202b802528"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8495c11a023150540a00d928348254202f8024287495c11a023150540a00d928348254200fa02828"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S141.C018
