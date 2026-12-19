import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 246733 through 246821 of forest segment 120 (6 roots,
walk cost 370). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S120.C113
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "123538a0110eb431ed81a2108cae2190f89d226aa0b0310544849d4302122140140a00e2a8d880ad001780121812442ce008cae5360c79a2209468311c78bda24c1405b2c80684954302122140140a00eaa8d880ad0017801218"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d4302122140540a00eaa8da80ad0017801218"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "84990112022148540a40eaa88a034815aa055580749d4302122148540a00eaa89a00a1c294205510849d4302122148540a00ea08da80a1c0aa405510749d4302122148540200eaa8da80a1c215005118"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d411a023140540a00eaa88a034811aa010788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S120.C113
