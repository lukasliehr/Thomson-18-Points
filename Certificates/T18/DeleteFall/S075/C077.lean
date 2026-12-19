import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 154119 through 154119 of forest segment 75 (1 roots,
walk cost 300). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C077
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "961e01288881b96f536260b48613ca3821c05a4ea64558c2241d460a020140540a00d70145426a813a00178010380589511e0709ab39a250bd272b48b6446202a067204688341d460a020140540a00d70145426a812a0017881a65207183987284820256f62c0a8a42f13910395a430e30c5241d460a020140540a00d70145426a803a0017880000000000000000000000000000000000000000000000023fe41d460a020140540a00d70145426a803a0017800cc41201114eb6a9c988de01b4253c10623d315384b600ec8e341d460a020140540a00d70145426a803800178800a234c358a2f83909094ec49d06701702142d13d8a1c7b0da641d4608020140540a00d70145426a803a0017880000000000000000000000000000000000000000000000013fe41d4602020140540a00d70145426a813a0017880000000000000000000000000000000000000000000000023fe41d450a020140540a00d70145426a813a00178020b1348f4452c5186129c0e54580722074ac461b4af206bb88441d450a020140540a00d70145426a812a001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "641d470a020140540a00d70145436a813a001788"⟩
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
end Thomson18.Deletion.Images.Fall.S075.C077
