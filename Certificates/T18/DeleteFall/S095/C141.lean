import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 195870 through 195878 of forest segment 95 (2 roots,
walk cost 336). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C141
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "ea4b44428cc85b98f8062008c86714f07a2295b14d10287c0a495410a222140540a00e8289d0055c1950254200a74120e6bd8a3242312c110354c5a44833e078b883286ae419495410a222140540200e8289d0055c1950254200e550dd05bd88324440b4110314d1256f32227811c5186ae419495410a220140540a00e8289d0055c195025420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495410a222140540a00e8289d0055c195125c20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74954102222140560a00e8289a00d5c15502bc20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S095.C141
