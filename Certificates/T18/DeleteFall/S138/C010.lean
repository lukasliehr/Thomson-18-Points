import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 283453 through 283500 of forest segment 138 (12 roots,
walk cost 422). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S138.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "20f21c516396950cc02a02d6460a02d27409c51bccd09056882495410a122150540a00daa0ca80d4001e0007880000000000000000000000000000000000000000000000023fe495410a122150540a00caa08a88d4001e0007880000000000000000000000000000000000000000000000023fe491410a020150540a00daa8ca8055c185011408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "7495410a122150540a00daa8ca88d4011a0017887495410a122150540a00daa8c088d4011f8454207495410a122150540a00d828ca88d4011f84a8407495410a023150560a00daa8c08854018b9454208491410a022150540a00daa8ca8ada000f802c18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495410a122150540a00daa8ca88d4011e000788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "7495410a023150540a00daa8ca88528184102b908495410a022150540a00daa0ca8855c195120a407495410a022150540a00daa8ca8855c18511140874954102122158540a00d828ca88d4015784a8407495410a122158540a00d828ca88d4011784a84084954102122158540a00daa8ca88d40007815608"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S138.C010
