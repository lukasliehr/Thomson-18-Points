import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 387073 through 387127 of forest segment 189 (9 roots,
walk cost 209). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S189.C001
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe4154310128148100d702850814129105704a820000000000000000000000000000000000000000000000001bfe4110312128150500d502850950329111b85a08008172a05424e230dab03d910344f2848e52d27644c880d6ec6f4110312128150500d502850950329111785a0800000000000000000000000000000000000000000000000017fe4110312128150500d502850950329101f85a0800064a2056b987589430bc910344a5a4e57b910604861c7468cb4110312128140500d502850950329111785a080"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74110312128150500d502850954329115f85a080"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨8,hex% "76158112128158500d702850d540d4014280570886158112128158500d702850d540d4015280170884150312128158500d702850d54328105701428884150312128158500d702850d5432810170152888415411a029150500d702850d5432811ab0105087415411a028150500d702850d5432811aa01170884154112028158500d702850d5432811aa01570074154312128158500d702850814329115704a820"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S189.C001
