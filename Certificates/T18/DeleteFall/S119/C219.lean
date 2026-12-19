import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245565 through 245568 of forest segment 119 (3 roots,
walk cost 756). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C219
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "1bfe4994102122148540a00e2a8ca82540113815008000000000000000000000000000000000000000000000001bfe4994102122140540a00eaa8da82d401138150081ee2a0715312d810e03082b61e304280b4b8a3799a2091b007b4994102122140540a00eaa8ca82d4011381500818674045205475a22968de02b82f1c4e92191062c4d502594814994102122140540a00eaa89a82d4011381500810778d860b4111412b71145419e3534812c60c009c75a47104c4994102122140540a00e2a8da82d4011381500810778d860b4111412b71145419e3534812c60c009c75a4f798d4994102122140540a00e2a8da825401138150080000000000000000000000000000000000000000000000023fe4994102122140540a00e2a85a82d40113815008000000000000000000000000000000000000000000000001bfe4994102022148540a00e2a8ca82d4011381500810279963028303c5cc495a4321e5091aa1c4ee101904aeb70694914102122140540a00eaa8da82d401138150080000000000000000000000000000000000000000000000023fe4914102122140540a00eaa85a82d40113815008000000000000000000000000000000000000000000000001bfe4194102122148540a00eaa8da82d40113815008000000000000000000000000000000000000000000000001bfe4194102122140540a00eaa8da82d4011381500810253c81301c33ae0c4b625095c9110cf1c4eb035106292d98f4194102122140540a00eaa8ca82d401138150081e85b4a3110e972a268058028e27705e6441246a98b1017c10d4194102122140540a00eaa89a82d4011381500810778d860b4111412b71145419e3534812c60c009c75a51e1514194102122140540a00e2a8da82d40113815008"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74994102022148560a40eaa8da82d40155010a10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74994102022148540a00eaa8da82d40157810a10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74994102122148540a00eaa8da82d40117815008"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C219
