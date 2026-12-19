import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214926 through 214929 of forest segment 104 (2 roots,
walk cost 151). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C228
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "225b4a3400e662a2e825e428c2471de612d28681908a92846b499450a020140540a00e8a89aa2ce0007800e08000000000000000000000000000000000000000000000001bfe499450a020140540a00e8a89aa29e0007800e081a7520860b1cb78e0288125194e98a90f0ba0c034c45882755c499450a020140540200e8a89aa2ce0007800e080000000000000000000000000000000000000000000000023fe499450a020100540200e8a89aa2ce0007800e080000000000000000000000000000000000000000000000023fe491450a020140540a00e8a8da82ce0007800e08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8499450a020140540a00e8a8daa2c800be100788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7499450a020140540a00e8a8daa2de0007800e18"⟩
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
end Thomson18.Deletion.Images.Fall.S104.C228
