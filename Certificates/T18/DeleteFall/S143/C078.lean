import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 294548 through 294556 of forest segment 143 (4 roots,
walk cost 448). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S143.C078
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1c660cef5448d2a42802c505019143c4b311b03a5c128fad417491411a023150540a00d380b4a10c2050502b80000000000000000000000000000000000000000000000001bfe491411a023150540a00d380b4810d2050502f8004f4b1c1300e35220d592250960d238677992b0091162bff085491411a023150540a00d380b4810c2050502f8007051e20209064adec715a16c0a3090cf3a5c812e2a032e04c5491411a023150540a00d380b4810c2050500ba012d7017143c2a3098329c906014f815a88ac47184864b860061491411a023150540a00d380b4800d2050502f80000000000000000000000000000000000000000000000001ffe491411a023150140a00d3a095c10d005850078012d3a9c3208a833d9058620090cd8146e8a1e74ad8a10099478491411a023050540a00d380b4810d2050502f80183498518396d220072a82f62c0a445227988e19e0d0963c130491411a023050540a00d380b4810c2050502f8012d3a9c3208a833d9058620090cd8146e8a1e74ad8a102304d4491411a022150540a00d380b4810c2050502f8010c33da3209272b97150600205c66c0a34c50f3ad8a10098878491411a021150540a00d380b4810d2050502f8008a13565381034b1f170606204a3719b03a5606450f1282f04f491410a023150540a00d380b4a10d2050502b801502250c12cb1785c668ce0440e51b151734244bc4b30004dbc491410a022150540a00d380b4810d2050502f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7491411a023150540a00d3a0b4810d2050502fa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491411a023150540a00d3a0b4a10d2050502ba0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8491411a023150540a00d3a0b5c10d00585007a08491411a023150540a00d3e0b4810d0018502fa0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S143.C078
