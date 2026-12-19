import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 325156 through 325479 of forest segment 158 (8 roots,
walk cost 167). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S158.C009
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "161620f033d2e2a9a011071031482be264b9ab3882381207893495471a020100400a82a815007b78003c000f2812c02cea839ed204712a04622d2a441cc889a019ca133eac08a495471a020100400a82a815007a78013c000f28000000000000000000000000000000000000000200e82031fff495471a020100400a82a815007a78003c000f2812c02d47741af092232a0462a90b4c1cd88980198813bf4ada5495451a020100400a82a815007a78013c000f2814d4b1628be0e214e140cc05a548839b178ca131c4c202025ad495451a020100400a82a815007a7800bc000f28003718eb09444429f14b60c204af1018619dae522095c7ba47c495431a020100400a8aa815007b78012c000f28"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "86998512120108400a8aa855007ad405422055286495471a020100400a8aa855007b78013c000f287495471a021100400a8aa855007b78012c000f286495451a020100400a8aa855007b7801bc000f288495451a020100400a8aa855007b7801b4002f288495451a020100400a8aa855007b7801b5002b28"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7719050a021148520a0aa05544172824e8015a0877994502020148520a0aa05544172825aa015500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S158.C009
