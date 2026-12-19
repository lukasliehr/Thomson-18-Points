import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 246457 through 246457 of forest segment 120 (1 roots,
walk cost 192). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S120.C057
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "23fe49d420a022140540a00eaa89a8015c0350130080000000000000000000000000000000000000000000000013fe49d420a022140540a00eaa89a8015c0341130080000000000000000000000000000000000000000000000023fe49d420a022140540200eaa89a8015c03501300812f808b1730eb428612180d63e0b0290689d2268cae2062f84449d420a022140500a00eaa8da8015c0350130080000000000000000000000000000000000000000000000023fe49d420a022140500a00eaa8da0015c0350130081ac32845205678a20970de0394238c12e2190f62c4d502bb45449d420a022140500a00e2a8da8015c0351130080000000000000000000000000000000000000000000000023fe49d420a022140500a00caa8da8015c0350130080000000000000000000000000000000000000000000000023fe49d420a022040540a00eaa89a8015c034113008000000000000000000000000000000000000000000000001ffe49d420a020140540a00eaa8da8015c034113008"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d430a022140540a00eaa8da8015c035113008"⟩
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
end Thomson18.Deletion.Images.Fall.S120.C057
