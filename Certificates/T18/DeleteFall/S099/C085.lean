import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 203934 through 203934 of forest segment 99 (1 roots,
walk cost 199). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C085
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "16341cad731e4802225052629d2b62a230bdc06a20411aef442495450a021140520a00e8a942a36800aa00838812a6988208ceb731f141600204a77991088d2e1354c5836a0ec495450a021140520a00e8a942a368002a008388000000000000000000000000000000000000000000000001bfe495441a021140520a00e8a942a37800aa0083881035302768a2059209715e6494235b8ef2458011a0a6a367439495441a021140520a00e8a942a27800aa0083881283b22a1406f238a1034cb6a9061380c8c1e129d2b20e300d8495441a021140520a00e8a940a27800aa0083880a04454c691c378a01324eb714e95b00d13c238a90624338c19495440a021140520a00e8a942a37800aa008388"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495451a021140520a00e8a942a37800aa018388"⟩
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
end Thomson18.Deletion.Images.Fall.S099.C085
