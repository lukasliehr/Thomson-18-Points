import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 194344 through 194436 of forest segment 94 (11 roots,
walk cost 281). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S094.C091
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1e209e2568d2063968510d06822659ca3491c1609507a22cd9f49d440a223140500a00e8289a80d0c02a802098000000000000000000000000000000000000000102a820227ff49d410a223140540200e8289a8052802a9001980000000000000000000000000000000000000000000000023fe49d410a223140540200e8289a8050c105102a900000000000000000000000000000000000000000000000023fe49d410a222140540a00e8289a80520114102b900692bc0e1302b345043aa0d305cc02902814677922b4b5f359e49d410a222140540a00e8289a80508114102b900000000000000000000000000000000000000000000000023fe49d410a222140540200e8289a80528114102b901e60ae2929c686b98a1101068226395c462150589237862199e09d440a223140560a00e8289a8050c02a8020981222ad100994764403691cf3300119dc98b50a78890596e59bb09d440a222140540a00e8289a80508194102b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "849d450a223140560a00e828da80d0802a802198649d450a223140560a00e828da80d0c02a802098749d450a223140540a00e828da8050c185102a90849d4502222140560a40e8289a00d54155029420849d4502222140540a40e828da80d54141805508849d4502222140540a40e8289a00d54155829420849d450a222140540a00e828da80554185911408"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "649d450a223140540a00e828da80d2802a900198849d450a223140540a00e8289a00d28294202b90749d450a222140540a00e828da80d28114102b90649d450a222140540a00e828da80528194102b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S094.C091
