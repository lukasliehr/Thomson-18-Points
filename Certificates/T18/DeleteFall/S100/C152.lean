import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205648 through 205663 of forest segment 100 (7 roots,
walk cost 1036). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C152
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "17fe619450a021140520a00e8a84aa280c54010aa900000000000000000000000000000000000000000000000023fe619450a021140520a00e8a84aa280854010aa900000000000000000000000000000000000000000000000023fe619450a021140520a00a8a84aa280c54010aa900000000000000000000000000000000000000000000000013fe619450a021140420a00e8a94aa280c54010aa900000000000000000000000000000000000000000000000023fe619450a021140420a00e8a94aa280854010aa900000000000000000000000000000000000000000000000023fe619450a021140420a00e8a94aa280454010aa9010f72c073098389209695413960f1a5c12458b1190a03486539611450a021140520a00e8a84aa2c0854010aa900000000000000000000000000000000000000000000000023fe219450a021140420a00e8a94aa280c54010aa90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8699c50a021140520a00e8a94aa0c0c58010aa908699c50a021140520a00e8a94aa0d0c580102a90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6619c50a021140520a00e8a94aa2c0c54010aa90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "76998502021140520a00e8a94aa2d08554002b908619c50a021140520a00e8a94aa2c0854010ab90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76998502021140520a00e8a94aa2c0855400ab90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "66998502021140520a00e8a94aa2d0c554002a90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C152
