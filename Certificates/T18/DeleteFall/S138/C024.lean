import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 283666 through 283668 of forest segment 138 (3 roots,
walk cost 227). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S138.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "102728c0185277b60c89564194ef3102e4c50d1017053062886495430a022150540a00d288ca089e000f800c1818d2a04e89d66505202406f5880c845272b94878c2d312ad551495430a022150540a00d288ca0896000f800c1814349d840184b441d1785a5218650b51179dca0320912cd04c4495430a022150540a00d288ca088e000f800c1818b324908a9a5385001386f5b0024c60a714ef43423311ca0d4495430a022150540a00d288ca081e000f800c180000000000000000000000000000000000000000000000023fe495430a022150540200d288ca081e000f800c18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7495430a022150540a00daa8ca889c000f9014188495430a022150540a00daa8c0889d0454201790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495430a022150540a00daa8ca889e000f800c18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S138.C024
