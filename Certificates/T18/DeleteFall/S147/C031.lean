import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 303002 through 303028 of forest segment 147 (5 roots,
walk cost 588). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S147.C031
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "22581c64a0aa1c191791a72186d095e85a80c488f08b87edab4954312222150140a00d28089082c117c000f8016483dc0628612c528388cd33dcd02e2a290613c122432e91c04954312202150540a00d2a089082c1178000788022581c64a0aa1c58f811a730c8d095e85a80c488f08b89cdab4954312202150140a00d2a089082c117c000f80022581c64a0aa1c58f811a730c8d095e85a80c488f08b89c5ab4954312200150140a00d2a089092c117c000f800000000000000000000000000000000000000000000000017fe4954302222150540a00d2a088092c115c0007880000000000000000000000000000000000000000000000023fe4954302222150140a00d28089092c117c000f80022581c64a0aa1c58f811a730c8d095e85a80c488f08b89c1ab4954302202150140a00d2a089092c117c000f800000000000000000000000000000000000000000000000017fe495410a223150540200d2a088082e11a4002f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "14954312222150540a00d2a089092c117c000f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8495410a223150540a00d2a089092e112f81a0088495410a222150540a00d2a089092e10af819408"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6495410a223150540a00d2a089092e11a4002f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8495410a223150540a00d2a089092e11ac000f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S147.C031
