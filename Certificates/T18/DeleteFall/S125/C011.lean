import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 257056 through 257105 of forest segment 125 (11 roots,
walk cost 781). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S125.C011
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe691c30a020140540a00daa84aa2d0003e0007881481c42b61604781c24b4e6724e512d911c020521e469a6e419611410a120140540a00f2a84aa2d405401117801c8199516bce9088ab03090601515888d4412e285e638e9f43d491c30a020140540a00daa84aa2d0003e0007880000000000000000000000000000000000000000000000023fe491c30a020140540a00daa84aa2d0003a0007880000000000000000000000000000000000000000000000023fe4918102021140540a00daa84aa2d40554010b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7691c30a021140540a00faa84aa2d00007812e088691c30a121140540a00faa84aa2d00007810e087691c30a020140540a00faa84aa2d0013e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7691c30a021140540a00faa84aa2d0000f812c08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "6611c10a120140540a00faa84aa2d40540111f808691c10a021140560a00faa84aa2d0000b8129187691c30a021140540a00faa84aa2d0012d000b88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "86918102021140560a40faa84aa2540554050a908611c10a021140560a00faa84aa2540540110b98"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "76918102021140560a00faa84aa2d40554010b90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "16918102021140540a00faa84aa2d40554010f90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S125.C011
