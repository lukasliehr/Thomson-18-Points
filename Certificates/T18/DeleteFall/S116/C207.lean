import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239300 through 239301 of forest segment 116 (2 roots,
walk cost 172). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C207
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "14b28daf441312300609c4e4298069a114ac4479dc119717c7f69d410a020140540a00eaa88aa0d000381017880000000000000000000000000000000000000000000000017fe69d410a020140540a00e8a8caa0d0003810178800569d431102b331f172209204a37990d009c78298b4c684cb069d410a020140540a00e8a88aa0d000381017881f05098e3b5114ac65204064422c534cf3a56020cae1077e42a69d410a020140540a00e2a8caa0d0003810178808b8a0c018525531ed81dc278ca121a074b84d4456053317c7f69d410a020140500a00eaa8caa0d000381017880c558a2f3b82d0306a221306818a419e40897180cae49e84cb069d410a020140500a00e8a8caa0d000381017880000000000000000000000000000000000000000000000023fe69d410a020140500a00e8a84aa0d000381017880000000000000000000000000000000000000000000000023fe69d410a020140500a00e2a8caa0d000381017880000000000000000000000000000000000000000000000023fe69d410a020140440a00e8a88aa0d0003810178813089ca31110a7adcc684c07c0e5190c88a5c16a98b1037e42a695410a020140540a00eaa8caa0d000381017880000000000000000000000000000000000000000000000023fe695410a020140540a00eaa88aa0d00038101788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d410a020140540a00eaa8caa0d80038101f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d410a020140540a00eaa8caa0de000b900518"⟩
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
end Thomson18.Deletion.Images.Fall.S116.C207
