import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 241959 through 241965 of forest segment 118 (6 roots,
walk cost 282). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C027
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "2050bce0209265356e622230c5c430ca7489a882c0a7b2f301e49d4302120140540a00eaa8d88005c1541054200076920e4446c12c2a324af5340c7a0c412e030b9272c770c1e49d4302120140540a00eaa8d88005c05c105420005589d05446c23428324ef5300d321eb1102381d2e2c78346349d4302120140540a00eaa8d88003c05c105420082495d053c680342c3acd10314d3104b7a0617453029e4bd9749d4302120140540a00eaa8d88001c05c1054202050bce0209265356e622230c5c430ca7489a882c0a7b1bb0a349d4302120140540a00eaa0d88005c15410542020e4ac232094879e26695802c4f0185c97a0c412d8a6808cca449d4302120140540a00eaa0d88003c05c10542020c5a4241954689de8689c03c4a11c1e9710c853162681b096249d4302120140540a00e2a8d88003c05c105420065509b07c52b230073202e531606990f4888381e2e097ef97149d4302120140540a00caa8d88005c154105420169214e008d488bd8e819a238cc409629821a273d405b0d193949d4302120140540200eaa898a003c05c105420169230e008ca853a0d79a220946623a27821a24bd405b2aa13049d4302120140140a00eaa8d88005c05c1054200000000000000000000000000000000000000000000000023fe4954302120140540a00eaa8d88003c05c105420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "849d4302120140540a00eaa8daa007c05c114808749d430a120140540a00eaa89a0007c11c129520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d4302120140540a00eaa8d8a007c15c105420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "849d4302120140540a00eaa8da8007c15c120520749d4302120140540200eaa8da2007c15c101530749d4302120140540a00eaa8daa003c15c100a18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S118.C027
