import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337642 through 337642 of forest segment 164 (1 roots,
walk cost 555). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C155
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1bfe719050a121148520a8ab8049d002c1441405508000000000000000000000000000000000000000000000001bfe719050a121148520a8ab8009d002c14414055080858b4300246a5bd8e11cc87b0c4714e850041845236ac5300e719050a121148420a8ab8049d002c144140550822c71ca35a608789a1500c48a4ef2c163521c168186208d185f719050a121148420a8ab80495002c1441405508046438b00a8091bcf1231ab230ce0880a43cb068cf15a44bd41719050a121148420a8ab80495002c10414055080a03a070245ae33c296284b530c848c02239e78ada12c16b80d718050a121148520a8ab8049d002c14414055080604a0ae2457053c476182d520cc00d277b8826ae250c06946c718050a121148420a8ab8049d002c1441405508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7719050a121148520a8ab8049d00ac1441405508"⟩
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
end Thomson18.Deletion.Images.Fall.S164.C155
