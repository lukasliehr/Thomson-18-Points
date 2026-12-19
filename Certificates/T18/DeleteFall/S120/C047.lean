import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 246371 through 246374 of forest segment 120 (2 roots,
walk cost 246). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S120.C047
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1434b4245818282227799c529c617257179882032086a803475495410a022140540a00eaa8da00de000b800d08000000000000000000000000000000000000000000000001bfe495410a022140540a00eaa8da005e000b800d180000000000000000000000000000000000000000000000023fe495410a022140540a00caa8da00de000b800d08000000000000000000000000000000000000000000000001bfe495410a022140540200eaa8da80d6000b800d181ac0a5508ad07118650388f5b0028c14d72506204a778e1c191495410a022140540200eaa8da00de000b800d08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d410a022140540a00eaa8da80de000b800d18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "849d410a022140540a00eaa8da80de000f800c18"⟩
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
end Thomson18.Deletion.Images.Fall.S120.C047
