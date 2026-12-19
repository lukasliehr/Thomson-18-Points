import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 194741 through 194743 of forest segment 95 (3 roots,
walk cost 419). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "23fe495410a223140540200e8289e811600a28105880000000000000000000000000000000000000000000000023fe495410a223140540200e8289e811600a28085880ad8ac0e7888a805093b0c379d6c809c8214618a40a33528db6495410a223140540200e8289e8116002a808588000000000000000000000000000000000000000000000001ffe491410a223140540a00e8288e8114158500ab800ca43461289277322b7920028467718904bd11589aa600f841e491410a221140540a00e8289e8116058500ab800e25962e4352c518811c00f6880c521e74ae267147020780d49491410a221140540a00e8289e8116058500a380000000000000000000000000000000000000000000000001ffe491410a221140540a00e8289e81160585008b88000000000000000000000000000000000000000000000001ffe491410a221140540a00e8289e81160585002b8816a30a2c2c02f01c682392d6a90203230090cf58cae49c0bca2491410a221140540a00e8289e8116058100ab800a2228f00bd2e6c403621663314838c2e489a08bc905979c48d491410a221140540a00e8289a8116158500ab801e239a2e4402b2a8890306d6aa2c0090622dee3943048dfa062491410a221140540a00e8288e8116158500ab800000000000000000000000000000000000000000000000013fe491410a221140540a00e8288e8116158500a38014930a2b2c02e01c6f2350c6a88810191804cf58cae49c0b0a2491410a221140540a00e8288e8116158100ab800ca43461289277322b7920028467718904bd11589aa603708a3491410a221140540a00e8288e8116058500ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8491410a223140540a00e8289e8116158500ab88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491410a223140540a00e8289e8116158580aa88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495410a223140540a00e8289e811610aa818588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S095.C004
