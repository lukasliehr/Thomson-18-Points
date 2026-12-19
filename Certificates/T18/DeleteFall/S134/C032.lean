import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 275201 through 275238 of forest segment 134 (10 roots,
walk cost 882). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S134.C032
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1476ac6e82222600c40a4af4ac0c79dd112a05091a819a0f00549d4302122150540a00caa88a800bc158148420220130e9521611988e2bdb0880440b92b629a6194ef440be40449d4302122150540a00c2a88a800bc1581684201ac1a900110c75be2971601284c38c0ee23509129eb030cf46c49d4302122150140a00caa89a8007c05c014808"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "749d4302122150540a00caa8da8007c158101418649d4302122150540a00caa8d88007c15c105420549d4302122150540a00caa8da8007c05c114808849d4302122150540a00caa8da8007c11c115008"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "84994202122150540a00c8a8da800fc15817a040849d4302122150540a00caa8da800fc018115808849d4302122150540a00caa8da8007015c100790749d4302122150540a00caa88a8007c15c168420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d4302122150540a00caa88a800fc158168420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "749d4302122150540a00caa8da800d0158101790"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S134.C032
