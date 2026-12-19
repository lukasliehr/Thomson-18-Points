import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 224693 through 224695 of forest segment 109 (3 roots,
walk cost 463). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S109.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "8e508e3020ad4b1eb89a01184b04188f3a9a24c58e02e6e81249d4302022100540800e8a9007b6a017a0017801432b9af8256821c061303102d8e68931520c479e030978748649d4302022100540800e8a9007b6a016a001588000000000000000000000000000000000000000000000001bfe49d4302022100540800e8a9007b6a013a00178818d041315bcae320233904a639488456069867488812bc9385249d4302022100540800e8a9007b6a013a00178000b499a11146c2454e821e730c246a2057880e51d2b644eb86449d4302022100540800e8a9007b68017a0017801654b4f17b206504820206e6256072a27789a88142430ff7c1d49d4302022100540800e8a9007a6a016a0017880000000000000000000000000000000000000000000000017fe49d4302022100540800e8a9007a6a013a0017880e22be0e6a0c90a80b1b091035cc5888642a2978470394ad41f49d4302022100540800e8a9007a6a007a001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "849d4302022100540800eaa9007b6a0168005f88749d4302022100540800eaa9007b6a016a005788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4302022100540800eaa9007b6a017a001788"⟩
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
end Thomson18.Deletion.Images.Fall.S109.C006
