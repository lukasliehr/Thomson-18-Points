import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 193312 through 193317 of forest segment 94 (4 roots,
walk cost 773). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S094.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "1a7285f1638ca124081ac90601aa8ac4831209784677175bc48491410a223140540200e8288a8354158500ab800856c4e008d88825ea599c271ca17a464321a2845405b1e5946491410a223140540200e8288a8354118500ab800eb4b806289437a22c811a128cee0920979a2c5890a0343e483491410a223140500a00e8288a8354158500ab800eb4b806289437a22c811a128cee0920979a2c5890a0364858c491410a223140500a00e8288a8354158100ab800000000000000000000000000000000000000000000000023fe491410a223140500a00e8288a8354118500ab800eb4b406289437222c79201284677120979a2c5890a0364718c491410a223140500a00e8288a8154158500ab800000000000000000000000000000000000000000000000023fe491410a223140500a00e8288a8154158500a9800093b98311145899e18350b38cae13409805e64298b245f41ca491410a223140500a00e8288a8154158100ab800000000000000000000000000000000000000000000000023fe491410a223140100a00e8288a8154158500ab800000000000000000000000000000000000000000000000023fe491410a222140500a00e8288a8154158500ab800074c165311a3889e17290c3b8a3481a27860b6290624451421491410a221140540a00e828ca8354058500ab801614a22c3c04f1a886038ad6a902032267b964094e980f5b974491410a221140540a00e828ca8354018500ab800c27119129c6853d6103530600cf134a70a1515b93020cec490491410a221140540a00e828ca8154158500ab800e4289e869949640115846e219a059c694322a7c02e116609ad481410a223140540200e8288a8354158500ab8004d3aca3501c17a20989984194e9805cb219e268191428fbd57481410a221140540a00e828ca8354058500ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7491410a223140540a00e828ca835415a4002f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6491410a223140540a00e828ca8354158500ab88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6491410a223140540a00e828ca8354158580aa88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6495410a223140560a00e828ca835410aa818188"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S094.C028
