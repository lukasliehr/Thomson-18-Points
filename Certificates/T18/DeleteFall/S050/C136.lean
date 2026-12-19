import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 104042 through 104146 of forest segment 50 (16 roots,
walk cost 523). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C136
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "e5820045b1ed13a261a42a2bd264296013a24830670b4d248a711811a021100520ac0a8549052a800aa90aa200c4185ca641e869e29588a02a92d3ac6c220d10c1e27019ddab711811a021100520ac028549052a800aa90aa200000000000000000000000000000000000000000000000023fe711811a021100520a00a8541542e801aa8602a01822acea400cf4ba2d0907028106245cc3ada9788301aadbdab711811a0211005208c0a8549052a800aa90aa2022b2b4661301023d2e0a1478a0c472a012880c79dab1a6514a3311811a021100520ac0a854d042a800aa90aa200000000000000000000000000000000000000000000000023fe311811a021100520ac0a8549052a800aa90aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "8711811a021108520ac0a854954278013a1602a06711811a021100520ac0a854d052e801aa90aa207711811a021100520ac0a8549542e801aa9602a07711811a021108520ac0a854d052e801aa10aa208711811a021108520ac0a8549542e801aa1602a0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "7711811a021100520ac0a854d05278013a90aa208711811a021100520ac0a854954278013a9602a08711811a021108520ac0a854d05278013a10aa20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "8711811a121108520ac0a854d0527400aa2158108711811a121108520ac0a854d0527000aa2178108711811a121108520ac0a8549542700602a178108711811a021100520ac0a854d55274011a8058188711811a021100520ac0a854d0527c011a90aa207711811a021100520ac0a8549542f8012a9602a0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7711811a021108520ac0a854d052a900aa24aa107711811a021100520ac0a854d552740112805a18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 16 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S050.C136
