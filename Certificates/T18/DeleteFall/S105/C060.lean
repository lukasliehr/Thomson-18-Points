import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215466 through 215466 of forest segment 105 (1 roots,
walk cost 338). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C060
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "16930dd18314d29c820a00f62c0d42a29808cf395c418771c6949d460a020140540a00e8a89a0095009520179002543542024d03adcc792230a065710cd53ce98080c8af8ac3b49d450a020140540a00e8a89a009502152017900e36020e4b51112c24328af4340c53cc25a623092072b8ef08349d450a020140540a00e8a89a009500952017900e36020e4b51112c24328af4340c53cc25a623092072ba56d1449d450a020140540a00e0a89a009502152017900453b1230203033dab72a240a0c32b8826a9e7801914acab47849d450a020140500a00e8a89a009502952017900ca3bc61289686260e69220095c419d30321f1589aa60072870495450a020140540a00e8a89a009502952017901702a1a30322f238e14a8c24c1066aa221b8a179d8022fbdda6495450a020140540a00e8a89a009502950017901c53918f5452d4186112c10501914344b49de6838a3204ba986495450a020140540a00e8a89a009402952017900c85b465090ea6260e78a200946471de834131629a25813bd57495450a020140500a00e8a89a00950295201790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d470a020140540a00e8a89a009d0295201790"⟩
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
end Thomson18.Deletion.Images.Fall.S105.C060
