import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103104 through 103115 of forest segment 50 (6 roots,
walk cost 620). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C011
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "10f634651192753971092002060673ca74c50a609ab1831a00a5118112120108520ac0a85495532044f0013d000cb4b8081342c2c550391e33102e522057b0713880b4b76e8355118112120108520ac0a85495532044e8011508000000000000000000000000000000000000000000000001bfe5118112120108520ac0a85495532044e8005d0810e52c061306d24530395e131030429cf2c46c11d2b0377982b5118112120108520ac0a85495532044e8005d0008a63c4d1b8090c0b141967219ca63c3040c022c56d3a4f4c685118112120108520ac0a85495532044e8001d080000000000000000000000000000000000000000000000017fe5118112120108520ac0a85495532044a80155080000000000000000000000000000000000000000000000023fe4118112120108520ac0a85495532044e8011508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "65118112120108520ac0a85495532054f0013d08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "65118112120108520ac0a85495532054f8011d0875118112120108520ac0a85495532054fc010d08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "75118112120108520ac0a85495532054e8015d08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "85118312121108520ac0a85495532054d401a40885118112021108520ac0a854955320555405aa08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S050.C011
