import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 53261 through 54425 of forest segment 26 (33 roots,
walk cost 845). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S026.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1ffe691c10a021108540a80a0064aa25544aa0107c00000000000000000000000000000000000000000000000023fe495c30a020110540a80a00642a275003e0007c0000000000000000000000000000000000000000000000001ffe495410a021110540a80a0064aa37401ac000fc01ca119f06a5003acac20471031b1590d0524ee28c2f120ec892491c10a020118540ac020064aa27504aa0115c00d1500e91342e2bc9060d68810c850c2f601b13944b4b945439491c10a020108540a80a0064aa35505aa0115c0123534c13962e809807916849c687142f8816d50a06613ed5be491c10a020108540a80a0064aa35504aa0115c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8491c10a021118540ac0a0064aa37505aa0105c05491c10a020118540ac0a0064aa37505aa0115c07491c10a120118540a80a0064aa37505a80117c08495c30a320110540a80a0064aa374011e0007c8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "8495c10a021110540a80a0064aa37501ac000fc88495c10a021110540a80a0064aa37501aa0107c88491c10a021110540a80a0064aa37505aa0107c88491c10a021118540a80a0064aa37505aa0107c0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "7495c30a020110540a80a0064aa375013c000fc87495c30a021110540a80a0064aa375012e0007c88495c10a020110540a80a0064aa37501ba0017c87495c10a021110540a80a0064aa37501ae0007c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨7,hex% "8491c10a021108540a80a0064aa37545aa0107c08491c10a020108540a80a0064aa37545aa0117c08495c302120110540a80a0064aa375015a0017c88495c302120110540a80a0064aa375015a8015c87495c30a120110540a80a0064aa375011e0007c88495c30a020110540a80a0064aa375013a0017c87495c30a020110540a80a0064aa375013e0007c8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "8695c30a020110540a80a0064aa355013e0007c88695c30a020110540a80a0064aa355013c000fc88695c10a021110540a80a0064aa35501ac000fc88691c10a020118540ac0a0064aa35505aa0115c08691c102120118540ac0a0064aa35505a80155c0"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨5,hex% "8695c30a021100540a80a0064aa355412e0007c87695c10a021100540a80a0064aa35541ae0007c88691c10a021108540a80a0064aa35545aa0107c07691c10a020108540a80a0064aa35545aa0117c08691c10a020108540ac0a0064aa35545aa0115c0"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "8695c302120100540a80a0064aa355415e0007c88695c30a120100540a80a0064aa355411e0007c88695c30a020100540a80a0064aa355413a0017c88695c30a020100540a80a0064aa355413e0007c8"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 33 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S026.C000
