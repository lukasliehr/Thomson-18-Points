import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 361364 through 361403 of forest segment 176 (6 roots,
walk cost 399). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S176.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "44786114a1405958e199a7635e4094e95a80234071721cfc794914502128140000e01e85145437805a8011f00044786114a1405958e199a7635e4094e95a80234071721cf8794914502128140000e01e85145437805a8005f00044786114a1405958e199a7635e4094e95a80234071721d08794914502128140000e01e85145437025a8005f00044786114a1405958e199a7635e4094e95a80234071722899754914502128140000e01e85141437805a8011f00044786114a1405958e199a7635e4094e95a80234071722865754914502128140000e01e85141437805a8005f00000000000000000000000000000000000000000000000001ffe4914502128140000e01e85141437025a8005f00000000000000000000000000000000000000000000000001ffe4914502128140000e01e85045437025a8005f00000000000000000000000000000000000000000000000001ffe4914502108140000e01e85145437025a8005f000c4141116b1cb3a8232a40f638095a906134f11c08f286f19840914502128140000e01e85145437025a8005f00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4702128148400e01e8514542680157029050"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64914502128140400e01e85145437825a8015f00"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "7491050a029140420e01e85145437825ab0550008491450a029148420e01e85145427005aa0270507491450a029148420e01e85145426805aa02b0508491450a129148420e01e85145426805a802b050"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S176.C006
