import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 217717 through 217725 of forest segment 106 (6 roots,
walk cost 902). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S106.C064
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "23fe49d4502022140540a40a8a89a805540558140880000000000000000000000000000000000000000000000023fe49d4502022140540a4028a89a805540558140880000000000000000000000000000000000000000000000017fe49d4502022140540840e8a89a8055405581408820b43409510c360a27785c52c46171e0b63c89029061374499349d4502022140500a4068a89a805540558140880000000000000000000000000000000000000000000000023fe49d4402022140540a40a8a89a80554055814088143605c9440510348659caf4280d33c7162c440960971c8c15349d4402022140540840e8a89a805540558140880000000000000000000000000000000000000000000000023fe49d4402022140460a00e8a89a805541809155000000000000000000000000000000000000000000000000023fe49d4402022140460200e8a89a80554181915500000000000000000000000000000000000000000000000001ffe09d4402022140560200e8a89a80554181915500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "849d450a023140540a00e8a8da80554181910508849d4502022140560a40e8a8da80554180915500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d4502022140560a00e8a8da80554181915500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "849d4502022140560a00e8a8da80d54101915500"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "649d4502022140540a40e8a8da80d54055814088"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "649d4502022140540a40e8a8da80d54155010188"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S106.C064
