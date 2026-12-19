import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 191019 through 191105 of forest segment 93 (9 roots,
walk cost 1153). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S093.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe4954302220140540a00e8289e80b5022d0015901264062f5b94d29c821b0106818a409698bcd039464706e54984954302220140540a00e8289e00b102352015900ae09e021a9b1490cc5bd00434504906a385c58996c783bc6824954302220140540a00e8289e00b102350015900000000000000000000000000000000000000000000000023fe4954302220140540a00e8289e00350235001590"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64954302220140540a00e8289e80b5422d205590"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "44954302220140540a00e8289e00b5423d205590"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "84954302320148540a40e8288a80aac4a8220d2874954302320148540a40e8289e00aac205023c2864954302220140540a00e8289f00b5421d205590"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "84954302320148540a40e8289a00aac21d00b82874954302320148540a40e8289a00aac2ad00942874954302320148540a40e8288a80aac48422ad08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "84954302320148540a40e8289a00aac23d00b028"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S093.C012
