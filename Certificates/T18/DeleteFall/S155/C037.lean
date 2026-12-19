import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 318694 through 318784 of forest segment 155 (12 roots,
walk cost 983). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S155.C037
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "12b4446050a01799cc395a4724e50920b8bc66101aa4322d40d4954702120108540a8aa00e9a802122a500555004a3910f4b86d0302b344b01018a418905b5e30b93129f40c634954702120108540a8aa00e9a802122a5005450"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "84954702120108540a8aa00e9a80aba20502a4288495470a120108540a8aa00e9a808922a52015507495470a120108540a8aa00e8a808ba48422a50884954702120108540a8aa00e9e000ba15212352074954702120108540a8aa00e9a000ba15212b520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74954702120108540a8aa00e8a80a126a5205550"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "64954702120108540a8aa00e8a80a926a5201550"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "64954702120108540a8aa00e8a80aba48422a508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "74954702120108540a8aa00e9a80a1a2a520551084954702120108540a8aa00e9a80aba2a500842884954702120108540a8aa00e8a80aba4a4222508"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "64954702120108540a8aa00e9a80a122a5205550"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S155.C037
