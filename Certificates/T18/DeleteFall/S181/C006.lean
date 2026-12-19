import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 370907 through 370928 of forest segment 181 (9 roots,
walk cost 1032). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S181.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1a4428f08bd8e1a4450182b5b1488a40e33da2240e508c44c2c69dc10a028040400e01e95145405a0190102f000000000000000000000000000000000000000000000000023fe69dc10a028040400e01e95045405a0190102f000000000000000000000000000000000000000000000000023fe69dc10a028040400e01e15145405a0190102f001902b86a5bc91034460a0e94414e3456c008247a5a519c7147529dc10a029140400e01e9514540d0802b0021180000000000000000000000000000000000000000000000023fe299c10a029140400e01e9514540d0802b002118"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869dc10a028140400a01e9515540568194100b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769dc10a028140400e01e9515540528194102b10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "769dc10a028140400e01e9515540d28114102b10869dc10a028140400e01e9515540520194102f10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669dc10a029140400e01e9515540d2802b002118"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "769dc10a028140400e01e95155405a8190102b10769dc10a029140400e01e9515540d2002b002518"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "869dc10a028140400e01e9515440da002a202f10669dc10a028140400e01e95155405a0190102f10"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S181.C006
