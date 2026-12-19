import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 299761 through 299762 of forest segment 146 (2 roots,
walk cost 116). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S146.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "23fe495410a022150540a00d3803201170074402ea00000000000000000000000000000000000000000000000023fe495410a022150540200d3003681170074402f801492b5e058891384ce40e0c405a47017180ce57a44a332a5088495410a022050540a00d3003681170074502f80000000000000000000000000000000000000000582e820327ff495410a022050540a00d3003681170074402f80000000000000000000000000000000000000000582e820327ff495410a020150540a00d3003681170074402f801492b5e058891384ce40e0c405a47017180ce57a44a332a6c88495400a022150540200d3803681170074502f800000000000000000000000000000000000000000000000023fe495400a022150540200d3803681170074402f801492b5e058891384ce40e0c405a47017180ce57a44a332a6488495400a022050540a00d3803681170074502f80000000000000000000000000000000000000000582e820327ff495400a022050540a00d3803681170074402f800000000000000000000000000000000000000000000000013fe495400a020150540a00d3803681170074502f80000000000000000000000000000000000000000582e820327ff495400a020150540a00d3803681170074402f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8495410a022150540a00d3803601170074503fa06495410a022150540a00d3803681170074502fa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S146.C010
