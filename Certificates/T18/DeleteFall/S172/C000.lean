import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 352276 through 352376 of forest segment 172 (5 roots,
walk cost 641). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S172.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe615c70a228140400a01d7010a8350003d000b880418a983020872b96d33e0978446234ae029033a59182e86866615c70a028150400a01d7010a8350011d000b880000000000000000000000000000000000000000000000023fe4150502221150420601d7014a827010ab01544012b199c88860a788ad600875a4ed20e088b00e285e6509e8478215c70a028150400a01d7014a8350003d000b8822b3a40f8354c298820a06e8ad8052209709e6394241b5e8146215c708028150400a01d7014a8350003d000b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "74150702328158400e01d7014a8250066031574074154702328150400e01d7014a82500660315f006415470a228150400e01d7014a82500660313f00"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7615c70a228150400a01d7014a8350013d000b88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "64150502229150420e01d7014a837011ab015440"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S172.C000
