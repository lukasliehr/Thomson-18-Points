import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 398352 through 398467 of forest segment 194 (7 roots,
walk cost 198). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S194.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "16a380d1190486260e695e16142419e30321ed129690383307b415470a328010400d70285140e00f84e04050480207404d7c50b38cc4628a95396f60d02024e5090cd8c04dd18415470a128010400d70285140e00f84e04050480000000000000000000000000000000000000000000000023fe415450a328010400d70285140e00f84e04050481e51b1a788a000acc44b90a5a6226b8c018585811ea3a0b69bc415440a028140500d702ad1454055010714d000"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "7415470a328110400d7028d140e08f84d040a0486415470a328110400d7028d140e08f84e04050488415470a228110400d7028d140e09f84e040504874154702228110400d703bd140e09c0150101f108415470a229110400d7028d140e09784e04050487415450a228110400d703bd140e09c01a0101f10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7415450a028140500d702ad14540d5011714d040"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S194.C002
