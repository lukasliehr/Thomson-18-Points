import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 368023 through 368226 of forest segment 179 (22 roots,
walk cost 1151). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S179.C009
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "1bfe491411a229150400e01e8509f02c080ab008118"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7491411a229150420e01e850df02c080ab008118"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491411a229150420e01e850df02c0808310aa08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "7491411a229150400e01e850df02c280ab0081188491411a229150400e01e850df02c2008510ab087490411a229150400e01e8505f02c285c020ab10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "8495411a229150020e01e8509a00d1822a12b8208495411a229150400e01e8509a0055818512b8207495411a229150420e01e8509e005581811238208495411a229150420e01e8509e005501831238208491411a229150400e01e850df02c2808310aa08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨7,hex% "84954312228150000e01e850df00b8022a10171884954212228150400e01e850db003f816011a8208495431a228150400e01e8509c009d801512782084954312228150400e01e850df000f817010281884954212228150400e01e850db001f817011a8208495411a228150420601e8509a00d5811582b8207495411a229150020e01e8509c00d1822a127820"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨4,hex% "8495431a228150000e01e8509c008b832a1278208495431a228150000e01e8509a008b832a12b82084954312228150400e01e850df00b4001f10501884954312228150400e01e8509c00bd8015127820"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "6490410a229150420e01e8504f0ad585c000e028"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S179.C009
