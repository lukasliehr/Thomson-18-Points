import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 368311 through 368321 of forest segment 179 (5 roots,
walk cost 698). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S179.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "23fe4914502229150420e01e8509c010835aa0050301a9644c01904a3add0415e1710258bcc880ced12969033e38454914502229150420e01e8509c001835aa0050300000000000000000000000000000000000000000000000023fe4914502229150420e01e0509c010835aa005030000000000000000000000000000000000000000000000001bfe4910502229150420e01e8509c013835aa05500010620151735ec494613ac506012b5204d3c47033ca1238a9c704910502229150420e01e8509c003835aa055000000000000000000000000000000000000000000000000001bfe4910502229150420e01e8409c013835aa055400000000000000000000000000000000000000000000000001bfe4910502229150420e01e8409c013834ab0554000cb7450020c2a3bdb02a582710cf28608134f11ad404b0300804910502229150420e01e8409c012834ab0554001278456010466531ed415c473ca1219a788e081012b533a6c454910502229150420e01e8409c003835aa0554001667c5200888753a0d2a183715e620627689101a40a5b2bb06e4910502229150420e01e8409c003834ab055400000000000000000000000000000000000000000000000001bfe4910502229050420e01e8509c013834ab05540012c0102f8390d1146b899471ad8a440818a402338a76bc3dc314910502229050420e01e8509c003834ab055400"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7491450a229158420e01e8509c011835aa0050307491450a229150420e01e8509c0038322055ab00"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7490450a229150420e01e8501c013835ab05c020"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74910502229150420e01e8509c013835ab055400"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6491450a229150420e01e8509c011835ab005030"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S179.C015
