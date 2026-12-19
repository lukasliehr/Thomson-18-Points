import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 316631 through 316641 of forest segment 154 (7 roots,
walk cost 1244). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "16c01e297a9c468cc22a030681693c22a609c51a0c40bc1f4154994502120108540a8aa00a9aa2d400550143481a51a8c770622621690408f4880b89cae2198d805e850e3700c4990502120108540a8aa00e9aa2d4055240154018b238c26862080de92a14749cae5c6012080d1bccc521ae40d4990502120108540a8aa00e9aa2d4055040154802678cac23411140e97290b419e353002204b06adc78a5008834990502120108540a8aa00e9aa2d405504015402091354561220785c71990b4c4e572c0d804826286f322044854990502120108540a8aa00e9aa2d405504015081a60218a82de470ce22a43102d278b54c138b01a0c40beb102c4990502120108540a8aa00e9aa2d4055040144818d381701446f220a1724ca53103845a0119e129d2b23b8140f4990502120108540a8aa00e9aa2d40452401548048810ed0b8111b12b7954643c6a618812c1a0138f15a7f74374990502120108540a8aa00e9aa2d4045240154012f1354561200885c71990b3a60572c0d884826286f323658754990502120108540a8aa00e9aa2d4005401434816f234c26060088dc92a1473a60572e212080d1bccc5225a8ae4990502120108540a8aa00e9aa2d400540141480000000000000000000000000000000000000000000000017fe4990502120108540a8aa00e9aa0d4055040154814e2b12268e20805e621d6849cb05b8316804478d4c321a7cce4990502120108540a8aa00e1aa2d400540143480000000000000000000000000000000000000000000000023fe4990502120108540a8aa00e1aa2d400540141480686052f23811140e56acca4198a1bc406c0a122e27726718384990402120108540a8aa00e9aa2d4055040154814234064582254b90f0b4ec4b886101713942f431b01ab6fc444990402120108540a8aa00e9aa2d40452401548048810ed0b8111b12b7954643c6a618812c1a0138f15a5b944c4890502120108540a8aa00e9aa2d40550401548"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74990502120108540a8aa00edaa2d40552401548"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74990502120108540a8aa00edaa2d40543405508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "84994502120108540a8aa40edaa2d4005501414864990502120100540a8aa00edaa2d4055a00174884990502120100540a8aa00edaa2d40558001f48"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "64994502120108540a8aa00edaa2d40055014348"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "84994502120100540a8aa00edaa2d40055014b48"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C042
