import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 373961 through 374726 of forest segment 182 (35 roots,
walk cost 2648). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S182.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1bfe490450a229110420e01e9505c0a5505c0240310128644a01904a341af3adc1718812bc488c0676a96903319807091450a229150420e01e950dc0120358100aa08170338235104c434f1495e02402e3222b19caf129896833cc14091450a229150400e01e950dc0120358100ab08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7491450a229150420e01e950dc0120358300aa086491450a229150420e01e950dc0120358100ab08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7490c50a229150420e01e9505c025505c0250310"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74908502228158420e01e9505c02d505c0215508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "84918502229150420e01e950dc02c1855400aa10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "7491c50a229150420e01e950dc02c080ab0081187491c50a229150420e01e950dc02c080aa10031874918502228150420e01e950dc02c1855500aa10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7491c50a229150420e01e950dc02c0808310aa08"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7495c70a228150400a01e950dc00168134100b90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7490450a229150420e01e9505c0a5505c0250310"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "84910502228150420e01e950dc0ad585540105087490450a229150420e01e9505c0a5585c025011074910502228158420e01e950dc0ad50554010508"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "74910502229150420e01e950dc0ac1855400aa10"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "74910502228150420e01e950dc0ac1855500aa10"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨4,hex% "769d470a228150400a01e950c808168134100b90869d450a229150400a01e950c808548185100b90869d450a229150420a01e950c808540181100b986491450a229150400e01e950dc0ac0810510ab10"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨3,hex% "8499450a228118420401f15140d74025aa01158084990502328118420c01f15140d74025a8055500749d430a028100400c01f15140d74022aa213f00"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨2,hex% "8691410a228110420401f95140d35405ab011580849d4702328118400401f15140d7402153001588"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "7695410a228110420401f95140d35401ab011580"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨1,hex% "6695410a228110400401f95140d35401ab011588"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "6695430a228110400401f95140d354012b011588"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨3,hex% "8691410a029110420801f95140d35505a9000b888691410a028110420401f95140d35505ab01158076954302328118400401f95140d3540153001588"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨4,hex% "8695430a028110400401f95140d355013b0015887695430a028110400401f95140d355012b0115888695410a028110400401f95140d35501ab0115887695410a028110420401f95140d35501ab011580"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append (single data18 hit18)))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 35 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S182.C006
