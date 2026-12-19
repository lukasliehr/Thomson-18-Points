import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 352099 through 352237 of forest segment 171 (22 roots,
walk cost 1741). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S171.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "23fe6158302328150000e01d701428254014a4057001ea74166404e28b48c014693ba2f311b002d2c1142850c461a56158302328150000e01d6014a8254014a4057000000000000000000000000000000000000000000000000023fe6158302328150000e01d6010a8354014a405700000000000000000000000000000000000000000000000001bfe6158302128150420e01d7014a835400554101480000000000000000000000000000000000000000000000023fe6158302128110400e01d6014a8354014a4057000000000000000000000000000000000000000000000000023fe6148302328150000e01d7010a8354014a4057000000000000000000000000000000000000000000000000023fe6148302128110400e01d7014a8354014a4057000000000000000000000000000000000000000000000000023fe4158302328150000e01d701428354014a4057001653b40f5412c418612444e129807222b49de680ca1236ed848415410a229150420a01d70142827410a9000b880ab4a221300e46a9d060de26902538e067b92b8a04062b0f423415410a229150400e01d70142827411a1002b080000000000000000000000000000000000000000000000023fe415410a229150400e01d70142826411a1002b081cd214508bd89320233a80b5b151824024186773c8d286ed848415410a229150400a01d7014a83740129000b8820a6a568784e28b883015863c566785b0731201148850ebe1b22158302328150000e01d6014a8354014a4057000000000000000000000000000000000000000000000000023fe2148302328150000e01d7014a8354014a405700"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "66158302328150400e01d7014a8354014a405708"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76158302328150400e01d7014a8354014b405508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7615c302328150400a01d7014a83540155010b88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76158302328158420e01d7014a83540055410148"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8415410a229150420e01d7014a8274024831ab0086158302328158420e01d7014a83540105405448"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "6411c10a229150420e01d7014a8374012b01a048"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨10,hex% "84158302328158420e01d7014a8374010540544884158302328158420e01d7014a8374005541014874158302328158400e01d7014a8374010340554874158302328150400a01d7014a83740155410b8884158302328158400e01d7014a8374011740504884118302328150400e01d5014a8374015f45a04074158302228150400e01d7014a8374012b40554884158302228150400e01d7014a83740168405f088411c30a229150420e01d5014a8374012b05a04084158302228150400e01d7014a8374002b017548"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "74150102229150420e01d7014a837411ab015440"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "8415410a229150400a01d7014a837411ad000b886415410a229150420a01d7014a837411a9000b88"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "6415410a229150400e01d7014a837411a5002b08"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "8415430a229150400e01d7014a8374102b012508"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S171.C014
