import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 368791 through 368866 of forest segment 180 (18 roots,
walk cost 1201). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S180.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1623114f4392d1b0053c4301018a41a2d4ac6f238f0097408634910502228150420e01e8509a0295855102a0600e4488cc5c4b00bc085386d520c2031637922d4c02e3963a04b4910502228150420e01e8509a0295855100b0600c4409ab540af0b8074c46c129066818b1bc914c02e3976190a4910502228150420e01e8109a0295855100b06006e6284769905491eb88201184b05bc8e3a58a41a2d00a6cc224910502228150420a01e8509a0295855502a0600000000000000000000000000000000000000000000000023fe4910502228150420a01e0509a0295855502a06006728951735ec4910032c306012b5204d3960379a2e090054744910502228050420e01e8509a0295855500b060"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8481450a229158420e01e850560ad504c010d02884900502228158420e01e8505e0ad505c02155088491450a329158420e01e8509a02d402a0409068"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "84914502228158400e01e850de0ad5005501430874914502228158420e01e850de0ad50055014108"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "8491450a229158420e01e8509a02d502b04090288491450a229158420e01e8509a02d502a04090688491450a229158420e01e8509a02d502a060106884914502208158420e01e850de0ac5015502a810"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8490450a229150420e01e8505e0a5585c0250110"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7490450a229150400e01e8505e0a5585c0250510"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7490450a229150420e01e850540ad585c000d068"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7491050a229150420e01e850de0ac1855000aa10"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "84910502229150420e01e850de0ac1855400aa10"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "64910502228150420e01e8509a02d5855502b060"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "7491450a229150400e01e850de0ac0810510ab1074910502228150420e01e850de0ac1855500aa10"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "7491450a209150420e01e850de0ac082a8008b18"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 18 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S180.C007
