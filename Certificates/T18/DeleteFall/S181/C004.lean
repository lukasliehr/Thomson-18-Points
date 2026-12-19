import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 370739 through 370888 of forest segment 181 (26 roots,
walk cost 2308). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S181.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "17fe699c102128140000e01e8505542d40057014a080000000000000000000000000000000000000000000000017fe6998102128140000e01e9505542d40057014a080000000000000000000000000000000000000000000000017fe698c102128140000e01e9505542d40057014a080000000000000000000000000000000000000000000000023fe698c102128140000e01e8505542d40057014a08149838074184f1c48d5958133d0e2047182d8a114e90358b50c698c102128140000e01e1505542d40057014a080000000000000000000000000000000000000000000000017fe6918102128140000e01e9505542d40057014a080eb019af82a22605051a48e4ad8069e0a1162e2046833e37ced690c102128140000e01e9505542d40057014a080000000000000000000000000000000000000000000000023fe619c102128148400e01c9515502d4005501030812a185cc59624801e2418ed49cad0317088c22521e471804910499c102128140000e01e8505542d40057014a0812a185cc59624801e2418ed49cad0317088c22521e4718055104998102128140000e01e9505542d40057014a080000000000000000000000000000000000000000000000017fe298c102128140000e01e9515542d40057014a08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699c102128148400e01e9515542d40054014708"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699c102128148400e01e9515542d40055014308"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7699c102028148420e01e9515542d40155010a10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6699c102128140400e01e9515542d40057014a08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "76998102028148420e01e9515540d505801555008699c102128140400e01e9515542d40157010a08"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7699c10a029140420e01e9515540550580110318"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "56998102029148420e01e9515142d5055400a820"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "76998102028140420e01e9515142d5855500a820"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7699c10a029140420e01e9515142d180a8202a10"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "8699c10a029140400e01e9515540c2858010ab107699c10a029140420e01e9515042d580a8200a28"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "7699c10a029140400e01e9515142c280a820ab10"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨2,hex% "8699c10a029140400e01e9515042c280aa20ab107699c10a029140400e01e9515442c2802a20ab10"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨8,hex% "869dc10a029140400e01e951554015818510a018769dc10a028140400e01e9515540558185111408769dc10a029140400a01e9515540540185100b98769dc10a029140420a01e9515540540181100b98869dc10a029140420e01e9515540540183100a18869dc10a029140420e01e951544054018b102a20869dc10a028140400e01e951554054018a1117088699c10a029140400e01e9515542c2808310aa08"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "669dc10a029140400a01e9515540548185100b90"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨2,hex% "769dc10a028140400e01e951554015819510a018769dc10a029140400e01e9515540508185102b10"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append (single data14 hit14)))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 26 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S181.C004
