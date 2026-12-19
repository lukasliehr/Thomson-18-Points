import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337782 through 337804 of forest segment 164 (10 roots,
walk cost 960). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C174
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "c5580ef6c18a0a4448a06e1a9805a5e8309b1810253ba1486f7190502121048520a8aa9549a008600b0201c18000000000000000000000000000000000000000000000001bfe7190502120148120a88b8049a00954455413c20130544c228163621af21dc17408129d2f8984d58d0c02a725857190502101048520a8aa9549a008600b0203c100000000000000000000000000000000000000000000000017fe5190502121148100a88b8049a0095445541ac200cd02de470ce16162a12608285ab81dc4101313314343ce30a15190502121148100a8898049a0095445541ac200000000000000000000000000000000000000000000000023fe5190102121148100a88b8049a0095445541ac20040521666146149e2f23a0d2848202daf3b8cc50d31440618b93190502121048520a8aa8149e022a210c003428002311ca7c4e908cac42db05016d0904c40d2f2b8d03c4618b93190502101148520a8aa8149e022a212c003028"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "87190502121148520a8ab9549e0086003c10302867190502121148520a8ab9549a008600b0203c1877190502121148520a8ab9049e80860055402c30"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77190502121148120a88b8049a0095445541bc20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "87190502121148120a88b9549a0095413c00b02877190502121148120a88b8049e00954455413c20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "67190502121148520a8ab8149e022a212c003428"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "77190502121148520a8ab8049c022a8401517c2067190502121148520a8ab8049e022a8401513c20"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "77190502121148520a8ab8049a822aa12c20a028"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S164.C174
