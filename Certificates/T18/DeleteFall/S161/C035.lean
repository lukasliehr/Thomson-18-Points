import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 331388 through 331430 of forest segment 161 (10 roots,
walk cost 743). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S161.C035
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "49230303c50f1a80b718ad5310303886825620bcf1697bd8197118302120148500a0a8905d4127801151055400612c1113b84d0308b3254f6380a41881135637962981ccdcf27118302120148500a0a8905d4127001151055400806394649c615960d13e280944e23ced5814c345234411cc123118102121148520a0aa955d41278010c0034180000000000000000000000000000000000000000000000017fe3118102121148520a0aa955d41270010c003418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "77118102121148520a0aa955d41278013c00301877118102121148520a0aa955d41278012c00341877118102121148520a0aa955d41278012c101418"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "87118302121148520a0aa905d41278013410554077118302120148520a0aa905d412f00155105540"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "87118302121148520a0aa955d41268013400b018"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "67118302120148520a0aa905d412780135105540"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "87118302100148520a02a955d0127a012511a8a08711830a121148520a0aa905d41268005541b010"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "77118302120148520a0aa955d4126a010501a418"⟩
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
end Thomson18.Deletion.Images.Fall.S161.C035
