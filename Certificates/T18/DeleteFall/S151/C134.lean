import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 310252 through 310475 of forest segment 151 (14 roots,
walk cost 552). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S151.C134
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "c80352b829c3790e51303102ce97098a6c0b1219030be414534110502120108500a8aa40f5422d4055504d42000b605ee5444d19c86820a950dac43e0b008c4094e9746bac454110502120108500a8aa40f44a2d4055504d420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "84910502120108520a8aa40f56a2d4055504d02084910502120108520a8aa40f44a2d4055504f42084910502120108520a8aa40f46a2d4055504f02084910502121108520a8aa40f5422d4055404d52084910502121108520a8aa40f54a2d4055404d420849d4702120100500a8aa00fd020afa441205508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74910502120108520a8aa40f54a2d4055504d420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "84910502120108500a8aa40f44a2d4055544f42084910502120108500a8aa40f46a2d4055544f02084910502120108520a8aa40f5422d4055504d520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74910502120108500a8aa40f54a2d4055544d420"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "84914502120108500a8aa40f44a2d4015544f42084914502120108500a8aa40f46a2d4015544f02084910502120108500a8aa40fd422d40555445520"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S151.C134
