import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 107825 through 107836 of forest segment 52 (4 roots,
walk cost 1058). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S052.C072
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1e5381245320d8b906588233a6264286b695e4830020b8b847d7118302120108520a408955d0123a00aaa025101023ae05485e070da62458a13527285c05c5e460cd0520bf0fd7118302120108520a408955d0107a00aa8025100000000000000000000000000000000000000000000000023fe7118302120108520a40895550123a00aaa02510000000000000000000000000000000000000000000000001ffe7118302120108500840a955d0127a00aa812500000000000000000000000000000000000000000000000001ffe7118202120108500a40a955d0127a00aa81250010c12c904c46e03427794ca53068341c05c4811352f29d420717118102120108520a40a955c0106a04aa81ac100000000000000000000000000000000000000000000000017fe7118102120108520a408955c0106a04aa81a9101a938caa5c18f33828880441a9068a56c811e7681c128a6a1646118102120108520a40a955c0106a04aa81a910"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "67118302120108520a40a955d0127a00aaa12510"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77118102120108520a40a955c0126a04aaa1ad10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77118102120108520a40a955c0127a04aaa12d10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "77118102120108520a40a955c0127804aaa13d10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S052.C072
