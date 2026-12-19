import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 382977 through 383145 of forest segment 187 (12 roots,
walk cost 927). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S187.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "12d13ce4538d10c0082b06b419ca8080b891a91b02f3960c14941d440a028140500d70285145426820aa0107080000000000000000000000000000000000000000000000023fe41d440a028140500d70285045426820aa0107080000000000000000000000000000000000000000000000023fe41d440a028140500d70085145426820aa0107080672300e3343013d0a8ad251a0cc538440960b03e274b596c614190702128148500d702051454140205784d05012d13ce4538d10c0082b06b419ca8080b891a91b02f3942061201d440a028140500d70285145426820aa0107080c91c501735ec3ac442a8107012b520c2834f1191e560499c550190702128148500d7028514542682280505780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "741d0702128148500d702051454548215784d010841d0702128148500d6020514547682117845088841d4702128148500d702051454540215704d050"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "741d0702128148500d702051454540215784d050"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "741d4702128148500d702851454268228051570084150702128148520d702051454558215584d01084150702128148500d702051454558215784d010841d0702128148520d7020514547682055810188"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "841d050a029148520d70285145436821aa015080741d0702128148500d7028514542682280515780"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "641d450a028140500d70285145436821aa011708"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "841d050a029148520d60285145436821aa055080"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S187.C000
