import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 290238 through 290244 of forest segment 141 (5 roots,
walk cost 502). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S141.C031
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "20f629a83122e0aca0124674c6086bcce1300b2a823391015ac495c11a022150140a00d128340254203a201780122035463860f2ba23611682a50670c2d8816c3889053e2d1b2495c118022150140a00d128360254203a20178012203d463860e2b62c191682a5c83102d8816c3887053fb4673495c118022150140a00d128340254203a20178020f629a83122e0aca0124674c6086bcce1300b2a823391009ac495c112022150140a00d128360254203a201780186205308adaa395001386f5b0024c548694f033c237134bc6c495411a022150540a00d920340254203a2017881aa1aca8386022022c7a5c62a461891d01316069de851b72dba495411a022150540a00d920340254203a2017800000000000000000000000000000000000000000000000023fe495411a022150540a00d9203402542032201788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "4495c11a022150540a00d928360254203a201788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c11a022150540a00d928378254200b800d28"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495c11a022150540a00d928370254200b801d28"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8495c11a022150540a00d928378254200f800c288495c11a022150540a00d928370254200fa01428"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S141.C031
