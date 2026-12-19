import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 393434 through 393634 of forest segment 192 (22 roots,
walk cost 822). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S192.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "1c27b0875407103428494cb429f13380b191811353029fc240a6118102029140520d30295195409581d481a01020a39471404465bd8e491a0644c4094f01ade8709a95023384d6118102029140420d30295195409581d481a010"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "761d8702128148500d702951454080c103105590861dc50a029140500d7029514540d2002b100518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7615c30a021140400d700951954503ae00212f00861d8702128148500d702951454081c055800198"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "7615c10a021100400d702951c14403b1af04a8208615c10a021100420d702951d04403b1ab00aa206615c10a021100420d702951c14403b1ab04a8208615c30a021140400d700951d04503a12f00aa208615c30a021140400d700951c04503a12f04aa207615c10a021140420d700951d54503a1a1002b08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "7615410a029140500d702151d5472021a5002b0876158302120108400d702951c04403b15784aa208615c302120108400d702951c14403b15704a8207615c302120100400d702951c04403b15f04aa20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "86158102029148520d302951c040d501d484aa2086150302128148500d702151d04720215780aa208615430a128140500d702151c14720211f04a8207615430a029140500d702151d04720212f00aa208615430a029140500d702151c14720212f04a820"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "66118102029140520d302951d5409581d481a018"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "7615c10a029140500d702951d540d2002b1005188615c10a029140500d702951d5409281a0102b10"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S192.C008
