import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 395898 through 396075 of forest segment 193 (21 roots,
walk cost 1755). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S193.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8615410a021140420d70395100ef5501a1002b088615010a021140420d30395100ef5501ab01d080"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7615410a020140400d70395100ef5501b5002b08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7615410a020140400d70395100ef5501b4002f08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7615430a020140400d70395100ef55002b013508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨6,hex% "761d4302120150400d70380100e955015f045460761d430a120150400d70380100e955011f045460761d430a020150400d70380100e955013f045460861d430a021150400d70380100e955012f045460861d410a021150400d70395100e95501a5002b0886150302120140420d70395100ef55010b015580"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "7615410a021150400970395100eb5501ad000b288615010a021150420d30395100eb5501ab01d080"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7615410a021150400d70395100eb5501a5002b08"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7615410a020150400d70395100eb5501b5002b08"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨6,hex% "861d450a221150400d70395100e8d2802b002118861d450a220150400d70395100e8d28114102b10861d050a221150420d30395100e8d481d0800b10861d450a220150400d70380100e8d5011714546086154302020150400d70395100eb55002b0175087615410a020150400d70395100eb5501b4002f08"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 21 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S193.C006
