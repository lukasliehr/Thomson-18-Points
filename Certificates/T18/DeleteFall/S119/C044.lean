import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 244342 through 244379 of forest segment 119 (13 roots,
walk cost 1855). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C044
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "4b51d8f28d20345100b48e311801360f495c7585511a0739be6990102023140560200eaa88a80d40554000b900000000000000000000000000000000000000000000000023fe6990102023140560200eaa08a80d40554000b900000000000000000000000000000000000000000000000023fe6990102023140560200e8a88a80d40554000b900000000000000000000000000000000000000000000000023fe6990102023140560200caa88a80d40554000b900000000000000000000000000000000000000000000000017fe6910102023140560200eaa8ca80d40554010b900000000000000000000000000000000000000000000000017fe2990102023140560a00eaa8ca80d40554000b9012d280272196f645d01a8483110581d228818a7ac616bb16dab2990102023140560200eaa8ca80d40554000b901ab51d822812e345100bc83310488b60f495c75840c1abbda7f2990102023140560200eaa88a80d40554000b901620b1e64a06e041b129147219a82ba215a80c1893079fd726d2990102023140560200e8a8ca80d40554000b900000000000000000000000000000000000000000000000023fe2990102022140560a00eaa8ca80d40554000b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "86990102023140560a40eaa8ca82540554050a90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "66990102023140560a00eaa8ca82d40554010b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "86990102123140540a00eaa8ca82d40554010f8086990102123140560a00eaa8ca82d40554010b80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76990102122140540a00eaa8ca82d40554010f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "76990102122148540a00eaa8ca82d40554010788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "76990102022148560a40eaa8ca82d40555010a1086990102022140560a40eaa8ca82540555050a90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "76990102022148540a40eaa8ca82d40555810a10"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "76990102122148540a00eaa8ca82d40552001788"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "86994102022148540a00eaa8ca82d40157810a1086990102122140540a00eaa8ca82d4055a001788"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "76994102122148540a00eaa8ca82d40117815008"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C044
