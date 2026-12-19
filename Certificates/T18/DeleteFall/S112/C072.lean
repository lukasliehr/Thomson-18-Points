import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229775 through 229794 of forest segment 112 (10 roots,
walk cost 1499). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C072
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨21,hex% "10b0b9903c4c92a8820346f5300e13606445693942478e3a41369d410a021140500a00ea09ca809680aa400b900e03388868e22805e56296949cae58c220322f23548342b8c6169d410a021140500a00ea09ca809480aa400b900000000000000000000000000000000000000000000000013fe69d410a021140500a00ea08caa09680aa400b90000000000000000000000000000000000000000000000001bfe69d410a021140500a00ea08c0a095c0aa445420188329f15b8ad21c6102450601aa4456e140cf49ca120d5a07769d410a021140500a00e809ca809680aa400b901e451c0940e0b8b1c5684c23a6251990f62dc12414013692007699430a021140500a00ea09c0a095c0aa445420000000000000000000000000000000000000000000000001bfe699430a021140500a00ea09c0a095c0aa4454001c622423501e5832275a1a229d310986b7089043d806a9ea46c699430a021140500a00ea09c0a085c0aa44542012c388860950d83a2b78d4029c66440818a5ec5344e582f8c50699430a021140500a00ea09c08095c0aa4454201e142c09509c789a056918339629185cb63d062080a836c1470699430a021140500a00ea09c02095c0aa445420000000000000000000000000000000000000000000000001bfe699430a021140500a00e809c0a095c0aa4454202204b028689c37920551967894e95b8237b0022190a6c3a0457699430a021140500a00ca09c0a095c0aa4454201a832d3163cae21c6102850601488adc26c0cf49ca120d5b877695410a021140500a00ea09ca809680aa400b901a832d3163cae21c6102850601488adc26c0cf49ca120d5b477695410a021140500a00ea08caa09680aa400b90061234e9509c0796065b228094e97086b601a433e2a8203f17568d410a021140500a00ea09ca809480aa400b9006e2a1ea4ac8c034460c0f1009b03214c5b8247a62519eb903968d410a021140500a00ea09c0a095c0aa4454201000ac712094f741a649d8561907285c91c44402daa7c118dbf68d410a021140500a00ea08c0a095c0aa4454200000000000000000000000000000000000000000000000023fe68d410a021140500a00ea00c0a095c0aa44542006a3222d730eb114090c08f6880b629102392f306271960941f499430a021140500a00ea09c0a095c0aa4454202230b086381a2725ea42e05884a74b84430d6c036087a80d954499430a021140500a00ea09c0a085c0aa445420224130a7405a070dea4ae06884a74b8441ad806c0cf523e7507499430a021140500a00ea09c02095c0aa445420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d4302021140500a00eaa9caa0960154000f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302021140500a00eaa9caa0970154000790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d430a021140500a00ea09c0a097c0aa445420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669d430a021140500a00ea09c02097c0aa445520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d430a021140500a00ea09c82097c0aa405520"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d430a021140500a00ea09caa09680aa400b90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "869d430a021140500a00ea09caa09700aa400790769d430a021140500a00ea09caa09600aa400f90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "869d430a021140500a00eaa9c02097c454040528769d430a021140500a00eaa9c02097c454200528"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C072
