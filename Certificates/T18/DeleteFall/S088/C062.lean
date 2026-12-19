import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 181941 through 181972 of forest segment 88 (8 roots,
walk cost 1394). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S088.C062
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "1bfe495c10a221140540a00e8284aa27401a4002f8008b7990008ca96a9d061e22091e538e064344e4c5405b06a807495c10a221140540a00e8284aa27401a4002b88000000000000000000000000000000000000000000000001bfe495c10a221140540a00e8284aa27401a4000f88186225f16c0eb414611280e629a05c50271d3033ca3204cec53495c10a221140540a00e8284aa27401a4000b8815062024195267acf1709a0240e30bcd14b8a85316268258434495c10a221140540a00e8284aa2740184002b880256bd0020947819cc5a62309dc5790691350682c0a8b03741f495c10a221140540a00e8284a827401a4002b880ed2bc08489c18194c8916319dc9810255b2267880a43579085495c10a221140540a00e8280aa27401a4002b8804e4ac81300e36222f6aa052849019dc27992b0351162bbd84e495c10a221140540200e8284aa27401a4002f8002570a09520071996d23d910344f204ab6290680cee8a713ce8495c10a221140540200e8280aa27401a4002f800000000000000000000000000000000000000000000000017fe495c10a220140540a00e8284aa27400aa011588000000000000000000000000000000000000000000000001bfe495c10a201140540a00e8284aa27401a4002f80209309af4446c02c2a21cae545806a0c482c4f08d2e29df2c6a495c10a201140540a00e8284aa27401a4002b88000000000000000000000000000000000000000000000001bfe495410a221140540a00e8284aa37401a4002f80000000000000000000000000000000000000000000000001bfe495410a221140540a00e8284aa37401a4000f8810758e2f4b84d030860a8b06818a419e25c604095c919c9646c495410a221140540200e8284aa37401a4002f801ac1060e3c4c92a80b2206f5340c8c0864096938c2f71457c2c495410a221140540200e8284aa37401a4000f88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495c10a220140540a00e8284aa37400aa819588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8495c10a220140540a00e8284aa37400af8194088495c10a220140540a00e8284aa37400ab8195088495c102220140540a40e8284aa37401aa815580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495c10a221140540a00e8284aa37401a5002b88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7495c10a221140540a00e8284aa37401a4002f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7495c10a221140540a00e8284aa37401ac000f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7495c10a220140540a00e8284aa37401b5002b88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S088.C062
