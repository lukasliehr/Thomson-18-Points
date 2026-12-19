import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245013 through 245037 of forest segment 119 (9 roots,
walk cost 1283). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C120
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "8b2bce0185265320d8a1c2195c121a07489a87c5605329c83469d430a020140540a00e8a8ca801501301017900000000000000000000000000000000000000000000000017fe69d410a022140540a00e2a8ca80d40013900a1808f4ace008ca853a2d8198228e06205c77a1a24c5405b2ca883695430a022140540a00eaa8ca80150130101390000000000000000000000000000000000000000000000001ffe695430a022140540a00eaa8ca80150120101398000000000000000000000000000000000000000000000001ffe695430a022140540a00eaa8ca80150023911408149785b15c0ae220071984c629e8681718188249c6171683883695430a022040540a00eaa8ca8015013010179012351d8f7410b11025034d10298b1350f8a5c121a0728d5fc64695430a020140540a00eaa8ca801501301017900000000000000000000000000000000000000000000000023fe49d410a020140540a00eaa8ca80150023913500000000000000000000000000000000000000000000000001bfe29d430a020140540a00eaa8ca801501301017900000000000000000000000000000000000000000000000023fe29d410a022140540a00e8a8ca801501301013980000000000000000000000000000000000000000000000023fe29d410a020140540a00eaa8ca8015002391350016e3802f22146195b1624502019028e29129e832ce16b9d41a3295410a022140540a00eaa8ca80150023913500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d410a022140540a00eaa8ca80dc001f801818769d410a022140540a00eaa8ca80dc0017900a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "569d430a022140540a00eaa8ca80150023913508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302022140540a00eaa8ca80150027917408"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "569d430a022140540a00eaa8ca80150130101798"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869d430a022140540a00eaa8ca80150136100788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d430a022140540a00eaa8ca80150132101788"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "769d4302022140540a00eaa8ca80150172101788869d4302022140540a00eaa8ca80150162105788"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C120
