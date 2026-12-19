import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 59465 through 60822 of forest segment 29 (58 roots,
walk cost 1425). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S029.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe49d430a020110540280a0069aa155003e0007c00000000000000000000000000000000000000000000000023fe4954302120110540a80a006da8154005e0007c00000000000000000000000000000000000000000000000023fe4954302120110140a80a006da8155000fc15c000000000000000000000000000000000000000000000000023fe4954302120100540a80a006da8155000fc15c00000000000000000000000000000000000000000000000001ffe495410a021110540a80a006da815501ac000bc8"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨9,hex% "84954302120110540a80a006daa155115a0017c884954302120110540a80a006daa155115a8015c884954302120110540a80a006daa155100fc15c088495430a020110540a80a006daa155113e0007c88495430a020110540a80a006daa155113c000fc88495430a021110540a80a006daa155112e0007c88495410a021110540a80a006daa15511ac000fc88495410a021110540a80a006daa15511ad000bc88491410a021110540a80a006daa15515ac000fc8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "8499410a021118540a80a006daa15505aa0107c08499410a020118540ac0a006daa15505aa0115c084994102020118540ac0a006daa15505aa0155c084954302120110540a80a006daa155115e0007c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "84990102021110560ac0a406daa15505aa8554008499410a021110540a80a006daa15505aa0107c8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "749d430a021110540a80a006daa155012e0007c8849d430a021110540a80a006daa155012c000fc8849d430a021110540a80a006daa155012d000bc88499410a021110540a80a006daa15505a4002fc88499410a021110540a80a006daa15505ac000fc8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "749d430a020110540a80a006daa155013c000fc8"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "849d430a020110540a80a006daa155013a0017c8549d430a020110540a80a006daa155013e0007c8"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨5,hex% "849d4302020110540a80a006daa155017c000fc8849d4302020110540a80a006daa1550178001fc8849d4302020110540a80a006daa155017a0017c8849d4302020110540a80a006daa155016a8055c8749d430a020110540a80a006daa155013a8015c8"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨4,hex% "849d4302120110540a80a006daa155014a8055c8749d430a120110540a80a006daa155011e0007c8849d430a120110540a80a006daa155011a8015c8549d4302120110540a80a006daa155000fc15c08"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "749d4302120110540a80a006daa155015a0017c8749d4302120110540a80a006daa155015a8015c8"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨3,hex% "749d4302120118540a80a006daa15501528015c8849d4302120118540a80a006daa1550007c15608549d4302120110540a80a006daa155015e0007c8"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨12,hex% "749d470a220110540a80a006daa09e000f1003c8849d470a220110540a80a0069a009f02952007d0849d470a220110540a80a0068a809f06852007d0849d470a220110540a80a0068a809e0685200fd0849d470a220110540a80a0068a809e8685200bd0849d470a221110540a80a0069a009702952007d0849d450a220110540a80a006daa0da002d100bc88499450a221118540a80a0069a02d50107c2952084994502220118540ac0a0069a02d50155c295208499450a320110540a80a006daa2d4011e0007c884994502320118540a80a006daa2d401528015c8849d4302120118540a80a006daa15501568005c8"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨9,hex% "849d4702320118540a80a0069a0003e156129520849d4702320110540a80a006daa0ad00169005c8849d4702320110540a80a0069a00af02952007d0849d4702320110540a80a0069a00ad02952017d0849d470a320110540a80a0069a008f02952007d0849d4702320110540a80a006daa00f01581007d0849d4702220110540a80a006daa0bc001e1007c8749d470a220110540a80a006daa09c001e1007c8849d470a220110540a80a006daa09e000e1007c8"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 58 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S029.C000
