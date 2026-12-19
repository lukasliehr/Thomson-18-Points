import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 82226 through 82434 of forest segment 40 (31 roots,
walk cost 2915). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S040.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨18,hex% "1c760d20411e582e260a9a229d310bcc26ae04429c01b3348695150512320108500a40a855415278058104550818648dc2682247960a0a167494ed5c42478810321cc1aab48665110712320108500a40a85541527805810455080000000000000000000000000000000000000000000000013fe5110712320108420a40a855415278045504a1080000000000000000000000000000000000000000000000023fe5110712320108420a40a055415278045504a1080000000000000000000000000000000000000000000000023fe5110712320108420a40a055415278005504e1080e950983782116a1c620565425653b42f81a2400d8e12b4d5a55110712300108420a40a855415278045504a1080000000000000000000000000000000000000000000000023fe5110712120108420a40a855415278045504a1080000000000000000000000000000000000000000000000017fe5110512320108520a40a855415278045505a0080000000000000000000000000000000000000000000000017fe5110512320108500a40a855415278045505a1080000000000000000000000000000000000000000000000017fe5110512320108420a40a855415278045505a1080000000000000000000000000000000000000000000000017fe5110512220108520a40a855415278055505aa000000000000000000000000000000000000000000000000017fe5110512120108500a40a855415278045505a10812d804e0411855aa2f199c22bc81824e68ada242860731d7ced5110512120108420a40a855415278045505a1080000000000000000000000000000000000000000000000013fe5110512020108520a40a855415278055505aa000000000000000000000000000000000000000000000000023fe5110512020108500a40a855415278055505aa000000000000000000000000000000000000000000000000017fe4910512020100520a40a855415378055504aa800000000000000000000000000000000000000000000000023fe4910512020100520a40a855415370055504aa800000000000000000000000000000000000000000000000023fe4910112220100520a40a855415370055504aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8519451a221100520a40a855415368054284aa08859d0512220100520a40a855415368055501aa80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "85954512220108500a40a855415378095501aa0085914512220100500a40a855415378095505aa8075954512220100500a40a855415378095501aa80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "85910512220108500a40a8554153780d5505aa0075950512220100500a40a8554153780d5501aa8085114512220108500a40a855415378095505ea0085914512220108500a40a855415378095505aa00"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "85150712320108500a40a855415378098504d408"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "75150712320108500a40a8554153780d81045508"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨4,hex% "85150712320108520a40a855415378005505c10885110712320108500a40a8554153780da104550885110712320108500a40a85541537809a104d50885110712320108500a40a85541537809a504d408"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "45110712320108520a40a855415378005505e108"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨4,hex% "85114512320108520a40a855415378015505e80065110512320108520a40a855415378015505e80885110712320108520a40a855415378015505e00885110512320108520a40a855415378005505e908"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "75114512220108520a40a855415378015505ea00"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "75914512220108520a40a855415378015505aa00"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "75914512220100520a40a855415378015505aa80"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨2,hex% "75150712320108520a40a855415378045505810885954512220100520a40a855415378015501aa80"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "65110712320108520a40a855415378045505a108"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "65110512320108520a40a855415378045505a908"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "85110512320108520a40a855415378055505a808"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨1,hex% "65910512220108520a40a855415378055505aa00"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "65910512220100520a40a855415378055505aa80"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨1,hex% "75950512220108520a40a855415378055501aa00"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append (single data17 hit17))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 31 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S040.C000
