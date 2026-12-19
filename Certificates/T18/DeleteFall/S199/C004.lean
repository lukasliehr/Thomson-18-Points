import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 409281 through 409567 of forest segment 199 (17 roots,
walk cost 1195). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S199.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "23fe495450a228150520a8513800e181500831181080000000000000000000000000000000000000000000000023fe4954502229150520a8513800e18150083118108000000000000000000000000000000000000000000000001bfe4954502229150520a8511804e18550083118108000000000000000000000000000000000000000000000001bfe491440a229150520e8113c0060918558300aa0812e32d4140ce46162f682022849019dcd8ad2f32140608c2424491440a229150520e8113c0060918558100aa080000000000000000000000000000000000000000000000023fe0954502229150520a8513804a18150083118108"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495411a229150520e8513801540419181127840"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8495411a229150520e8513c01540c090033238407495411a229150120e8513801440c1922a227840"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8491450a229150520e85138004091855ab0050707495411a229150120e8513801460c0922a227840"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7495450a229150520e8513804e18550083118108"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7491450a229158520e85134002091855aa00a070"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "8495450a229150520e85134006091851ab00a0608495450a229150520e8513c006091850aa0183087491450a229150520e8513c0060918558300aa08"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "84954510229050520e8513004600d58154c0b0687491450a229150520e8513c0460908558300aa08"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7491450a229150520e8513c0461ac1010310aa10"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨4,hex% "8495440a209150520e8513404410c582a810b0e87495450a229150520e8513c046185500831181088495450a229150520e8513c046185500821183087491450a229158520e8513404412d50010a0b068"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 17 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S199.C004
