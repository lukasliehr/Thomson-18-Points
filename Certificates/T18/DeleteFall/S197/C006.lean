import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 404265 through 405447 of forest segment 197 (40 roots,
walk cost 1464). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S197.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "23fe695c212028110500e8500289048b401a860171008b018f14a20368981538af62402396035a9ae0c50623f2e12a4910112028140420e852aa0da00540555050b100000000000000000000000000000000000000000000000023fe4810112128140500e850aa85a00d4055305c030"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "74990112028148520e852aa89a014815aa055500869d4312128140500e852aa8ca00a50052101708869d4312128140500e852aa8ca00a5001710501886994112028148500e852aa8ca02d40157010a1086994112128148500e852aa8ca02d40057014208849d4302128148500e852aa89a00ab8210829028"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64990112028140520e852aa8da02540555050b10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74890112128148500e852aa85a00d4055705c030"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "74990112128148500e852aa8da02d4055200170884990112028148500e852aa8da02d40557010a10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨6,hex% "8691c11a021100420e85380800fc0075ab04aa40869dc312128140500e852aa829602a8001304038769dc312108140500e852a8803e02c1148112a408699c112128148520e852aa8b5002a810111401874990112028148500e852aa8da02d5055501030864994112028148500e852aa8da02d40157010a10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨5,hex% "86918112028148520e853aa8b502aa8108210a088695c312120108420e85380900f8aa84a8400a488691c11a021100420e85380900fad580aa4480488691c11a021100420e85380900fad584a8400a4856918112120108420e853a0900fad4055500aa40"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨5,hex% "8495411a028150500e8500a8544b6810ab0195088695c312128150500e8500a8544b40101f0158088695c312028150500e8500a8544b401178001f088695c312128150500e8500a8144b41101f0158088691c112028148500e853aa8b500ab8108210a08"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "74954312128150500e8500a8544b68101f015808"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨10,hex% "84954312128150500e8500a89c0928015f0242708495411a029150520e8500a89c012801ab0262707695c212028150500e850028d048bc01a8601f107695c212028150500e850028d048b401a8605f108695c312028150500e8500a8d4489c0150101f107695c212028150500e850028d0481f817011a86084954312128150500e8500a8944b211250115f0074954312128150500e8500a8544b68114a00570884954312128150500e8500a8544a68015f02903084954312128150500e8500a8544b68105f014808"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨3,hex% "8495c312128150500e8500a89c00af82426020688495c11a028150500e8500a89c08d80242603f107495c11a028150500e8500a89c08d50117124260"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 40 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S197.C006
