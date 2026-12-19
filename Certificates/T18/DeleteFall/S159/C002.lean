import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 326062 through 326706 of forest segment 159 (32 roots,
walk cost 1441). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S159.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1425b1c480de0495060b4f102d2d139f139424331501a2c781869dc30212010040080aa855541401b05a0017181ed4916883a2760cc01142a4ae2a81da07b105138c3091e286069dc30212010040080aa855541400f05a00171822b3a0690144a3418f0b9a48988209608639e7501a91aec9448319010a021108520a0aa055541728245a04a808000000000000000000000000000000000000000000000001ffe319010a021108520a0a8055541728245a04a808"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8511c11a021148520a0aa85544137014e8014a087511c112020148520a0aa85544137015ea015500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7511c112120148520a0aa85544137015e8015500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "8719c512020148520a0aa855441255054211550085118312120148520a0aa85544137015e100550885118312120148520a0aa85544137014d501a10875118312120148520a0aa855441370145505a108"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨9,hex% "869dc31212010040080aa855541401f14b105508869dc31202010040080aa855541401f178001f18869dc31202010040080aa855541401f17a001718869dc11202010042080aa855541401f1ab1155008699c11a02010840080aa855541401f5aa0117108699811202110842080aa855541481f5aa0554007699c11a12010840080aa855541401f5a80117108699811212010842080aa855541481f5a80555008719c512020148520a0aa8554412a5015504a810"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "869dc31212010840080aa855541401f017115208769dc31212010040080aa855541401f15a001718"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "879d8102021148520a0aa05554152821aa055400871d8102021148520a0aa05554152821aa05d400869dc31212010840080aa855541401f143105508"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "7719010a021148520a0aa05554172821aa05d00887998102121148520a0aa05554152825a80554008799c10a021148520a0aa05554152824a8050a08"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "879d4102020148520a0aa05554172821aa015500"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "87990102021148520a0aa05554172825aa055400"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "6719410a021148520a0aa055541728254a04a808"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨5,hex% "8519010a021148520a0aa85554136820aa05d2088519410a021140520a0aa855541368294a04e80885990102021140520a0aa8555413682daa0554008719010a121148520a0aa05554172824a80558086719010a021148520a0aa055541728255a04a808"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 32 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S159.C002
