import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 350436 through 351059 of forest segment 171 (31 roots,
walk cost 1388). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S171.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1bfe41d4702328150400e01d701028368104b001508000000000000000000000000000000000000000000000001bfe4154702328150400e01d701428378014b0015081ea2b45182dc7490c01a02c62e2970150389057986d092ef8804154702328150400e01d701428378004b0015081ea1349182dc64052029c6c62e297015029c481b42f3100ecc44154702328150400e01d70142837800490015081a72ac1173d8832423128906014b8a5c232207784832b5898844154702328150400e01d701428368104b0015081ea1349182dc64052029c6c62e297015029c481b42f3132f5174154702328150400e01d701428368004b0015080000000000000000000000000000000000000000000000023fe4154702328150400e01d701028368104b0015080000000000000000000000000000000000000000000000023fe4154702328150000e01d701428378004b0015080000000000000000000000000000000000000000000000023fe4154702128150400e01d701428378004b0015080a1629c3008875c0d17a1a92186d0bcee009058a58a82d64c2e4154700328150400e01d701428378004b005508000000000000000000000000000000000000000000000001bfe4154302328150400e01d701428378014b0015081ae0a8f078d6564486489003317089d2e185a4415427810c19f4154302328150400e01d701428378004b0015082085306e79e21494440196d4c56c0382f3c142311a540cc55380154702328150400e01d701428378004b001508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84150702228150400e01d701428378116b40550884150702228150400e01d701428378116a405708"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74154702328150400e01d701428378114b005508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "84154702328158420e01d701428268015502b03084154702328158420e01d701428268115502a03074150702328158400e01d701428268015742b03084150702328158400e01d701428268115742a030"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "841d0502229150420e01d70142836811ab015440841d050a229150420e01d70142836811ab015040841d0502228158420e01d70142836811aa01554074150702328158420e01d7014283781055410148"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "841d450a228150420601d70142836811ab011580841d050a229150420e01d60142836811ab055040841d4502228150420e01d70142836811ab015500741d0502228150420e01d70142836811ab015540"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "741d0702328150400e01d701428368111f015048"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "841d070a328150400e01d601428368111f055040841d070a328150400e01d701428368111f015040"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "741d4702328150400e01d701428368114b005508"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "641d0702328150400e01d701428368114b405508"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨5,hex% "741d0702328158400e01d7014283681143405508841d0702328158400601d7014283681153401588841d0702328158400e01d6014283681117445048841d4702328158400601d7014283681153001588841d0702328158400e01d7014283681117015048"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "741d0702328158420e01d7014283681105405448"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨5,hex% "8615c10a229140420e01d7014a850506a801ab008415c10a229140420e01d7014a850506e801ab008415410a229140420e01d7014a850506e821ab008615c10a221150420c01d7014a840356a801ab00861dc70a020140400c01d7014a84035a2a013f00"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 31 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S171.C006
