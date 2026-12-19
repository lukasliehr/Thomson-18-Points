import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 193515 through 193947 of forest segment 94 (19 roots,
walk cost 1745). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S094.C060
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "14161c70789203450d5948e3316023c71495c7105aa822a15c4699410a023140540200e0288a8154258500ab80000000000000000000000000000000000000000000000001ffe691410a023140500a00e028ca815425a4002b8814171c7168082440cf5952c6188f5807109dc5125a882aa19c4689410a023140540a00e8288a8054258500ab8014171c7168082440cf5952c6188f5807109dc5125a882aa15c4689410a023140540a00e0288a8154258500ab8000000000000000000000000000000000000000010aa820143ff689410a023140540200e8288a8054258500ab800863b44a40dc07960c58629094e97106c02df03454d1214dc74495410a221140540a00e8289a81521228112b80171819e050c2e63509214e283da831e2b2142e10d404b2f9dc4495410a221140540a00e8289a81520228112b800000000000000000000000000000000000000000000000023fe495410a020140540a00e8289a8052122c512780000000000000000000000000000000000000000000000001bfe491410a021140560a00e8289a8052122c55a2800000000000000000000000000000000000000000000000017fe299410a023140540a00e828ca805425a5002b80008830a3208ee6bd613255103cc83b8a1141236ad8a244b11b4299410a023140540200e828ca8054258500ab8014161c70789203450d5948e3316023c71495c7105aa822a19c4299410a023140540200e8288a8154258500ab800088b0af0b94258da4324f07818a2b8e914023690c85c4b11b4289410a023140540a00e828ca8054258500ab8000000000000000000000000000000000000000010aa820143ff289410a023140540200e828ca8054258500ab8000000000000000000000000000000000000000010aa820143ff289410a023140540200e8288a8154258500ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6699410a023140540a00e828ca815425a5002b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699410a023140540a00e828ca8154258500ab88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8699410a023140540a00e828ca815425a5802a88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "8499450a223140560a00e8289a814215a1802a88869d450a223140540a00e828ca80d2802a802198869d450a223140540a00e828ca8050c185102a908699450a223140540a00e828ca82c280a1902a88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7491410a223140560a40e8289a8052122c15aa80"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "8495430a223140560a00e8289a8052122c112b806495410a223140560a00e8289a8052122c11ab808491410a223140560a00e8289a8052122c15ab80"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7491410a023140560a40e8289a8052122c55aa80"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "8491410a223140560a40e8289a8152122815aa8084954302122148540a40e8289a8052122c5155807495430a022140540a00e8289a8052122c513f80"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨4,hex% "8495430a222140540a00e8289a81521228113f808495430a223140540a00e8289a81521228112f808495430a223140560a00e8289a81521228112b807495410a223140560a00e8289a8152122811ab80"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 19 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S094.C060
