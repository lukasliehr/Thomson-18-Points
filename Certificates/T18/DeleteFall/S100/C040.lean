import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205082 through 205128 of forest segment 100 (22 roots,
walk cost 2247). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C040
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨21,hex% "17fe695c50a021140500a00e8a90aa350002b81850818d8010629c8e1bc515a54123cc8844611354c5a4e503ad8822695c50a021140500a00e8a90aa350002b8085081235b827409e0891aa8158638d2e285e48ad8011a0a6a33684a695c50a021140500a00c8a90aa350002b8185081c0541666962478d023a42c4b8f1581af1146c520c40c12e4a8691c502020140420a40e0a90aa35004aa81550006d7854c32c510408e3a505419e48314d1046b0162971f5b96c6918502020140420a40e8a90aa35004aa8155001a583c61381c48a58a321623bdc98942430963821a0629f18676914502020140520a40e8a84aa35004aa8155000000000000000000000000000000000000000000000000023fe6914502020140520a40e0a84aa35004aa8155002015386768a2079165624c84c4ee58caf10181219aa8219d9576914502020140520a40a8a84aa35004aa81550000b6a1e62a8901c44c0b8e9321a27920a0382c5a4e51c7015336914502020140500a40e8a84aa35004aa81550006d805482240e13cd13ad8523cc88044d5306502e277275b048690c502020140520a40e8a90aa35004aa8155002023388968e20785676150a4c4ee58ca06048f13550320f9557690c502020140520a40e0a90aa35004aa81550004f591a92b8310307031d484120a699e1600435b8b149d19d9a690c502020140520a40c8a90aa35004aa815500181381f11406e6a1662912a629a83c4a0099e41892b83bbc1c4690c502020140520a40a8a90aa35004aa81550006d805482240e13cd13ad8523cc88044d5306502e277265a503690c502020140500a40e8a90aa35004aa815500000000000000000000000000000000000000000000000001ffe690c502020100520a40e8a90aa35004aa8155000000000000000000000000000000000000000000000000023fe6114502020140520a40e8a84aa35005aa0155000000000000000000000000000000000000000000000000017fe295c50a021140500a00e8a94aa350002b818508165020ed63a06885245086f3a40a62e232b9a88102233ed7c83295c50a021140500a00e8a94aa350002b8184080000000000000000000000000000000000000000000000017fe295c50a021140500a00e8a94aa350002b808508000000000000000000000000000000000000000000000001bfe295c50a021140500a00e8a942a350002b8185081456204448201799cb89da31a4e50bc915b8468300d42baac5d295450a021140500a00e8a94aa350002b818508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "86918502021140520a40e8a94aa35005aa8554007691c50a021140500a00e8a94aa35005aa0107887691c50a020148500a00e8a94aa35005aa011780"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "5691c502020140520a40e8a94aa35005aa815500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7691c50a020140520a40e8a94aa35005aa8115007691c502020140500a40e8a94aa35005aa815580"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6691c50a020140500a40e8a94aa35005aa811580"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "8691c50a021140520a00e8a94aa35005a1802a888691c50a021140520a00e8a94aa35005a9000b888691c50a021140520a40e8a948235005aa805520"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "6691c50a021140500a00e8a94aa35005ac000f88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "7691c50a021140500a00e8a94aa350058500ab888691c50a021140500a00e8a94aa35005a5002b888691c50a021140500a00e8a94aa35005ad000b888691c50a021140500a00e8a94aa35005a4002f88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7695c50a021140500a00e8a94aa35000ab818508"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "8695c50a021140520a00e8a94aa35001a1802a888695c502020140520a00e8a94aa35001ab815500"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "7695c50a021140520a00e8a94aa35001a9000b88"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "8695c50a021140500a00e8a94aa35001a5802a88"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨2,hex% "8695c50a021140500a00e8a94aa35001a4002f887695c50a021140500a00e8a94aa35001a5002b88"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C040
