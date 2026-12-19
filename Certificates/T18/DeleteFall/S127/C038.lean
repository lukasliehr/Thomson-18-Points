import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 261287 through 261897 of forest segment 127 (54 roots,
walk cost 1619). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S127.C038
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe411c11a122140540a00faa0b502a01017811a080000000000000000000000000000000000000000000000017fe411c11a122140540a00faa0b502a010178112080c06b1e41944b0c1113a5ca219a17b90011471531693c097c53411c11a022140540a00faa0b502a01017811a08000000000000000000000000000000000000000000000001bfe295c11a022140540a00eaa804808a11a0302ba00000000000000000000000000000000000000000000000023fe091c112122140540a00faa0b500ae00078006180000000000000000000000000000000000000000000000023fe011c11a022140540a00faa0b502a01017811a08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "7695431a022140540a00faa8ca00168134100b908695431a023140540a00faa8ca00168124100b908695411a022140540a00faa8ca00dc000f801c188695411a022140540a00faa8ca00de000f800c188695411a022140540a00faa8ca00dc000b801d188695411a022140540a00faa8ca00de000b800d188695411a023140540a00faa8ca00d6000f800c18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨7,hex% "8695431a022140540a00faa8ca009e000f800c187695431a022140540a00faa8ca009e000b800d188695431a023140540a00faa8ca0096000b800d187695431a023140540a00faa8ca0096000b9005188695431a022140540a00faa8ca00960114100f908695431a022140540a00faa8ca001701341007907695431a022140540a00faa8ca00160134100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "8611c112122148540a00faa8b502a011520017888611c112122148540a00faa89502a011578108308695431a122140540a00faa8ca0007011c1007908695431a122140540a00faa8ca0003c11c100a187695431a022140540a00faa8ca009e000e100788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨8,hex% "8691c112122140540a00faa8b5000bc14a1050188691c112122140540a00faa8b5002a8143910a088691c112122140540a00faa8b5002a8043914a0886918112122140540a00faa8b502a5004390550886918112023140540a00faa8b502aa010d200b888611c11a122148540a00faa89502a011178108308611c11a022148540a00faa89502a01117810a307611c11a122140540a00faa8b502a01017811a08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "6691c112122140540a00faa8b500ad00178012188691c112122140540a00faa8b5002d01481017906691c112122140540a00faa8b5002b014a1007905691c112122140540a00faa8b50029014a101790"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨7,hex% "8691c11a122140540a00faa8b5008e0007900a188691c11a122140540a00faa8b5008701141007908691c11a122140540a00faa8b5000f01181007908691c11a122140540a00faa8b5000b011a1007908691c11a122140540a00faa8b50003c11a1014187691c11a122140540a00faa8b50003c10a1114184691c112122140540a00faa8b500ae0007800e18"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨10,hex% "8695c11a022140540a00faa81420ca900ba028288695c11a023140540a00faa81420c2900ba028288695c11a022140540a00faa81520c29114100ba08695c11a022140540a00faa81540c810163007888695c11a022140540a00faa81540c81007a014388695c11a022140540a00faa8154003d1141180388695c11a022140540a00faa81540c110079114188691c11a023140540a00faa8b50003c10c300a188691c11a023140540a00faa8b50003c00e110c287691c11a122140540a00faa8b5008e0007800e18"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7695c11a022140540a00faa814a0c21114102ba0"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "8695c11a022140540a00faa814a0c01114302ba08695c11a022140540a00faa81580c21114100fa08695c11a022140540a00faa815a0c21114100ba0"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "8695c11a022140540a00faa81580c01114300fa0"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "7695c11a022140540a00faa804a08a11a0302ba0"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 54 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S127.C038
