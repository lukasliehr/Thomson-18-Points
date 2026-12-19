import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337733 through 337767 of forest segment 164 (8 roots,
walk cost 1174). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C168
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "2057b1024814159a2d21dc32c5e1238e95b44680c0c428bb801719050a121148520a8ab8049e0220a0382055101a863d63280c23a5d00aa24091c58bda2340e9581881ab4ac0b719050a121148420a8ab8049e0220a03820551000a119111bc902ac2c4b4ee62140110d01b42e3a56f2c777c1c719050a121148420a8ab8049e0200a03820551022782160605a270de9311458bca74ada123a03008c8532ec433719050a121148420a8ab8049e0020a038205510000000000000000000000000000000000000000000000001ffe719050a121148420a8ab804960220a0382055101cb7b103380c42a9b10a602205f12ba06135693a1801a915448719050a121148420a8ab0049e0220a0382055100000000000000000000000000000000000000000000000023fe719050a121148420a8ab004960220a0382055101a863d63280c23a5d00aa24091c58bda2340e9581881a9ea47f719050a121148420a8aa8049e0220a038205510228624c0689c37920a39561894e95bc247406d1190a033e9052719050a121148420a0ab8049e0220a03820551002c1110f3c4d02ac0a6a46e521801c0c4135693b82f894ee43e719050a101148420a8ab8049e0220a0382055101e181a2448d00395cc12daa6be25090405a4ee331438205d4797190508121148420a8ab8049e0220a0382055100000000000000000000000000000000000000000000000023fe7190508121148420a8ab0049e0220a03820551022782160605a270de9311458bca74ada123a03008c853217008718050a121148520a8ab8049e0220a0382055102267ad00709a16160a39123895eb49dc40b4703080a43309433718050a121148420a8ab8049e0220a0382055100000000000000000000000000000000000000000000000023fe718050a121148420a8ab0049e0220a0382055100000000000000000000000000000000000000000000000023fe718050a101148420a8ab8049e0220a038205510"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "67190502121148520a8ab9549c008e0038107028"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "67190502121148520a8ab8049e008a0455413830"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77190502121148520a8ab8049c008a0455417830"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "7719050a121148520a8ab8049c022a840151782087190502121148520a8ab9549c008a0138107028"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6719050a121148520a8ab8049c022aa138007028"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "6719050a121148520a8ab8049e0220a138205510"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7719050a121148520a8ab8049c022aa178006028"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S164.C168
