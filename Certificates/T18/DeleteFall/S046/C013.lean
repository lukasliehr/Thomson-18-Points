import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94296 through 94299 of forest segment 46 (3 roots,
walk cost 680). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C013
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "2e8286b0304d418ef2a6240bc904298e11ca6181a98aed80bf5118112120108520a40a855c0527004aa0175001030adb17a9c2380c44b0b060169689ca1c4e50920879afd8643118112120108520a40a85540527c04aa211d0002e3c46b2300d1190f2a60a7049042980115e61ada78a4dbc683118112120108520a40a85540527804aa2135100000000000000000000000000000000000000000000000023fe3118112120108520a40a85540527804aa2134100000000000000000000000000000000000000000000000023fe3118112120108120a40a85540527c04aa211d001a0609e870626815643a86949dab8bca2030683102e54158c773118112020108520a40a855c0527c04aa211d00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "67118112120108520a40a855c0527804aa213d10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "17118112120108520a40a855c0527004aa217d10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "67118112120108520a40a855c0527c04aa211d10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S046.C013
