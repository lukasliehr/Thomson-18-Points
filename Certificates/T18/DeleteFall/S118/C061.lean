import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 242481 through 242521 of forest segment 118 (9 roots,
walk cost 2516). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C061
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "aa181d04c48b0b04d320ef5300d21910588238a5e53bb024ce69d4302122140500a00eaa80a8222100b8154080000000000000000000000000000000000000000000000023fe69d4302122140500a00eaa80a8222100b805c080000000000000000000000000000000000000000000000023fe6954302122140540a00eaa80a8322100b8114080000000000000000000000000000000000000000000000023fe6954302122140540a00eaa80a8222100b8154080000000000000000000000000000000000000000000000023fe6954302122140500a00eaa80a8322100b8154080000000000000000000000000000000000000000000000023fe6950302122140540a00eaa80a8222100b8154080000000000000000000000000000000000000000000000023fe6154302122140540a00eaa80a8322100b81540802540e0b5308d0384f324f1034864298b13c23825c589f6b99649d4302122140500a00eaa80a8322100b8154080000000000000000000000000000000000000000000000023fe49d4302122140500a00eaa80a8322100b805c080000000000000000000000000000000000000000000000023fe29d0302122140540a00eaa80a8222100b8154080000000000000000000000000000000000000000000000023fe2954302122140540a00eaa80a8322100b8154080000000000000000000000000000000000000000000000023fe2950302122140540a00eaa80a8322100b8154080000000000000000000000000000000000000000000000023fe09d4302122140540a00eaa80a8322100b815408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "169d4302122140540a00eaa80a8322100b815d08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d430a122140540a00eaa80a8322100f811c08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "469d4302122140540a00eaa80a8322100f815c08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d430a122140540a00eaa80a8322101f811808"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "569d4302122140540a00eaa80a8322101f815808"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "869d430a122140540a00ea080a8322111f80aa40"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "869d430a122140540a00eaa80a8322111e000788"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "84990102123148560a40eaa80a836215a8055400869d4302122140540a00eaa80a8322115e000788"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S118.C061
