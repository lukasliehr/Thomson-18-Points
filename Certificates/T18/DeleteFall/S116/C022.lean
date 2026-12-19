import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 237919 through 237941 of forest segment 116 (9 roots,
walk cost 824). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe49d430a120140500a00eaa88aa340901a0017880c548a2e434ec0ac0a2406f6880c520c47ad3180c2e3954bc1c49d430a120140500a00eaa08aa340901a0017880e052584194460b510745eb110233340f71628531693c2d040f49d4302120140500a00eaa88aa340901f81580010362cc0209474ba0d796210946623dc93c50d12e0a032de40549d4302120140500a00eaa88aa340901d8158081a152d00208a733d9072623090c3895cf135074ac0a83292c2649d4302120140500a00eaa80aa340901f815800"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "849d4302120140540a00eaa88aa340910f815408"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "649d4302120140540a00eaa88aa340901f815808849d430a121140540a00eaa88aa340910e000788849d4302121140540a00eaa88aa340910f815400"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d430a120140540a00eaa880a340911f845420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "749d430a120140540a00eaa88aa340911a001788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "749d430a120140540a00eaa88aa340911e000788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "849d4302120140540a00eaa88aa340914b805508849d4302120140540a00eaa880a340915f845420"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C022
