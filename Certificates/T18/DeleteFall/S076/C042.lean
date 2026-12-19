import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 157088 through 157094 of forest segment 76 (5 roots,
walk cost 511). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S076.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "18b021aa1447023ca7704c9520c36c60c0388129d2b13d0a01061d0302020140500a00d70155432a812b81554012f0b06e344f042c445140d5220c038c389d2b111a57852c47661d0302020140500a00d70145432a812b8155400000000000000000000000000000000000000000000000023fe61d0302020140500a00d70145432a812b81550000963cca14470220a70b9ab521c20bc0c8188d29d2b1c6cf4b461d0302020140500a00d70145432a810b8155400000000000000000000000000000000000000000000000023fe61d0302020140500a00d70145412a812b8155400ab1388c3c4d00bc095206d520ce03203209698b42f3947cc206190302020140500a00d70155432a812b815540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "861d430a020140500a00d70155472a812b811508761d4302020140500a00d70155472a802b817508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "861d4302020140520a00d70155472a812b815500761d4302020140500a00d70155472a812b815508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "761d0302020140520a00d70155472a812b815540"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S076.C042
