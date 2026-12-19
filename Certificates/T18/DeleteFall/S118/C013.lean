import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 241791 through 241797 of forest segment 118 (5 roots,
walk cost 262). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C013
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "20758d316bd8a314440a00e645405a5e868a07311c5184f997949d420a020040540a00eaa89a001f02942007901c748d716bd0a214060b05060151589a87a60431dc1194f9979495420a020140540a00eaa89a001f0294200790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d430a020140540a00eaa89a009f0295200790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "749d430a020140540a00eaa8daa09c001a101788749d430a020140540200eaa8da209e000f901528749d430a020140540a00eaa8daa09c000b801d18749d430a020140540a00eaa89a009d0295201790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S118.C013
