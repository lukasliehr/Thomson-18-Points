import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215542 through 215547 of forest segment 105 (5 roots,
walk cost 284). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C086
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "644b425601625220e79e260946472d2779840642286aba8c1149d4702020140500a00e8a8d2a0bc0017801a181ee4856d344f0428441940c52230601a679d2b11065707ed02349d4702020140500a00e8a8d2a0bc0017801a081cf689704c50c390c028c2a532117a1a05a4e51984e091d506849d4702020140500a00e8a8d2a0bc00178018180000000000000000000000000000000000000000000000023fe49d4702020140500a00e828d2a0bc0017801a08230608cf4392d51560204678c18a43ca74ac0d30c2e113f942349d4302020140500a00e8a8d2a0bc0017801a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "849d4702020140540a00e8a8daa0bc0017900a18849d4702020140540a00e8a8daa0bd0015801298"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4702020140540a00e8a8daa0bc0017801a18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "849d4702020140540a00e8a8daa0be0007900a18749d4702020140540a00e8a8daa0bc001f801818"⟩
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
end Thomson18.Deletion.Images.Fall.S105.C086
