import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 331385 through 331386 of forest segment 161 (2 roots,
walk cost 211). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S161.C033
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "270256f644ce2a0826a870501881ada271a09394248bdacc453118102121148520a0aa955d0126a012c00a01816589d0248141819ec239a379ca2092295b5c680c0c42b684383118102121148520a0aa955d0126a012800a4180000000000000000000000000000000000000000000000013fe3118102121148520a0aa955d0122a012800a418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "67118102121148520a0aa955d4126a012c00a418"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77118102121148520a0aa955d4126801bc009018"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S161.C033
