import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238708 through 238708 of forest segment 116 (1 roots,
walk cost 50). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C108
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1ffe699410a021140540a00e808ca82c280aa40ab801c650d3121d6863da101450600d129d2f6a15012dc120d9a88e689410a021140540a00ea08ca82c280aa40ab800272ae2f6b94861809110706818a59dc92220678823894961a6689410a021140540a00e808ca82c280aa40ab8012858a302858669dc41a80f6b0053a5e28c0c85906e504b01bd689410a021140540a00e208ca82c280aa40ab801c650d3121d6863da101450600d129d2f6a15012dc120d9b48e689410a021140540200ea08caa2c280aa40ab801c652d3121c081bd81134b0600d1115cf6a1500ace32265a5bd689410a021140540200ea088aa2c280aa40ab80000000000000000000000000000000000000000000000001ffe689410a021140440a00ea08caa2c280aa40ab800272adf06b9486180911071031aa59dc9222067882389497da6689410a021140440a00ea08ca82c280aa40ab801c650d2f21d68645a1014503019129d2f6a15012dc120d47db3289410a021140540a00ea08ca82c280aa40ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699410a021140540a00ea08caa2c280aa40ab90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C108
