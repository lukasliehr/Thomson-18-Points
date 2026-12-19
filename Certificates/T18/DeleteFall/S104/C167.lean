import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214693 through 214701 of forest segment 104 (4 roots,
walk cost 201). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C167
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "1ffe499450a021140560a00a8a89aa2c0c082902a08000000000000000000000000000000000000000000000001bfe499450a021140560a00a8a89aa240c0aa100298000000000000000000000000000000000000000000000001ffe499450a021140520a00e8a85aa240c0aa100298000000000000000000000000000000000000000000000001bfe499450a021140460a00e8a89aa2c0c082902a081ac4bc0508e2e82d04328e249dc88c0c279423611405b69f892499450a021140460a00e8a89aa2c0c00290aa080000000000000000000000000000000000000000000000017fe499450a021140460a00e8a89aa240c0aa10029822a8246e088c03adac4148f8bc0c290d070ce9105aa5a3db5b6499450a021140460a00e8a89aa200c0aa100298000000000000000000000000000000000000000000000001ffe499440a021140560a00a8a89aa2c0c08290aa080000000000000000000000000000000000000000000000023fe499440a021140560a00a8a89aa240c0aa808098000000000000000000000000000000000000000000000001bfe499440a021140460a00e8a89aa2c0c08290aa08000000000000000000000000000000000000000000000001ffe491450a021140520a00e8a85aa2c0c08290aa0820d7a46a20a2e3b0c542c204c5e88184c70ce522daa0819d5b5489450a021140560a00a8a89aa240c0aa8080981ee5a46a20a303b4c5430204a230309ec70ce522daa0835c5a6489450a021140560a00a8a89aa240c08290aa080000000000000000000000000000000000000000000000013fe489450a021140460a00e8a89aa2c0c08290aa081ee5a46a20a303b4c5430204a230309ec70ce522daa0835c1a6489450a021140460a00e8a89aa240c08290aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "6499450a021140560a00e8a8daa2c0c0aa8080988499450a021140560a00e8a8daa2c0c0aa1002987499450a021140560a00e8a89a02c1c29520aa10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8499450a021140560a00e8a8daa2c0c08290aa08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C167
