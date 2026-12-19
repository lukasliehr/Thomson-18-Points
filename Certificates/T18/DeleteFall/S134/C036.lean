import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 275508 through 275551 of forest segment 134 (8 roots,
walk cost 227). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S134.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe499410a021150540200caa89aa28200a5102b800c51aa0809c516a40463d6e4344038c2e33151811e9595d95b9499410a021150540200c8a89aa2c200a5102b80167115b0538d10b0880246f4300a69a2b112097142f38d024aa499410a020150540a00caa8ca82c80034102b88000000000000000000000000000000000000000000000001ffe499410a020150540a00caa88a82d88684202b800c51aa0809c516a40463d6e4344038c2e33151811e9595d9db9489410a021150540200caa89aa2c200a5102b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "7499410a020150540a00caa8daa2dc001e1007888499410a020150540a00caa88a82ca868520ab908499410a020150540a00caa88a82da8685202b908499410a021150540a00caa8daa2c200ad100b884499410a021150540a00caa8daa2c200a5102b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8499410a020150540a00caa8daa2d8003d100b887499410a020150540a00caa8daa2d80034102f887499410a020150540a00caa8daa2dc001c100f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S134.C036
