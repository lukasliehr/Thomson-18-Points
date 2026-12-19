import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 350326 through 350406 of forest segment 171 (10 roots,
walk cost 834). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S171.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "c95c1c2004713a9a8791854386d285e6810f10092c52d6808b4150712028150400e01d7014283700178401f0016a7444d419812140f8246770c8f6263012c0a31c2d417b448c4150710228150400e01d7014282780178401f001a8595c010c293418f3aa240988d895e2440677014b4b1cb885415050a228150420e01d70142837800ab01504008959dc218105629b079a210906d29de6825c24456c028170304150312228150400e01d7014283780170400f081661b43183d8a3a4442a00e62d4072628308f0191e568472d534150312228150400e01d7014283700138400f081412404d5b0c943c0589c6e1b8c06297141c4923c2d8175ec924150310228150400e01d7014283780178401f00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨8,hex% "7415450a229150420e01d701428278122031ab0084150712328158420e01d601428378011544504874150712328158420e01d701428378005541014884150712328158400e01d601428378011744504884150712328150400e01d601428378011f44504884150712328150400e01d601428378011f05504884150712228150400e01d7014283780178401f088415051a229150420e01d60142837801ab055040"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7415050a229150420e01d70142837811ab015040"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74150502229150420e01d70142837811ab015440"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S171.C002
