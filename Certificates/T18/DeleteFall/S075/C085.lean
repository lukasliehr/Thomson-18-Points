import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 154160 through 154171 of forest segment 75 (6 roots,
walk cost 824). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C085
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1ee230505452d418613940b532304380b49c6613cad2057440541d470a120140540a00d70145426a801a0017881a648207405c56122a58de22b42989c647ad9041840538b286e41d470a120140500a00d70145434a801a801588000000000000000000000000000000000000000000000001bfe41d470a020140540a00d70145426a811a801588060819246958159d4813e2e0bc405a4e5690ce532234409e85041d470a020140540a00d70145426a810a801588167801c65062260da9411e54bc2d29e2b20e0c008c8539efcd941d470a020140540a00970145426a810a80158802083545310e34312b13e2e0bc407188d29d2b629038c362d6041d470a020140440a00d70145426a810a80158810f515871192e8920368161396081b42f4c58a7188b00ab680c41d4702120140540a00d70145426a810a805588048244c95386d0302b3c0af7080a4188b6406d0bd3129f5a03341d4702120140440a00d70145426a810a8055881700b86c3c4cf2a4825200d5410e0322330969395a47875a03341d4702020140540a00d70145426a810a8055880e82b86c5b4c90bc0a14091008ce5316444229785a3395b840741d450a120140540a00d70145426a811a801588022629c028cc93c1af42e240988d2bc4e40ce9581508b21048141d450a120140540a00d70145426a810a8015880000000000000000000000000000000000000000000000023fe41d450a120140440a00d70145426a810a801588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "641d470a120140540a00d701454268011f829510841d470a120140540a00d70145426a011f828510"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "741d470a120140540a00d70145436a811a801588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "741d4702120140540a00d70145422a015f868510741d470a120140540a00d70145436a811a001788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "741d4702120140540a00d70145436a814a805588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S075.C085
