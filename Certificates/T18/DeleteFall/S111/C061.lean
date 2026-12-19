import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228717 through 228730 of forest segment 111 (7 roots,
walk cost 829). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C061
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1d14054c6acf013c0919486820d15b14d23d20104677169412a699410a021140500a00caa9ca82c0000b80ac180000000000000000000000000000000000000000000000013fe689410a021140500a00caa9ca82c2000b80ac180883bc49715a1882036196a395cb48c20641e25448d4196059a689410a021140500a00caa98aa2c2000390aa18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7699410a021140500a00eaa9caa2d20007802e187699410a021140500a00eaa9c822c3c05520aa10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699410a021140500a00eaa9caa2c2000790aa18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8699410a021140100a00ea89caa2d6000f902a48"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7699410a021140500a00eaa9caa2d2000f802c18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6699410a021140500a00eaa9caa2c2000f80ac18"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7699410a021140500a00eaa9caa2d6000d100b88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S111.C061
