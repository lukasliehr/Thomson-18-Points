import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228865 through 228868 of forest segment 111 (2 roots,
walk cost 194). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C070
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1cd21d516410f1a4450182b6291182c0d325c223ce508ce446c699410a020140500a00eaa9ca829a0025002b880e84ac0d619c178a238114528ce962dc17c22a00886435d9414699410a020140500a00eaa8caa2da0025002b881c81118f4c46d01cab0a8d050191434825c0c12b92f19d01885699410a020140500a00eaa8caa29a0025002b8822c30d4e6bd103ac45090098a14c5c0cd024ef209c5184dd433699410a020140500a00caa9ca82da0025002b88005534e32092171a2b7b208284677088f481a682d8a4467f01a699410a020140500a00caa9ca829a0025102b881cd21d516410f1a4450182b6291182c0d325c223ce508ea2159699410a020140500a00caa9ca829a0025002b880000000000000000000000000000000000000000000000023fe699410a020140500a00caa9ca829a0005102b880035218111925811eb8b5c719ca11348f4b80a41a0b646a544c699410a020140500200eaa8caa2da0025002b88000000000000000000000000000000000000000000000001ffe699400a020140500a00eaa8caa2da0025002b880065312208ce45962e835e828c24138ef681303214c5c4eace4699400a020140500a00caa9ca82da0025002b880000000000000000000000000000000000000000000000023fe689410a020140500a00caa9ca82da0025002b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699410a020140500a00eaa9caa2de000d100b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699410a020140500a00eaa9caa2da0025102b88"⟩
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
end Thomson18.Deletion.Images.Fall.S111.C070
