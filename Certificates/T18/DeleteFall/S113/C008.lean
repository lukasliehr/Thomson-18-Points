import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 232350 through 232352 of forest segment 113 (3 roots,
walk cost 707). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S113.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "20c7904a5a62871da1300a34c5e72c16c520c30b80d20ac1c0849d430a020140500a00eaa9d0209c0455001f800c43a9ec5b4ae0a00914071009a85316e219f14c0233956601149d430a020140500a00eaa9d0009c0455201f8010a710c2185277b60c89560194ef310304c50d1396c503e2004499430a020140500a00eaa9d0209c0455201f800c43a9ec5b4ae0a00914071009a85316e219f14c0233965887e499430a020140500a00eaa9d02095045500179006179964028504c50d730e5321e3209aa3942e0322982f7741c499430a020140500a00eaa9d0009d04552017800ab044ee69981209481c12f7080c5a605091aa89c6643e04436499430a020140500a00eaa9d0009c0455201f800ef13086685c040e0a4ae25096095b84419e2c034cf5225b818499430a020140500a00eaa9d0009c04552017900000000000000000000000000000000000000000000000023fe499430a020140500a00eaa9d0009c0055201f800b10c06a59180689c7321e9838253a56c008838a9a67a207c71499430a020140500a00eaa9d0009504552017900000000000000000000000000000000000000000000000023fe499430a020140500a00eaa1d0009c0455201f800000000000000000000000000000000000000000000000023fe499430a020140500a00eaa1d0009c04552017900000000000000000000000000000000000000000000000023fe499430a020140500a00ea89d0009c0455201f800000000000000000000000000000000000000000000000023fe499430a020140500a00ea29d0009c0455201f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d430a020140500a00eaa9d0209c0455201f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d430a020140500a00eaa9d0209f0455200790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "649d430a020140500a00eaa9d0209d0455201790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S113.C008
