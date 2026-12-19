import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 152229 through 152230 of forest segment 74 (2 roots,
walk cost 566). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S074.C092
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "17fe61d470a020140500a00d701454620810f8055100000000000000000000000000000000000000000000000023fe61d470a020140500a00d701454620010f805510182591e1300e36a5d042a25091a53c5e230d2b03910628f492161d470a020140500a00d701454600810f8055101464c00d6396f29c820a0710390a62d31788d0394241b76a08341d470a020140500a00d701454700810f8455100000000000000000000000000000000000000000000000023fe41d470a020140500a00d701454700810f8455000cc08a0428dab728f17a500234674c106104b15b14e782d293e21d470a020140500a00d701454720010f8055100000000000000000000000000000000000000000000000017fe21d470a020140500a00d701454700810f8455100000000000000000000000000000000000000000000000013fe21d470a020140500a00d701454700810f8055100000000000000000000000000000000000000000000000023fe21d4702120140500a00d7014547200117805510044339681a40f0c0b1535872190e105a35300f2c1713a6c955521d4702120140500a00d701454700811780551014c2202f83a2d59ca230c094ad8a440f1038c32bc44684548dd21d450a120140500a00d701454720010f8055100000000000000000000000000000000000000000000000023fe21d450a120140500a00d70145472001078055100000000000000000000000000000000000000000000000017fe21d450a120140500a00d701454700810f805510"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "661d470a120140500a00d701454700811f845510"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "661d470a120140500a00d701454720811f805510"⟩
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
end Thomson18.Deletion.Images.Fall.S074.C092
