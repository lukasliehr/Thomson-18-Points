import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205701 through 205713 of forest segment 100 (8 roots,
walk cost 1205). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C168
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "2e53070209e0599a989d051b1302b8ef2044602daa8a0d45a96998502021140500200e0a84aa2c2855400ab800000000000000000000000000000000000000000000000023fe6998102021140500200e8a84aa0c2855400ab80066291718352e381027a82c62c68501a2494f07ba2409ae2dba6990502021140500200e8a84aa2c2855400ab80022590f1821460246c7b8ad62c62011e9329a80b8b089c702836990502021140500200e0a84aa2c2855400ab800000000000000000000000000000000000000000000000023fe6990102021140500200e8a84aa2c2855400ab800000000000000000000000000000000000000000000000017fe6918502021140500a00e8a84aa2c2855400aa901c148e0d4448f02c4a29ccc53511600c47ac411a5c581eb51856918502021140500a00e0a84aa2c2855400aa900af3206b629a488201708e9396034ad8a0382f8a1a2219b58d36910502021140500a00e8a84aa2c2855400aa900000000000000000000000000000000000000000000000023fe6898502021140500200e0a84aa2c2855400ab800000000000000000000000000000000000000000000000023fe6898102021140500a00e8a94a82c2855400ab801232a90c09847041b1791cb218612b00e8b50a78a0959e8d2826890502021140500200e8a84aa2c2855400ab801ea2a18e4c4901ac4601c2d5222c034d05b8447a4e508dac46b299c50a021140500a00e8a94a82d20005102b8808559d0008cc96a9d063e220904538de6435c9845405b0be449299c50a021140500a00e8294aa2d20025802a8808559d0008cc96a9d063e220904538de6435c9845405b2be904299c50a021140500a00e8294aa2d20025800a88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "76998502021140500a00e8a94aa2d28554002b908699c50a021140520a00e8a94aa2c1c0aa008218"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "46998502021140500a00e8a94aa2c2855400ab90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "86998502021140500a00e8a94aa2d2c554002a90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "66998502021140500a00e8a94aa2c2c55400aa90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "86998502021140500a00e8a94aa2c3c55400aa10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "6699c50a021140500a00e8a94aa2d20025902a88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "6699c50a021140500a00e8a94aa2d20025102b88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C168
