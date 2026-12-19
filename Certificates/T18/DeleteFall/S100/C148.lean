import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205635 through 205636 of forest segment 100 (2 roots,
walk cost 274). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C148
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe619c50a021140520a00e8a90aa2c0410190aa801a7411660b0111c12e129e5418248a9a22be0c038e35a55c07e619c50a021140520800e8a90aa2c0410190aa901e84918e3c4d02ac0a08c4d5222c034c47c1693b8411956643d619c50a021140420a00e8a90aa2c0410190aa9020a485ab2b0910384f19d06444866a990784405a46571e3ed91619c50a021140420a00e8a90aa2c0410190aa800000000000000000000000000000000000000000000000023fe619c50a021140420a00e0a90aa2c0410190aa800000000000000000000000000000000000000000000000023fe619c50a021140420a0068a90aa2c0410190aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7699c50a021140520a00e8a94aa2c0410190aa90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8699c50a021140520a00e8a94aa2c1410190aa10"⟩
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
end Thomson18.Deletion.Images.Fall.S100.C148
