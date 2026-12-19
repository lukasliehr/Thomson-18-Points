import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 322759 through 322872 of forest segment 157 (21 roots,
walk cost 893). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S157.C037
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe491451a023100540a80200e9e02d6002ac00f40000000000000000000000000000000000000000000000001bfe491451a023100540a08200eda02c2802ac0ab40000000000000000000000000000000000000000000000001bfe491450a023100540a88200eda02c2802ac0ab400236ac49381c4796068a988194e9785c2601643220d8aab7c84491441a023100540a88200e9e02c2802ac0ab40023638882816279e26829a928cee0bd22030c45b6088a8ce160491441a023100540a80200e9e02c2802ac0ab40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8491451a023108540a8aa00ede02d500074106087491451a022108540a8aa00ede02d5001541124874914512022108540a8aa00ede02d50155410248"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8481451a023100560a8aa00e5e02d084c0302b507491451a023100540a8aa00ede02d50007410618"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨9,hex% "8490451a023100540a8aa00e5e02d705c02007508491451a023100560a8aa00ede02c080a1502a488491451a023100160a88a00ede02d4800b502a888491451a023100560a8aa00e9c02d48270200b5084914512022100560a8aa00ede02d0a155002a5084910512023100560a8aa00ede02d0a554002a5074910512023100560a8aa00ede02c0855400ab5084910512023100560a8aa00ede02d08554002b5084910512023100560a8aa00ede02d48554000b50"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "84914512023000540a8aa00ede02d60354000f5084910512023100540a8aa00ede02d28554002b50"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7491451a023100540a88200ede02d6002ac00f50"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7491451a023100540a88200ede02c2802ac0ab50"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "8491451a023100540a8aa00e9c02d68270200b50"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "8491451a023100540a8a2006de02d70007500ac86491451a023100540a8aa00e9c02c2827020ab50"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 21 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S157.C037
