import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 242527 through 242533 of forest segment 118 (5 roots,
walk cost 857). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C066
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "13fe4990102021148560a40eaa80a832214aa0554000000000000000000000000000000000000000000000000023fe4990102021148560a40eaa80a832214aa0454001e45c44d621c380141498a771e2962de51a8020c10d218e85474990102021148560a40eaa80a832214aa0154001c46404a595e1881a349d063b9312bd6c184405408d4195759a4990102021148560a40e2a80a832214aa055400000000000000000000000000000000000000000000000001bfe4980102021148560a40eaa80a832214aa0554002034382b615a4881e251d263c4ae4ad830bc405220469b120384890102021148560a40eaa80a836214aa0554000000000000000000000000000000000000000000000000017fe419410a121140540a00eaa80a836215a8010b8014c101d04c46b234272a0cf5300d341115888119d2f2b8b1cc6419410a121140540a00e2a80a836215a8010b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8499410a123148540a00eaa80a836215a8010780"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6499410a123140540a00eaa80a836215a8010f80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6499410a023140540a00eaa80a836215a8010f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7499410a123140560a00eaa80a836215a8010b80"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "74990102023148560a40eaa80a836215aa055400"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S118.C066
