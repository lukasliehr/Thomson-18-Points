import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 40790 through 40804 of forest segment 19 (10 roots,
walk cost 820). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S019.C055
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "16568d5023c0e144ec0a0c9331487922d008a182dc71a7b7837491c10a221110520a80a0074aa274058040aa88000000000000000000000000000000000000000000000001bfe491c10a221110520a80a0070aa374058040aa88000000000000000000000000000000000000000000000001bfe491c10a221110520a80a0070aa354058140aa8808813dc96962180163618ea49dcd58ca0640225448f41946957491c10a221110520a80a0070aa354048140aa881a8504ec1441023cae1ad26520c48b04f0c1a029c6b7277dcb3491c10a221110520a80a0070aa274058040aa880000000000000000000000000000000000000000000000023fe491c10a221110520a80a0070aa274048140aa880000000000000000000000000000000000000000000000023fe491c10a221110520a00a0070aa354048140aa880000000000000000000000000000000000000000000000023fe491c10a221110420a80a0070aa274048140aa880000000000000000000000000000000000000000000000023fe491c10a021110520a80a0070aa354048140aa880000000000000000000000000000000000000000000000023fe490c10a221110520a80a0070aa274058040aa8822a4056c2b48e03c5019d26890c8531b00bc405a46571f7a9e3490c10a221110520a80a0070aa274048140aa88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8491c10a221110520a80a0074aa37405a1002bc88491c10a221110520a80a0074aa37405a9000bc8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491c10a221110520a80a0074aa374058140aac8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7491c10a221110520a80a0074aa3740581c0aa88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "8491c10a221110500a80a0074aa37405a4002fc87491c10a221110500a80a0074aa37405ac000fc88491c10a221110500a80a0074aa37405ae0007c87491c10a221110520a80a0074aa3740583c0aa08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8491c10a221110500a80a0074aa37405a5002bc88491c10a221110500a80a0074aa37405ad000bc8"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S019.C055
