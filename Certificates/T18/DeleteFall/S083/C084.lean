import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 170533 through 170536 of forest segment 83 (4 roots,
walk cost 614). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C084
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "1bfe691c102021140520a00e8284aa35421aa8154001e4144c869dc3801414acac71e29580451b14d0c10f21ad8113691c102021140520a00e8284aa25421aa815400000000000000000000000000000000000000000000000001bfe691c102021140500a40e8284aa35421aa815400145889e10186e4b50c24167789a8310313940a80d2e62c9f931691c102021140420a00e8290aa35421aa8154001aa4184428d898c1cf584e0398858a47043c2e5b14d1011183d691410a021140520a00e82948235421aa805520068895870b40e23d5012d26790c8534450c18071e235a5d09476914102021140520a00e8284aa35421aa8154000000000000000000000000000000000000000000000000023fe6914102021140520a00e8284aa35421a88154000000000000000000000000000000000000000000000000023fe6914102021140520a00e8284aa35401aa8154000000000000000000000000000000000000000000000000023fe6914102021140520a00e8284aa35021aa8154000000000000000000000000000000000000000000000000023fe6914102021140520a00e8284aa25421aa8154000468122b2b00d1b90f0a4ea6bc8642980114305b8f11a52d2116914102021140520a00e8284aa15421aa815400000000000000000000000000000000000000000000000001bfe615c102021140520a00e8284aa35421aa815400000000000000000000000000000000000000000000000001bfe615c102021140500a40e8294aa35421aa81540018d7810629c8e1c4505a541311e8844611354c5a4e503835425615c102021140500a40e8290aa35421aa8154000000000000000000000000000000000000000000000000017fe615c102021140500a40e8284aa35421aa8154001e51b44660600891ca5a1273a62572c640880c819ed5238a8276154102021140520a00e8294aa35421aa815400"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c102021140520a40e8294aa35421aa815400"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8695c10a021140520a40e8294aa35401aa820850"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695c10a021140520a40e82948235421aa805520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695c10a021140520a40e8294aa25401aa860850"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C084
