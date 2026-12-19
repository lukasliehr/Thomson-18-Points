import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239060 through 239104 of forest segment 116 (15 roots,
walk cost 1107). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C165
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨18,hex% "23fe695410a021140460a00eaa88a805540819605200513b5e9299881c1c45a801819a572462621ea590f1007c9dae68d410a021140560a00e2a88a805540819604200513b5e9299881c1c45a801819a572462621ea590f1007cc1ae68d410a021140560200e2a88a805540819605200714313023967019a15144f8300a2b9236bd0612e2121d6fc8e68d410a021140460a00eaa88a805540819605200513b5e9299881c1c45a801819a572462621ea590f1007c8dae68d410a021140460a00e2a88a805540819605200000000000000000000000000000000000000000000000023fe68d410a020148540a00e2a88a80d4001786052000a5b0e1298481c6046b9e9314221b9f0021aa590e96445bdb568d410a020140540a00e2a8caa05540858114081a712c81301838a608729e5394238a5c23120b0350f62a8e19168d410a020140540a00e2a8caa0554081911408000000000000000000000000000000000000000000000001bfe68d410a020140540a00aaa8caa05540858114080000000000000000000000000000000000000000000000023fe68d410a020140540a00a2a8caa055408591140816101e0a488c3445e4635c5334a110e2c59dc90110a83c3327168d410a020140540a00a2a8caa05540858114080000000000000000000000000000000000000000000000023fe68d410a020140540200e2a8caa05540858114080000000000000000000000000000000000000000000000023fe68d410a020140500a00eaa8caa0554084911408048381e60b92d5c14c21471019aa410e54c1ec10c315b99edb268d410a020140460a00e2a88a805541819605201660b8654914078a0763628094ee10e2958090629a67a23f8d268d410a020140440a00e2a8caa055408591140816a80ce111808645e4695c933ca119e30021aa111cb626ba27468d410a020140440a00e2a8caa0554085811408191389e9299a8740645a801819a74c462621ea590ae007369a168d4102021140560a00e2a8ca805540819154000000000000000000000000000000000000000000000000023fe28d410a020140540a00eaa8ca80554085811408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "869d410a020140540a00ea08caa0d5011790aa40769d410a020140540a00ea88caa0d50117902a40769d410a021140540a00eaa8caa0d50106100788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4102020148540a00eaa8caa0d50107815408"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d410a020148540a00eaa8ca80d50117820520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d410a020148540a00eaa88a80d50117860520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "869d4102020148540a00eaa8ca80d50157820520769d4102020148540a00eaa8c8a0d50157805420"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d4102020148540a00eaa88a80d50157860520"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "869d410a021140560a00ea88caa0554181902a40569d4102021140560a00eaa8caa0554181915400869d410a020140540a00eaa8caa0554081919508769d4102020148540a00eaa8caa0d50143805508"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "469d410a021140560a00eaa88a80554181960520"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "469d410a020140540a00eaa8caa0554085919408"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C165
