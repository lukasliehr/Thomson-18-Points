import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 206865 through 206887 of forest segment 101 (12 roots,
walk cost 966). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C009
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "23fe699450a020148500a00c8a98aa25500158110880000000000000000000000000000000000000000000000023fe699450a020148500800e8a98aa25500158110880000000000000000000000000000000000000000000000017fe699450a020140500a00e8a98aa2d500158112880ed33c0870e226060559149495cb81c610322f209483372f469699450a020140500a00c8a98aa2d500158112880000000000000000000000000000000000000000000000013fe699450a020140500a0068a98aa2d500158112881500b46f71220589872a0c94c18b714f1008811a9a67a03f4e4699450a020140500a0048a98aa2d50015811288144789850ac101c50e4b4e6321e41355119420640ee5a57a453699450a020140500800e8a98aa2d500158112880000000000000000000000000000000000000000000000023fe699450a020140400a00e8a98aa2d500158102881b10a90e79a076096028c898256c89cae0350a1844679097c83619450a020140500a00e8a98aa2d50015811288"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "5699450a020148500a00e8a9caa2d500158112888699450a020148520a40e8a9c822d501150055207699450a020148500a00e8a9caa2d5001501138886994502020148500a00e8a9caa2d50152001788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699450a020140500a00e8a9caa2d50015811298"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6699450a020148500a40e8a9c0a2d50115845420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6699450a020148500a40e8a9c022d50115845520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "7699450a021140500a00e8a9c022d501079455207699450a021140500a00e8a9c0a2d501079454208699450a020140500a00e8a9c0a2d501179454207699450a020148500a00e8a9c022d501178455207699450a020148500a00e8a9c0a2d50117845420"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C009
