import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 323698 through 323773 of forest segment 158 (16 roots,
walk cost 969). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S158.C005
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "17fe4954312022100540a8aa00edc00bc0017401a180000000000000000000000000000000000000000000000017fe4954312022100540a8aa00edc00bc0017401a08000000000000000000000000000000000000000000000001ffe4954312022100540a8aa00edc00bc0017400a180000000000000000000000000000000000000000000000017fe4954312022100540a8aa00edc00b80017401a180000000000000000000000000000000000000000000000017fe4954312022100540a8aa00edc009c0017401a180000000000000000000000000000000000000000000000017fe4954312022100540a8a200edc00bc0017401a1814559c880243033d8e889a31a0c4095f1531c7834024ad82c7b4954312022100540a88a00edc00bc0017401a180000000000000000000000000000000000000000000000017fe4954312022100540a82a00edc10bc0017401a180000000000000000000000000000000000000000000000017fe4954312022100540a82a00edc10b80017401a180000000000000000000000000000000000000000000000017fe4954312022100540a82200edc10bc0017401a180000000000000000000000000000000000000000000000017fe4954312002100540a8aa00edc00bc0017401a180000000000000000000000000000000000000000000000023fe4954312002100540a8aa00edc00bc0017401a08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7491c11a123100540a8aa00edc12d40007410e08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨12,hex% "8495c312022100540a8aa00edc101d01701017508495c312022100540a8aa00edc101f01701007508495c31a022100540a8aa00edc10960114100f508495c312022100540a8aa00edc101701741007508495c31a022100540a8aa00edc101701341007508495c21a022100540a82a00ed81017a13411a8a08495c312022100540a8aa00edc109521505015488495c312022100540a8aa00edc101521701015588491c112022108540a8aa00edc12d5015600074884918112022108540a8aa00edc12d5055240154874918112022108540a8aa40edc12d5054140550864918112022108540a8aa40edc12d50550401548"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495c31a022100540a8aa00edc109c000f501418"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6495c312022100540a8aa00edc10bc0017401a18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7495c312022100540a8aa00edc10bd0016100748"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 16 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S158.C005
