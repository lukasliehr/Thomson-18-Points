import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 93977 through 93982 of forest segment 45 (2 roots,
walk cost 373). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S045.C029
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1a33a96f488ce4022c2c08128988891ae59de91860a019c34937918112020108520a40a85590522a81aa00aa200000000000000000000000000000000000000000000000023fe7918112020108520a40a85590522a81aa00aa001671b14d2984803a2f4c0812888663a2d1a20a585e901cf75c37918112020108520a40a85580522a81aa00aa201a3828cf488ee4022c2ac812bd888904e59d2d1860a01b9d5c37918112020108520a40885590522a81aa00aa2004b694f178d00331ca224306016579a04125a770d510a1f69c27918112020108420a40a85590522a81aa00aa200000000000000000000000000000000000000000000000023fe7818112020108520a40a85590522a84aa00aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "57118112020108520a40a855d412aa85aa102aa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "67918112020108520a40a855d052aa85aa00aa20"⟩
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
end Thomson18.Deletion.Images.Fall.S045.C029
