import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94199 through 94206 of forest segment 45 (4 roots,
walk cost 501). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S045.C055
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "a63cd00a0a968e24139672b1c23bc304280d490c35c5b44327118312120108520a00a855c0126a04aa81a5000a263e0850d60885a6238e93b5c22bd2b0302488d50321d60447118312120108500a40a855c0126a04aa81a50012271961502038a1af230e53a48f289ab8982e00d10629d60443118312120108500a40a855c0126a042aa1a5100ea710a30a4c86c22f131602988f38830522296b983581b44323118112120108520a40a855c0126a042aa1a510"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118312120108520a40a855c0526804aa21b510"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "77118312120108520a40a855c0527804aa21351077118312120108520a40a855c0527a04aa212510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77118312120108520a40a855c0126a04aaa1a510"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S045.C055
