import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 85831 through 85842 of forest segment 41 (3 roots,
walk cost 172). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S041.C077
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "a25a20689dae510034bd815b448485e71b94c898900147a1a55110712120108500a40a85505536804d40185080853b84f1c0110accc521a94298e090c3009e58456d3a6044275110602120108520a40a85545537804d400a5080ad7a8690208761a0e0ae22095e481c4e629068a5a01acf546e5110302120108520a40a85545537804d400a50812e50582401a45962f19a07284904b4ef8ac023206c7282c8225110212120108520a40a85545537804d400a5081430b5107c52c1180559c8e53160720714b446206077962a05b1110312120108520a40a85545537804d400a508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "65110712120108520a40a85545537804d401a50875150712120108520a40a8554553780454058508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "75110512120108520a40a855455378045405ad08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S041.C077
