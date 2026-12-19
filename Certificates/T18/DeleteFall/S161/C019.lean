import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 330656 through 330680 of forest segment 161 (11 roots,
walk cost 685). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S161.C019
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "2802d2c835e6394447287102d23531c26c0e8310258bed606b719810a121148520a0a890554127000554038101658b527184865320e021e27942471a27689888256050c08c4f7198102121148520a0aa154541268010c00ac180000000000000000000000000000000000000000000000013fe3198102121148520a0aa955541268010c00ac180000000000000000000000000000000000000000000000017fe3198102121148520a0aa955541268010c009c180ab0a0ef6c18a3244488c0e1a9805a608339a78904578546c433198102121148520a0aa955541268010c008c180280314d83927118657ac9102c6a6384d4c106204a78bf0e0773198102121148520a0aa955441268010c00ac180e87156050e02786264b1a42a4ef089ab1c224701483315284e3198102121148520a0aa955441268010c009c1818b6850048e04895e651dc23a4a17c6035b44432140733560263198102121148520a0aa915541268010c009c180000000000000000000000000000000000000000000000017fe3198002121148520a0aa955541268010c00ac18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7719810a121148520a0aa905541268005541b81087198102121148520a0aa955541270011401781887198102121148520a0aa955541268011401b818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7719810a121148520a0aa9055412780055413810"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "87198102121148120a08a955541268012a81bc1087198102121148120a08a95554126a012a81ac1067198102121148520a0aa955541268010c00bc1887198102121148520a0aa95554126a010c00ac188719810a121148520a0aa9555412700138007018"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "87198102121148520a0aa95554126a012c10a01887198102121148520a0aa9055412700055417c10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S161.C019
