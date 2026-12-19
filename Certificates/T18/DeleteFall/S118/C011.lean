import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 241786 through 241788 of forest segment 118 (3 roots,
walk cost 421). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C011
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "12753ca31110b83226685c029dc11990f8a6046a98b1028a48249d430a020140540a00eaa89a801d0205200790000000000000000000000000000000000000000000000001bfe495430a020140540a00eaa89a809d0285201790000000000000000000000000000000000000000000000001bfe495430a020140540a00eaa89a809d0285200790184681315bcae320233a850601487c562698674c0812b8ffc35495430a020140540a00eaa89a801d0285200790121501af440511b08659cae429806986f8ac44094e98392f8dc495430a020140540a00eaa89a801d02842007900b033c445016161e286a5c32c1c119d2b110cf8b00d428efce4495430a020140540a00eaa89a001d0285200790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d430a020140540a00eaa89a809f0285200790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d430a020140540a00eaa89a809d0285201790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "849d430a020140540a00eaa89a009e8295200b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S118.C011
