import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 321186 through 321194 of forest segment 156 (6 roots,
walk cost 261). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S156.C097
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "18620a0f6ad0a3a4232b811035825c548324f01bc8e287b08114910502022108540a8aa00e9e82d505520015480228bc032accc3b51053924791c232143094e9581908b5d986c4910502022108540a8aa0069e82d5055240154018f1ace1709a08920a415263960b4c5c408da0119ea623e04114910102022108540a8aa40e9e02d504554234200cf889c32b42c3ad0a8012478e0d520c4094f15818e489d986c4910102022108540a8aa00ede02d505520015480000000000000000000000000000000000000000000000023fe4910102022108540a8aa00ed682d505404055080ec186088a9a9308a05b88f5b4024c06a43227285e671166c534910102022108540a8aa00e9e02d50551423420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "64910502022108540a8aa00e9a02d5055742b42064910502022108540a8aa40ede82d5054140550864910502022108540a8aa40e9e02d50555423420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "64914502022108540a8aa40ede82d5005501414884910502022108540a8aa00ede82d5054340550864910502022108540a8aa00ede82d50552401548"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S156.C097
