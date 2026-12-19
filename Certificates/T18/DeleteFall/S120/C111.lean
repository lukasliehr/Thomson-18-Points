import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 246727 through 246730 of forest segment 120 (2 roots,
walk cost 212). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S120.C111
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1e8834a3110e972a26585802be2770466441246a98b1019d84c49d4302122140540a00eaa89a80a400139050180000000000000000000000000000000000000000000000023fe49d4302122140540a00eaa89a802400139050180000000000000000000000000000000000000000000000023fe49d4302122140540a00eaa09a80a4001390501810770d860b4111412b791454186f534812c60c009c75a49bc6a49d4302122140540a00e2a8da80a40013905018000000000000000000000000000000000000000000000001ffe49d4302122140540a00e2a8da80250013905018000000000000000000000000000000000000000000000001ffe4954302122140540a00eaa8da80a400139050180000000000000000000000000000000000000000000000023fe4954302122140540a00eaa0da80a40013905018"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4302102140540a00ea88da80ad012a401790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d4302122140540a00eaa8da80a50017905018"⟩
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
end Thomson18.Deletion.Images.Fall.S120.C111
