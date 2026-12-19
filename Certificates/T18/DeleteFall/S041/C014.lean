import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 84544 through 84552 of forest segment 41 (3 roots,
walk cost 375). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S041.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1280388d645701bc4751825520ce62d238c082034e50bf8f85b719050a021100520a40a05445572824aa014288000000000000000000000000000000000000000000000001bfe719050a021100520a40a05445572824aa005288000000000000000000000000000000000000000000000001bfe719050a021100520a40a05445562824aa01528808c428e30acd12c1af025c2418812c14e13da93c58058c4697e719050a021100520a40a05445562824aa0142880000000000000000000000000000000000000000000000023fe719050a021100520a40a05445562824a801428810c338490b4111bcf022965410ce54022644af00ced5a6f0516719050a021100520a00a05445572824aa0142880000000000000000000000000000000000000000000000023fe319050a021100520840a05545572824aa005288"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7719050a021100520a40a05545572824ea015288"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8719450a021108520a40a05545572824e8014a087719450a021100520a40a05545572824e0016a88"⟩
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
end Thomson18.Deletion.Images.Fall.S041.C014
