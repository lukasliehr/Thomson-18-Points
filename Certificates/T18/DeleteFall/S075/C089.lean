import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 154214 through 154230 of forest segment 75 (6 roots,
walk cost 321). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C089
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1bfe41d0702120148540a40d70145426a80558040c80ee61101301a38a9e912e05384b04bc462362b03903628afc5841d0702120148540a40d70145426a80550040c8102236070b8111b12b795464346a718812c58013cf05a4c281c41d0702120148540a40970145426a80558040c80000000000000000000000000000000000000000000000023fe41d0702120148540a40950145426a80558040c8000000000000000000000000000000000000000000000001bfe41d0702120148540a00d70145426a8102c055c01a8581c7309838920a495e13942d8a5e41c18b1190a03aee44c41d0702120148540a00d30145426a8102c055c01030c1a92381112ce5628cf4380a68cc2644a122e077a49e12941d0702120148440a40d70145426a80550040c8000000000000000000000000000000000000000000000001bfe41d0702120148440a00d70145426a8102c055c00000000000000000000000000000000000000000000000023fe41d0702120148440a00d30145426a8102c055c00000000000000000000000000000000000000000000000023fe41d0602120148540a40970145426a80558040c820931111629a3701e1114eb644a74ac0a8342f139032196f43f4190702120148540a00d70145426a8102c055c00000000000000000000000000000000000000000000000023fe4190702120148440a00d70145426a8102c055c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "841d0702120148540a00d70145436a8143c05508741d0702120148540a00d70145436a8102c055c8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "741d0702120148540a40d70145436a80558140c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "841d0702120148540a40d7014543628155c05410841d0702120148540a40d70145436a8055c100c8841d4702120148540a40d7014542680155829510"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S075.C089
