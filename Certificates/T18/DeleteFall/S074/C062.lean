import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 152163 through 152163 of forest segment 74 (1 roots,
walk cost 153). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S074.C062
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1a14bc91640ce59d4028868629c88ace5780c91b42281284cd361d440a021140500a00d70105432a81a4002f800000000000000000000000000000000000000000000000023fe61d440a021140500200d70145432a81a4002f800291be25018475a190539a4691c2094e38190a601e98aed642261d410a021140500a00d70145432a81a4002f801672b46f540d10b0081248e4298071a2b11209785a33954812c61d410a021140500a00d70145432a81a4002e800000000000000000000000000000000000000000000000023fe61d410a021140500a00d70145412a81a4002f800000000000000000000000000000000000000000000000023fe615450a021140500a00d70145432a81a4002e800000000000000000000000000000000000000000000000023fe615450a021140500a00d70145412a81a4002f801ae0a86c2c4d03bc494100b520d08b00e20ce9589a57869055760d410a021140500a00d70145432a81a4002f8002f22622020a769990729636920339422729064bc0c8ac11d1841d440a021140500a00d70145432a81a4002f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "561d450a021140500a00d70145472a81a4002f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S074.C062
