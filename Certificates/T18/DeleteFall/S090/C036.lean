import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 184964 through 184965 of forest segment 90 (2 roots,
walk cost 63). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S090.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "907190008ca95a98f89da21c08f094e64344e4c5405b07d066695410a020140540a00e828caa25421b00037800000000000000000000000000000000000000000000000017fe695410a020140540a00e828caa15421b0003780128311b15c14e1bc071142c628c8681698c08f138e30963684b695410a020140540a00e8288aa35421b00037801076919053d311b8061142b431467b40b4c604138e30975cd0a695410a020140540a00e8288aa15421b0003780000000000000000000000000000000000000000000000001bfe695410a020140540a00e028caa15421b000378018122151741ab314e01246f6280b4c50d138a733c23811b2c61695410a020140500a00e828caa35421b00037801613a5b07c54c298820206e531606a229709e63942480fdb514695410a020140500a00e828caa15421b000378004e628a01852641e0d7ae240947023c4e49cc868171533f5d83685410a020140540a00e828caa25421b0003780000000000000000000000000000000000000000000000001ffe615410a020140540a00e828caa25421b00037800c74920c5b4af0b808128710350653162792114b823397df073495410a020140540a00e828caa35421b0003780000000000000000000000000000000000000000000000001bfe495410a020140540a00e828caa35401b0003780000000000000000000000000000000000000000000000001bfe495410a020140540a00e828caa31421b0003780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8695410a020140540a00e828caa35421bd000b888695410a020140540a00e828caa35421b0003f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S090.C036
