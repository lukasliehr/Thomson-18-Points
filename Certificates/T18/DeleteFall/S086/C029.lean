import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 176266 through 176269 of forest segment 86 (2 roots,
walk cost 82). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S086.C029
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1e3614ed099c8144045416930a2963c23021aa712075948408b49d450a221140520200e82990a055c4540404280000000000000000000000000000000000000000000000023fe49d450a221140520200e82910a055c4540404282282900e68e023bcc14a96c8a4cc580221c0e57b948236b4c9149d450a221140520200e828d0a055c4540404282282900e68e023bcc14a96c8a4cc580221c0e57b9482348d5be49d450a221140520200e82850a055c4540404282282900f08963338ed4b20a88586209201c0a77b90a5b6b4c9148d450a221140520a00e82990a055c4540404281e3614f12216603441525d06022133d23129a872e0521c8408b48d450a221140520a00e828d0a055c454040428000000000000000000000000000000000000000c0a88201bbff48d450a221140520200e82990a055c4540404281604a910799a71446c291c1331614922e7b50a188a70437948948d450a221140520200e82950a055c4540484280000000000000000000000000000000000000000000000023fe48d450a221140520200e82910a055c454048428000000000000000000000000000000000000000c0a88201bbff48d450a221140520200e828d0a055c4540404280a24ad1071d460446c205ed3302b011c97b54888cb011e799ae48d450a221140520200e82850a055c454048428"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "749d450a221140520a00e829d0a0d5c454040428449d450a221140520a00e82950a0d5c454048428"⟩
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
end Thomson18.Deletion.Images.Fall.S086.C029
