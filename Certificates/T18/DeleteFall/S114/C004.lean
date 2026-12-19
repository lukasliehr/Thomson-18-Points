import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 233764 through 233773 of forest segment 114 (6 roots,
walk cost 480). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S114.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "13fe4990112120148540a40e2a842a36805a804558012c281c813c71235468056740d4d340258b00479d2b13bc28864990112120148540a40e2a842a32805a804558004c311e91b8110c0eb6950a419aa1c080604af139713a7258664990112120148540a40e2a842a26805a80455800c27c545611a3724e80402b709e74ac0d310b16291008dbc03d4990112120148540a40e2a842a16805a804558004c311e84b8710402b694ea419aa1c0805b02f1393129f14c464890112120148540a40e2a842a36805a804558006f7058402c503c50d519253220f23543094e20322972c3eca74890112120148540a40e2a842a36804a804558006f7058402c503c50d519253220f23543094e20322972c4cd404890112120148540a4062a842a36805a80455800ef481660b0511c10a691c541a011a9a47962c008e95ba579814890112120148540840e2a842a36805a804558012e3818a22c7113506805e540c303354c895e402d2713bd90ba4890112120140540a40e2a842a36805a80455801486c4245820279dc61b125724e5789710c0c4030686aafe8a24890112120108540a40e2a842a36805a8045580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "84990112120148560a40eaa842a36805a8055500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64990112120148540a40eaa842a36805a8055580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74994112120148540a40eaa842a36805a8015580"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "84994112020148560a40eaa842a36805aa01550074990112020148540a40eaa842a36805aa0555808499411a120140540a00eaa842a36805a8011f80"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S114.C004
