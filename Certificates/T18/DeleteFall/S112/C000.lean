import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229376 through 229409 of forest segment 112 (10 roots,
walk cost 1120). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨17,hex% "23fe69d410a021140500a00caa98aa0560003900a18000000000000000000000000000000000000000000000001bfe69d410a020140500a00eaa9ca209a01a0102f80000000000000000000000000000000000000000000000001bfe69d410a020140500a00ea89ca20da002a402f8008c5a02348145819ed89dc219ca1241e95b846445806a89584a69d410a020140500a00e8a9ca209a01a0100f90160235308bd8a28cc20a0ee5b14072628688253bcc41c12cc6869d410a020140500a00caa9ca209a01a0102f80160235308bd8a28cc20a0ee5b14072628688253bcc41c12c86869d410a020140500a00caa9ca209a01a0100f9002343145310e068a29741eb288233b80d23d2b62a068a2f487c69d410a020140500a00ca89ca20da002a402f8002343145310e068a29741eb288233b80d23d2b62a068a2f447c69d410a020140500a00ca898aa0da002a402f800d128a0e3b42c02c6a2212f8340c520c40897178cae49ff48eb69d410a020140500a00ca88ca20da002a402f80000000000000000000000000000000000000000000000001bfe69d400a020140500a00ea89ca80da002a402f800866a8235818589e08725e2394237a56e110d0445806a83cc8169d400a020140500a00ea898aa0da002a402f801e71302e89930521601948d5a22c038a749a0a1046f6927c13169d400a020140500a00ca89ca80da002a402f800866a8235818589e08725e2394237a56e110d0445806ab1518669d400a020140500a00ca898aa0da002a402f800000000000000000000000000000000000000000000000023fe69d400a020140500a00ca898aa0da002a402e800000000000000000000000000000000000000000000000023fe69d400a020140500a00ca898a80da002a402f800000000000000000000000000000000000000000000000023fe699410a021140500a00caa98aa0d40007900a180000000000000000000000000000000000000000000000023fe695410a020140500a00ca89ca20da002a402f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d410a021140500a00eaa9caa0d60007900a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d410a021140500a00eaa9caa0d6000e100788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "669d410a020140500a00eaa9caa09c01a0101f90769d410a020140500a00eaa9caa09d01a0101790869d410a020140500a00eaa9caa05a8190102b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d410a020140500a00eaa9caa09e01a0100f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d410a020140500a00eaa9caa09a01a0102f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "769d410a020140500a00eaa9caa09a81a0102b90869d410a020140500a00eaa9caa09e81a0100b90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "769d410a020140500a00ea89caa0da002a402f90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C000
