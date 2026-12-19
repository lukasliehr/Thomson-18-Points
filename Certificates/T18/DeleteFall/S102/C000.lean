import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 208896 through 209161 of forest segment 102 (21 roots,
walk cost 1816). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S102.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "122744a3502017990c3ada4724ef0904b894666819042b3acd549d4712120140540a00e0a842a268004a8015880000000000000000000000000000000000000000000000017fe49d4312120140540a00e8a842a268014a805580068605440244e3bdab81a2508cc82bc8d540e20322972ecb52149d4312120140540a00e8a842a268004a8015880000000000000000000000000000000000000000000000023fe09d4712120140540a00e8a842a268004a801588000000000000000000000000000000000000000000000001ffe09d4710120140540a00e8a842a268004a8055880000000000000000000000000000000000000000000000017fe09d4312120140540a00e8a842a368014a805580069594e20208e535ec89a01184a8311e7829a27262c02d354fc09d4312120140540a00e8a842a368004a8015880000000000000000000000000000000000000000000000023fe09d4312120140540a00e8a842a360004a801588000000000000000000000000000000000000000000000001ffe09d4312120140540a00e8a842a268014a8055800000000000000000000000000000000000000000000000023fe09d4312120140540a00e8a842a268004a801588128544cd71de18144402c6c71d2b6004f8c14d3102540f8297009d4310120140540a00e8a842a368004a80558812a1b9906ade54188209c110312e5b55089c46415e418646e5809d4310120140540a00e8a842a268004a80558804e511870b4111c12b415e6418305348f28d80138f15a4700220994112020140540a40e8a842a36805aa015580000000000000000000000000000000000000000000000001ffe0994112020140540a40e8a842a26805aa01558002640e2522c0c140ef6a5ca698811a14013cb062dc78a4f45400954712120140540a00e8a842a368004a801588200438cb696217892351c8c4c4ee581832bc4d50486441ed0610914512020148540a40e8a842a36804aa015580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "74954702120148540a00e8a842a378114280558884954702120148540a00e8a842a378114380550884954702120148540a00e8a842a270015782703084954702120148540a00e8a842a268015782b0308495470a120148540a00e8a842a270011782703074954702120140540a00e8a842a378114a005788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "84990512120148540a40e8a842a36805a805558084954702120148540a40e8a842a270015582703064954702120148540a40e8a842a268015582b030"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74994512120148540a40e8a842a36805a8015580"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "84990512021148560a40e8a842a36805aa055400"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "64994512020148540a40e8a842a36805aa015580"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "8499451a021140560a00e8a842a368058180aa8874994512020140540a40e8a842a36805aa815580"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "749d451a021140540a00e8a842a36800aa818588"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "749d4512020140540a40e8a842a36801aa815580"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "649d4712120140540a00e8a842a368014a805588"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨4,hex% "74910512120148540a40e8a842a37805a805558084910512120148560a40e8a842a37805a8055500849d4712120140540a00e8a842a368015a001788849d4712120140540a00e8a842a368014a005788"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 21 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S102.C000
