import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 326808 through 326904 of forest segment 159 (21 roots,
walk cost 1478). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S159.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "2234956160a00791c83a9a68a4e50ada27906071a0a623300cd7918112020148520a0aa05454134011aa04550022b488e0695c478e0a32181894e958604789a3520ce0338c1fe7918112020148420a0aa05454134011aa0455000000000000000000000000000000000000000000000000023fe7918112020108520a0aa05454134011aa045500000000000000000000000000000000000000000000000001ffe711c11a021140520a0aa054541340154a04a8081888c0491ac07519af205c57b8812c5476410600d6d125ceda5711c11a021108520a0aa05454134014aa0442081888b8491ac07519ed20605784ae245476410600d6d125b55c1711c11a021108520a0aa05454134010aa04c2080000000000000000000000000000000000000000000000023fe711c11a021108520a0aa05454134010aa0442081888b8491ac07519ed20605784ae245476410600d6d127dc281711c112021108520a0aa05454134010aa04c208000000000000000000000000000000000000000000000001ffe711c10a021140520a0aa854541340154a04a80812f5b04d1a00e0c4b02194731208639e18a80228d6d3a783912711c10a021108520a0aa85454134014aa04420812f5b04d1a00e0c4b02194731208639e18a80228d6d3a7b9d12711c10a021108520a0aa85454134010aa04c2080000000000000000000000000000000000000000000000023fe711c10a021108520a0aa85454134010aa044208000000000000000000000000000000000000000000000001bfe711811a021148520a0aa054541340154a04a80806c83d02314ed23a204a9612bdc6440221b52b51e2c012255b2711811a021108520a0aa054541340145a04a8080000000000000000000000000000000000000000000000023fe711811a021108520a0aa05454134010aa054208"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8711c11a021140520a0aa8555413401dc200aa088791c112020140520a0aa8555413401daa01550087958112020140520a0aa85554134019aa0555008795c112020140520a0aa85554134019aa015500651d0312120148520a0aa85554136804550581088519011a021148520a0aa85554136804ea015208"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "1711c11a021148520a0aa85554134010aa05c208"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "67958112020148520a0aa85554134011aa0555008711811a021148520a0aa85554134011aa05d0088711811a021148520a0aa85554134010aa05d208"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8795c112020148520a0aa85554134011aa015500"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7711c11a021148520a0aa85554134014aa054208"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "8711811a021148520a0aa85554134014ea01520887918112021148520a0aa85554134015aa0554007711811a021148520a0aa85554134014aa055208"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "8711c11a021148520a0aa855541340154a04a808"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7711c11a021148520a0aa85554134014e0016a08"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7711c11a021148520a0aa85554134014e8014a08"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "8711811a021148520a0aa85554134014f0013a087711811a021148520a0aa855541340155a04a808"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "7711811a021148520a0aa85554134014e0017a08"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 21 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S159.C016
