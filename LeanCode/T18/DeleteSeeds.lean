import T18.DeleteBatch

/-!
The row comments give zero-based positions in work/bounds/data/tri18.bin.
The first half uses examples requiring the ordinary high-degree bound
and an opposite comparison. The second half also needs the aggregate
budget bound to eliminate the remaining first moves.
-/

noncomputable section
open Thomson18.Drawing
open Thomson18.Queue (edge Vertex)
open CAP.Enum
namespace Thomson18.Deletion.Trail.Pilot

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option profiler.threshold 25

def ticket (i j u v : Vertex) : Ticket := ⟨(i,j),(u,v)⟩

def rows : List Row := [
  -- Record 245237
  ⟨37761001571187004280607772817570424979069097008,15,[ticket 8 3 6 16,ticket 13 2 0 4,ticket 15 8 10 16]⟩,
  -- Record 146777
  ⟨23310118682544515041105269855027000416027088256,3,[ticket 4 3 6 13,ticket 5 3 7 13,ticket 6 3 4 8,ticket 7 3 5 17,ticket 8 3 6 10,ticket 10 3 8 12,ticket 12 3 10 17,ticket 17 3 7 12]⟩,
  -- Record 123971
  ⟨26343371200947342196151820998990372018784830920,2,[ticket 10 3 8 16,ticket 16 3 5 10,ticket 16 10 3 12]⟩,
  -- Record 44162
  ⟨37760998827498161386799195298772802134972827592,16,[ticket 14 0 2 11,ticket 15 0 2 12,ticket 17 16 9 10]⟩,
  -- Record 338825
  ⟨26343365756261857311426138681482022466119276336,13,[ticket 13 2 0 4,ticket 13 4 1 2,ticket 13 5 1 7,ticket 13 7 5 9,ticket 13 11 0 9]⟩,
  -- Record 269237
  ⟨26075321231349959509542052501711271863494484032,16,[ticket 14 10 13 15,ticket 16 10 8 12]⟩,
  -- Record 184978
  ⟨37582595588253227068572495161101520731749352736,3,[ticket 3 1 4 5,ticket 6 3 4 16,ticket 9 3 7 11,ticket 11 3 9 12,ticket 12 3 11 16,ticket 16 3 6 12]⟩,
  -- Record 127004
  ⟨37760998827499459777307206950755273873878420168,16,[ticket 16 3 5 6,ticket 16 5 3 7,ticket 16 6 3 8,ticket 16 8 6 17,ticket 16 11 9 12,ticket 17 16 8 12]⟩,
  -- Record 104572
  ⟨28935484380965348364075811372761831820304090392,14,[ticket 11 3 0 16,ticket 14 2 5 12,ticket 14 4 1 6,ticket 14 5 1 2,ticket 14 6 4 8,ticket 14 12 2 10]⟩,
  -- Record 39736
  ⟨26175764419203839459180399445593400044440299536,3,[ticket 3 1 4 5,ticket 5 3 1 7,ticket 6 3 4 16,ticket 11 3 9 13,ticket 13 3 11 16,ticket 16 3 6 13]⟩,
  -- Record 334224
  ⟨26253991251970235483052264843782530348492019008,16,[ticket 16 1 3 4,ticket 16 3 1 9,ticket 16 4 1 6,ticket 16 6 4 8,ticket 16 9 3 11,ticket 16 11 9 14,ticket 16 14 10 11]⟩,
  -- Record 322857
  ⟨26075590735066015049937026650246062696906780704,15,[ticket 6 2 12 17,ticket 15 6 4 8,ticket 15 13 10 11]⟩,
  -- Record 310224
  ⟨26343365756261857312044979917068005428306122576,14,[ticket 14 0 2 11,ticket 14 2 0 4,ticket 14 4 1 2,ticket 14 5 1 7,ticket 14 7 5 9,ticket 14 11 0 9]⟩,
  -- Record 46773
  ⟨37761001549757421273015303937405991103403987976,16,[ticket 14 2 0 1,ticket 16 3 6 17]⟩,
  -- Record 402642
  ⟨26253991273238044567388800686778331065196324864,3,[ticket 14 2 4 16,ticket 14 12 7 16,ticket 15 2 0 13,ticket 15 12 0 9]⟩,
  -- Record 373667
  ⟨26175590237750105701152756930713932721276654600,16,[ticket 16 3 4 17,ticket 16 8 6 10,ticket 16 9 11 17,ticket 16 10 8 11]⟩,
  -- Record 261826
  ⟨37593577180964652935604890743729981302978382752,2,[ticket 11 2 0 9,ticket 13 2 0 1,ticket 14 11 15 17]⟩,
  -- Record 196815
  ⟨25713200945784474404344975237051906290070410496,2,[ticket 11 2 0 9,ticket 14 2 6 7]⟩,
  -- Record 392867
  ⟨23315691147083510252598473512293521738624491392,5,[ticket 16 5 2 15,ticket 17 5 7 12,ticket 17 8 3 10]⟩,
  -- Record 216588
  ⟨34884551167466700124963898545403800532090442248,2,[ticket 10 3 8 17,ticket 14 2 1 9,ticket 16 10 12 17]⟩,
  -- Record 194180
  ⟨26075585333084738412623780198365098312969917488,2,[ticket 16 3 1 12,ticket 16 4 1 6,ticket 17 2 9 15]⟩,
  -- Record 406845
  ⟨37593748683693289040311826905529232944968771608,15,[ticket 5 2 1 7,ticket 10 2 0 14,ticket 15 5 7 16,ticket 15 10 8 11]⟩,
  -- Record 313058
  ⟨37761350020251548794668182645340771404138678088,3,[ticket 9 3 7 16,ticket 11 2 0 15,ticket 11 9 14 17,ticket 12 2 0 6]⟩,
  -- Record 234817
  ⟨37666046457184728209187748126354177772652680192,3,[ticket 2 1 4 15,ticket 3 1 16 17,ticket 11 2 0 15,ticket 11 3 9 12]⟩,
  -- Record 204003
  ⟨37677550723362514071577604892733300640105650056,2,[ticket 2 0 13 14,ticket 2 1 4 5,ticket 10 0 12 13,ticket 17 10 12 16]⟩,
  -- Record 319824
  ⟨37761347276808042244335355913215655755788593856,2,[ticket 6 2 4 12,ticket 15 6 8 16]⟩,
  -- Record 212186
  ⟨26164959773407262785314835032258156577841840000,17,[ticket 17 6 3 8,ticket 17 11 9 12]⟩,
  -- Record 210220
  ⟨37761349998985199094613998502394201390893239176,11,[ticket 11 2 0 15,ticket 11 3 9 16]⟩,
  -- Record 97782
  ⟨28935484380965348363921068884784852776651893256,15,[ticket 3 0 11 12,ticket 10 3 8 12,ticket 14 0 2 12,ticket 14 10 12 16,ticket 15 3 6 11]⟩,
  -- Record 97384
  ⟨31856882001972859995462247970701465619440609952,3,[ticket 3 0 11 12,ticket 15 3 1 11]⟩,
  -- Record 65376
  ⟨26164611388065668245774463876772964353483748392,15,[ticket 6 3 4 8,ticket 15 3 5 10,ticket 15 11 9 13]⟩,
  -- Record 60552
  ⟨26343365777529830080057852937322755346518770640,15,[ticket 11 2 0 16,ticket 15 11 9 17]⟩
]

def roots : List Graph := rows.map Row.g

theorem distinct : roots.length = 32 ∧ roots.Nodup := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem certified : checked rows = true := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem prior : allList (fun g => Generation.eligible 17 (edge g) && Debt.viable g 5) roots = true :=
  by decide +kernel

theorem missing_tickets : Row.exclude ⟨37761001571187004280607772817570424979069097008,15,[]⟩ = false := by decide +kernel

theorem no_target {g : Graph} (hg : g ∈ roots) {T : Atlas} {p : Equiv.Perm Vertex}
    (h : Reads T g p) : ¬ Debt.Goal T 5 :=
  excluded certified hg h

theorem family (xs : List Whole.Block) : Walks xs roots := walks certified

#print axioms distinct
#print axioms prior
#print axioms no_target
#print axioms family
end Thomson18.Deletion.Trail.Pilot
