import T18.DeleteNested

/-!
One paired comparison on record 209997, the median of the 181
sampled seeds with no first move after just the opposite test that
also survive the old capacity screen. The order is by number of
tickets, old replies, decreasing original trial count, then index.
-/

noncomputable section
open Thomson18.Queue (Vertex)
open Thomson18.Drawing
namespace Thomson18.Deletion.Trail.Paired

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option profiler.threshold 1

def seed : Graph := 37772497649242452130484176383947940040248680328
def reply (x y u v : Vertex) (g : Graph) : Candidate × Proof :=
  (⟨(x,y),(u,v),g⟩,.node .excess [])

def original : Proof := .node (.high 2)
  [reply 2 0 11 13 14936534565947094033551600872756017858124734344,
    reply 5 2 1 15 37761347276643186818913408524811615859495690120,
    reply 5 3 1 16 37766922462942819474698792454379777949872185224,
    reply 6 2 4 13 37772149200098725089497589888349929909600149384,
    reply 6 3 4 16 37772323424670588609990883136148934974924414856,
    reply 8 6 13 16 37772497646583996138914344638140325919687991176,
    reply 10 0 12 13 37772497649241154056269542677040807416166375304,
    reply 10 8 13 17 37772497649242447059881775471030334053435858824,
    reply 11 0 2 12 37772497649242450862833576155718538543545474952,
    reply 11 2 0 15 37772497649242451813571526326890589666072878984,
    reply 13 0 2 10 37772497649242452130484025268220488211601842056,
    reply 13 2 0 6 37772497649242452130484138605016077083086970760,
    reply 13 6 2 8 37772497649242452130484174022764698605426073480,
    reply 13 8 6 10 37772497649242452130484175793652129681543028616,
    reply 13 10 0 8 37772497649242452130484176236373987450572267400,
    reply 14 5 7 15 37772497649242452130484176383371479287945256840,
    reply 14 11 9 15 37772497649242452130484176383938932840993939336,
    reply 16 3 5 6 37772497649242452130484176383947940035953713032,
    reply 16 5 3 17 37772497649242452130484176383947940039174938504,
    reply 16 6 3 8 37772497649242452130484176383947940039711809416,
    reply 16 8 6 17 37772497649242452130484176383947940040114462600,
    reply 17 5 7 16 37772497649242452130484176383947940040248663944,
    reply 17 8 10 16 37772497649242452130484176383947940040248678280,
    reply 17 10 8 12 37772497649242452130484176383947940040248679816,
    reply 17 11 9 12 37772497649242452130484176383947940040248680072,
    reply 17 16 5 8 37772497649242452130484176383947940040248680320]

def reduced : Row := ⟨seed,2,
  [Pilot.ticket 5 2 1 15,
    Pilot.ticket 11 2 0 15,
    Pilot.ticket 17 5 7 16,
    Pilot.ticket 17 11 9 12]⟩

set_option profiler true in
#count_heartbeats in
theorem original_ok : Debt.scan [] 5 seed [] original = true := by decide +kernel

set_option profiler true in
#count_heartbeats in
theorem reduced_ok : reduced.exclude = true := by decide +kernel

theorem no_target {T : Atlas} {p : Equiv.Perm Vertex} (h : Reads T seed p) :
    ¬ Debt.Goal T 5 := Row.no_target reduced_ok h

def roots := (Pilot.roots ++ [Nested.seed]) ++ [seed]

theorem distinct : roots.length = 34 ∧ roots.Nodup := by decide +kernel

theorem assembled (xs : List Whole.Block) : Walks xs roots :=
  have one : Walks xs [seed] :=
    fun g hg =>
      have eq := List.mem_singleton.mp hg
      have small : scan [] 5 (grade 11 11) seed [] reduced.tree = true := Row.walk reduced_ok
      ⟨[],reduced.tree,by simp,Bool.or_eq_true_iff.mpr (.inr (eq.symm ▸ small))⟩
  (Nested.together xs).append one

#print axioms original_ok
#print axioms no_target
#print axioms distinct
#print axioms assembled
end Thomson18.Deletion.Trail.Paired
