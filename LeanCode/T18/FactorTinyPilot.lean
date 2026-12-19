import T18.FactorTinyProof
import T18.FactorTinyCells

noncomputable section
namespace Thomson18.Tiny.Sample
open CAP FactorFast Whole
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem reject0 {X : Configuration} (hx : Queue.Competitive X)
    (hs : Cover.Constraints X) (hg : Queue.Realizes X g0) : False :=
  sound positive all_cells pass0 hx hs hg

theorem reject1 {X : Configuration} (hx : Queue.Competitive X)
    (hs : Cover.Constraints X) (hg : Queue.Realizes X g1) : False :=
  sound positive all_cells pass1 hx hs hg

theorem reject2 {X : Configuration} (hx : Queue.Competitive X)
    (hs : Cover.Constraints X) (hg : Queue.Realizes X g2) : False :=
  sound positive all_cells pass2 hx hs hg

theorem reject3 {X : Configuration} (hx : Queue.Competitive X)
    (hs : Cover.Constraints X) (hg : Queue.Realizes X g3) : False :=
  sound positive all_cells pass3 hx hs hg

theorem reject4 {X : Configuration} (hx : Queue.Competitive X)
    (hs : Cover.Constraints X) (hg : Queue.Realizes X g4) : False :=
  sound positive all_cells pass4 hx hs hg

theorem reject5 {X : Configuration} (hx : Queue.Competitive X)
    (hs : Cover.Constraints X) (hg : Queue.Realizes X g5) : False :=
  sound positive all_cells pass5 hx hs hg

theorem reject6 {X : Configuration} (hx : Queue.Competitive X)
    (hs : Cover.Constraints X) (hg : Queue.Realizes X g6) : False :=
  sound positive all_cells pass6 hx hs hg

theorem reject7 {X : Configuration} (hx : Queue.Competitive X)
    (hs : Cover.Constraints X) (hg : Queue.Realizes X g7) : False :=
  sound positive all_cells pass7 hx hs hg

theorem excludes (g : ℕ) (h : g ∈ [g0, g1, g2, g3, g4, g5, g6, g7])
    {X : Configuration} (hx : Queue.Competitive X) (hs : Cover.Constraints X)
    (hg : Queue.Realizes X g) : False := by
  simp only [List.mem_cons,List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject0 hx hs hg
  · exact reject1 hx hs hg
  · exact reject2 hx hs hg
  · exact reject3 hx hs hg
  · exact reject4 hx hs hg
  · exact reject5 hx hs hg
  · exact reject6 hx hs hg
  · exact reject7 hx hs hg
#print axioms excludes
end Thomson18.Tiny.Sample
