import T18.OrderedStream
import T18.OrderedTinyCells
import T18.OrderedTinyXorProof
import T18.FactorTinyProof
import T18.TritBase
import T18.D5MiniVector

/-! The specialized arithmetic operations are definitionally the operations
already proved in the full graph development. Graph words are always read from
the original census block. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch
open Queue CAP.Enum
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000

theorem weight_eq : Ledger.initial = Prices.weight (Prices.columns 0) := rfl

theorem links_eq : Ledger.validPlus = Tiny.Extension.validPlus := rfl

theorem marks_eq : marked = allMarks := rfl

theorem certifiedTable {s : Parameters} (hp : Passed s) : Tiny.Certified s.bank :=
  Tiny.Extension.certifiedPlus (A := Tiny.Ordinary.bank) (B := s.bank) (links := s.links)
    Tiny.Ordinary.certified (by rw [← links_eq]; exact hp.2.1)

theorem route (hc : ∀ X, Competitive X → Cover.Constraints X) {s : Parameters}
    (hp : Passed s) (m : Method) (r : ℕ) (h : check s m r = true) :
    DomainConditions → Rejects (key s.b (ordinal m r)) := by
  cases m with
  | p0 => exact Vector.reject (b := s.b) (x := r) certP00 h
  | p1 => exact Vector.reject (b := s.b) (x := r) certP01 h
  | p2 => exact Vector.reject (b := s.b) (x := r) certP02 h
  | direct =>
    exact Vector.simple (Direct.Mini.Positive.run_sound (b := s.b) (x := r) h)
  | packed =>
    intro _ X hx hg
    have hs : Tiny.Ordinary.Xor.fast s.bank s.expanded
        (key s.b (Tiny.Ordinary.ordinal r)) (Tiny.Ordinary.fst r) (Tiny.Ordinary.snd r) = true := by
      rw [← Tiny.Ordinary.Roll.trial_eq]
      exact (Bool.and_eq_true_iff.mp h).2
    exact Tiny.sound (B := s.bank) (g := key s.b (Tiny.Ordinary.ordinal r))
      (n := Tiny.Ordinary.fst r) (m := Tiny.Ordinary.snd r) hp.1 (certifiedTable hp)
      (Tiny.Ordinary.Xor.sound hp.1 hp.2.2 hs) hx (hc X hx) hg
  | plain =>
    intro _ X hx hg
    have hs : Tiny.run s.bank (key s.b (Tiny.Ordinary.ordinal r))
        (Tiny.Ordinary.fst r) (Tiny.Ordinary.snd r) = true := by
      rw [← Tiny.Ordinary.Roll.plain_eq]
      exact (Bool.and_eq_true_iff.mp h).2
    exact Tiny.sound (B := s.bank) (g := key s.b (Tiny.Ordinary.ordinal r))
      (n := Tiny.Ordinary.fst r) (m := Tiny.Ordinary.snd r)
      hp.1 (certifiedTable hp) hs hx (hc X hx) hg

theorem selected_ok (hc : ∀ X, Competitive X → Cover.Constraints X) {u : Packet}
    (hu : Paid u) : Covers u.parameters.b (ids u.batches) := by
  intro i hi
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact route hc hu.1 a.method r ((allList_iff
    (check u.parameters a.method) a.rows).mp (hu.2 a ha) r hr)

theorem complete (hc : ∀ X, Competitive X → Cover.Constraints X)
    {u : Packet} (hu : Full u) : Complete u.parameters.b :=
  indexed (selected_ok hc hu.1) (by rw [← marks_eq]; exact hu.2)

theorem done (hc : ∀ X, Competitive X → Cover.Constraints X)
    {u : Packet} (hu : Paid u) : Done (keys u) := by
  intro g hg
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
  exact selected_ok hc hu j hj

theorem parts (hc : ∀ X, Competitive X → Cover.Constraints X)
    {us : List Packet} (hu : ∀ u ∈ us, Full u) :
    Ready (us.map (fun u => u.parameters.b)) := by
  intro b hb
  obtain ⟨u,hm,rfl⟩ := List.mem_map.mp hb
  exact complete hc (hu u hm)

theorem partials (hc : ∀ X, Competitive X → Cover.Constraints X)
    {us : List Packet} (hu : ∀ u ∈ us, Paid u) : Done (us.flatMap keys) := by
  intro g hg
  obtain ⟨u,hm,h⟩ := List.mem_flatMap.mp hg
  exact done hc (hu u hm) g h

#print axioms links_eq
#print axioms complete
#print axioms parts
#print axioms partials
end Thomson18.Whole.Factor.Permute.Vector.OrdinaryBatch

