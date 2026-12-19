import T18.VectorFirst
import T18.D5Small
import T18.SweepProof

/-! Complete tag coverage by a mixture of small direct records and
relabelled class-price records. A missing index cannot be covered by
duplicating any of the other graph indices. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector
open CAP CAP.Enum Queue FamilyGroup
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 28000

def Covers (b : Block) (ids : List ℕ) : Prop :=
  ∀ i ∈ ids, DomainConditions → Rejects (key b i)

def allMarks (b : Block) (ids : List ℕ) : Bool :=
  let O := ones 12 b.n
  Nat.beq ((Direct.flags b ||| FactorReplay.markers ids) &&& O) O

def Complete (b : Block) : Prop :=
  ∀ i, i < b.n → tag b i = 10 → DomainConditions → Rejects (key b i)

theorem indexed {b : Block} {ids : List ℕ} (ok : Covers b ids)
    (h : allMarks b ids = true) : Complete b := by
  intro i hi ht
  have hm : (ones 12 b.n).testBit (12*i) = true :=
    let he : slot 12 (ones 12 b.n) i = 1 := by
      simpa using FactorReplay.ones_slot b.n 1 i (by decide) hi
    by simpa only [he,zero_add,Nat.testBit_one_zero] using
      (FactorReplay.bit_slot (ones 12 b.n) i 0 (by decide)).symm
  have hh : ((Direct.flags b ||| FactorReplay.markers ids) &&& ones 12 b.n) =
      ones 12 b.n := Nat.beq_eq.mp h
  apply ok i
  exact FactorReplay.marked i _ (by
    simpa only [Nat.testBit_or,Nat.testBit_and,Direct.flag_false b i hi ht,hm,
      Bool.false_or,Bool.and_true] using congrArg (fun n => Nat.testBit n (12*i)) hh)

theorem simple {g : ℕ} (h : Staged g) : DomainConditions → Rejects g :=
  fun dom X hx hg => hx.2.2.not_gt (h.sound hx.1 (dom X hx) hg)

theorem direct {b : Block} {xs : List ℕ} (h : Direct.Valid b xs) :
    Covers b (xs.map Direct.pos) :=
  fun _ hi => simple (Direct.from_slot h hi)

theorem fast {b : Block} {xs : List ℕ} (h : Done (tickets b xs)) :
    Covers b (xs.map position) := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  exact h _ (List.mem_map_of_mem hx)

theorem collect {b : Block} {xs ys : List ℕ} (l : Covers b xs) (r : Covers b ys) :
    Covers b (xs ++ ys) :=
  fun i hi => (List.mem_append.mp hi).elim (l i) (r i)

def Ready (bs : List Block) : Prop := ∀ b ∈ bs, Complete b

theorem chunk {b : Block} (h : Complete b) : Ready [b] := by
  intro c hc
  rw [List.mem_singleton.mp hc]
  exact h

theorem join {bs cs : List Block} (l : Ready bs) (r : Ready cs) :
    Ready (bs ++ cs) :=
  fun b hb => (List.mem_append.mp hb).elim (l b) (r b)

theorem original : Ready Direct.Small.blocks :=
  fun b hb i hi ht => simple (Direct.Small.checked b hb i hi ht)

theorem of_staged {xs : List ℕ} (p : ∀ g ∈ xs, Staged g) : Done xs :=
  fun g hg => simple (p g hg)

def grouped :=
  FamilyCheck.keys ++ (Pilot.keys ++
    (KronBatch.Extension.keys ++ (KronBatch.Cohort.keys ++ KronBatch.Sweep.keys)))

theorem groups : Done grouped :=
  together (of_staged Families.group)
    (together (of_staged fun _ => Families.More.groups)
      (together (of_staged fun _ => KronBatch.Extension.covered)
        (together (of_staged fun _ => KronBatch.Cohort.covered)
          (of_staged fun _ => KronBatch.Sweep.covered))))

def Remaining (bs : List Block) (xs : List ℕ) : Prop :=
  ∀ b ∈ census, b ∉ blocks0 → b ∉ bs → ∀ i, i < b.n → tag b i = 10 →
    key b i ∉ Tiny.pilot → key b i ∉ xs → Staged (key b i)

theorem discharge {bs : List Block} {xs : List ℕ} (known : Ready bs)
    (byKey : Done xs) (h : Remaining bs xs)
    (hc : ∀ X, Competitive X → Cover.Constraints X) : FactorChecks census 5 := by
  have hd : DomainConditions := fun X hx =>
    let c := hc X hx
    c.separated.geometric hx.1 c.mixed hx.2.2
  intro b hb i hi ht
  by_cases h0 : b ∈ blocks0
  · exact Zonal.Lanes.Batch.block0_routes hd b h0 i hi ht
  by_cases hr : b ∈ bs
  · exact known b hr i hi ht hd
  by_cases hk : key b i ∈ xs
  · exact byKey _ hk hd
  by_cases hf : key b i ∈ Tiny.pilot
  · exact fun X hx hg => Tiny.exclude hf hx (hc X hx) hg
  exact simple (h b hb h0 hr i hi ht hf hk) hd

def initialKeys := grouped ++ initial
theorem initialDone : Done initialKeys := together groups first
abbrev Outstanding := Remaining Direct.Small.blocks initialKeys
theorem five (h : Outstanding) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge original initialDone h hc

#print axioms indexed
#print axioms initialDone
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector
