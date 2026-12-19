import T18.PermBank
import T18.PermSound
import T18.PermTrialP00
import T18.PermTrialP01
import T18.PermTrialP02
import T18.D5Small
import T18.SweepProof

/-! The two whole blocks and the three graph-dependent permutations
extend the earlier shared-witness ledger. New families enter by append. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute
open Queue FamilyGroup
open scoped Classical
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

def Done (xs : List ℕ) := ∀ g ∈ xs, Closes g

theorem concat {xs ys : List ℕ} (p : Done xs) (q : Done ys) : Done (xs ++ ys) :=
  by
    intro g hg X hx hd he
    rcases List.mem_append.mp hg with hl | hr
    · exact p g hl hx hd he
    · exact q g hr hx hd he

theorem ofStaged {xs : List ℕ} (p : ∀ g ∈ xs, Staged g) : Done xs :=
  fun g hg _ hx hd he => (p g hg).sound hx hd he

theorem bank_sound {w : ℕ} {B : ℕ → ℕ}
    (hw : FamilyArithmetic.Kron.encoded w (FamilyArithmetic.Kron.expand w) = true)
    (hb : valid B w = true) : TablePrices w B :=
  fun _ hc i j hij => rows hw hb hc i j hij

def switched := keys P00.block P00.xs ++ (keys P01.block P01.xs ++ keys P02.block P02.xs)

theorem trials : Done switched :=
  concat (all P00.encoded (bank_sound P00.encoded P00.priced) P00.matched P00.accepted)
    (concat (all P01.encoded (bank_sound P01.encoded P01.priced) P01.matched P01.accepted)
      (all P02.encoded (bank_sound P02.encoded P02.priced) P02.matched P02.accepted))

def grouped :=
  FamilyCheck.keys ++ (Pilot.keys ++
    (KronBatch.Extension.keys ++ (KronBatch.Cohort.keys ++ KronBatch.Sweep.keys)))

theorem groups : Done grouped :=
  concat (ofStaged Families.group)
    (concat (ofStaged fun _ => Families.More.groups)
      (concat (ofStaged fun _ => KronBatch.Extension.covered)
        (concat (ofStaged fun _ => KronBatch.Cohort.covered)
          (ofStaged fun _ => KronBatch.Sweep.covered))))

def Remaining (bs : List Block) (xs : List ℕ) : Prop :=
  ∀ b ∈ census, b ∉ blocks0 → b ∉ bs → ∀ i, i < b.n → tag b i = 10 →
    key b i ∉ Tiny.pilot → key b i ∉ xs → Staged (key b i)

theorem discharge {bs : List Block} {xs : List ℕ} (records : Direct.CheckedAll bs)
    (known : Done xs) (h : Remaining bs xs)
    (hc : ∀ X, Competitive X → Cover.Constraints X) : FactorChecks census 5 := by
  have hd : DomainConditions := fun X hx =>
    let c := hc X hx
    c.separated.geometric hx.1 c.mixed hx.2.2
  intro b hb i hi ht
  by_cases h0 : b ∈ blocks0
  · exact Zonal.Lanes.Batch.block0_routes hd b h0 i hi ht
  intro X hx hg
  by_cases hf : key b i ∈ Tiny.pilot
  · exact Tiny.exclude hf hx (hc X hx) hg
  apply hx.2.2.not_gt
  by_cases hk : key b i ∈ xs
  · exact known _ hk hx.1 (hd X hx) hg
  by_cases hr : b ∈ bs
  · exact (records b hr i hi ht).sound hx.1 (hd X hx) hg
  exact (h b hb h0 hr i hi ht hf hk).sound hx.1 (hd X hx) hg

def ledger := grouped ++ switched
theorem ready : Done ledger := concat groups trials
abbrev Outstanding := Remaining Direct.Small.blocks ledger

theorem five (h : Outstanding) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge Direct.Small.checked ready h hc

#print axioms trials
#print axioms ready
#print axioms five
end Thomson18.Whole.Factor.Permute
