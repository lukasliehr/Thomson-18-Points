import T18.Strong
import T18.StrongShape
import T18.StrongLeaf

/-! The registered upper and lower index of each active run have been
verified independently of the numerical energy comparisons. -/
namespace Thomson18.Strong
noncomputable section

/-- Only integer row prices remain. Each occurrence of the predicate
`Arithmetic` refers to the exact loaded tree and the actual inverse
permutation encoded by the queue. -/
def IntegerPrices : Prop :=
  ∀ r : Queue.Row, ∀ hr : r ∈ Queue.records, ∀ s ∈ archive,
    s.1 = r.graph → Arithmetic (integerGrid hr) s.2 Tree.full 0

theorem leafPrices_of (h : IntegerPrices) : LeafPrices :=
  fun r hr s hs he =>
    compare_of_arithmetic (archive_valid s hs) (h r hr s hs he)

theorem exclude (h : IntegerPrices) : Queue.TreeExclusions :=
  treeExclusions_of (leafPrices_of h)

theorem every_leaf (h : IntegerPrices) {s : Nat × Plan} (hs : s ∈ archive)
    {j : Nat} (hj : j < size s.2) :
    ∃ r : Queue.Row, ∃ hr : r ∈ Queue.records, r.graph = s.1 ∧
      ∃ c, Ordered.D6.Numeric (integerGrid hr) c :=
  let ⟨r,hr,he⟩ := record_of_key hs
  ⟨r,hr,he,cover_arithmetic (archive_valid s hs) (h r hr s hs he.symm)
    (Nat.zero_le j) (by simpa only [Nat.zero_add] using hj)⟩

end
end Thomson18.Strong

