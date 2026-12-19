import T18.OrderedPilot
import T18.LeafRunner

/-! A fresh C11 proof may cover a larger discrete box on previously
verified grids. The actual order condition is unnecessary for a box
that admits this stronger exclusion. -/
noncomputable section
namespace Thomson18.Ordered.Regrid
open CAP
open Leaf (bounds)
open Leaf.Run (Job selected Range)

def rootBox (r : Nat) : Tree.Box := fun i => bounds r i

def contains (a : Stage) (c : Cut) (job : Job) (root : Nat) (p : Pair) : Bool :=
  let u := atCut a c p
  let r := rootBox root p.val
  decide (selected job p r.1 ≤ 32 * (floorD u.2 : ℤ)) &&
  decide (32 * ((floorD u.1:ℤ)+1) ≤ selected job p r.2)

private theorem leScale {x y : ℤ} (h : x ≤ y) :
    (x:ℝ)/32000000000 ≤ (y:ℝ)/32000000000 :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)

theorem intoGrid {a : Stage} {c : Cut} {job : Job} {root : Nat} {Y : Configuration}
    (hc : every (contains a c job root) = true) (hy : Admissible Y)
    (h : Exceptional a c Y) :
    Tree.Contains (D6.realGrid (selected job)) (Tree.chord Y) (rootBox root) :=
  fun p =>
    let u := atCut a c p
    let b := rootBox root p.val
    let hh := Bool.and_eq_true_iff.mp (every_sound hc p)
    have lo : selected job p b.1 ≤ 32 * (floorD u.2 : ℤ) := of_decide_eq_true hh.1
    have hi : 32 * ((floorD u.1:ℤ)+1) ≤ selected job p b.2 := of_decide_eq_true hh.2
    have ll : D6.realGrid (selected job) p b.1 ≤ gridPoint u 0 :=
      by simpa only [D6.realGrid, gridPoint, Nat.sub_zero, Nat.cast_zero,
        zero_mul, add_zero, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat]
        using leScale lo
    have hl : gridPoint u 32 ≤ D6.realGrid (selected job) p b.2 :=
      by simpa only [D6.realGrid, gridPoint, Nat.sub_self, Nat.cast_zero,
        zero_mul, zero_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat,
        Int.cast_add, Int.cast_one] using leScale hi
    ⟨ll.trans (exceptional_chord hy h p).1, (exceptional_chord hy h p).2.trans hl⟩

theorem certified {a : Stage} {c : Cut} {job : Job} {root n t : Nat}
    (hc : every (contains a c job root) = true)
    (hs : Tree.shape 96 n t (rootBox root) = true)
    (hb : Leaf.Block.audit job.pb n 96 n t root 0 = true)
    (hp : Range job n) : Excluded a c :=
  have ht : Leaf.Tables Leaf.Shared.cat job.types (selected job) :=
    fun p => Leaf.Shared.cells (slot 8 job.types p.val)
  have hL : Tree.Leaves (fun _ b => D6.Numeric (selected job) b) 96 n t (rootBox root) 0 :=
    Leaf.Block.audit_sound (P := fun _ b => D6.Numeric (selected job) b)
      (fun j hj _ he =>
        Leaf.Layout.thirty.check_sound (entries := 540)
          (cat := Leaf.Shared.cat) (types := job.types) (g := selected job)
          (pb := job.pb j) (w := job.w j) ht he (hp j hj))
      hb (fun _ => rfl)
  fun _ hy hx =>
    let ⟨_,_,hn,hd⟩ := Tree.reach hs hL (intoGrid hc hy hx)
    D6.numerical_sound hn hy hd



abbrev Key := Stage × Cut

def Verified (xs : List Key) := ∀ x ∈ xs, Excluded x.1 x.2

theorem cons {xs : List Key} {a : Stage} {c : Cut}
    (h : Excluded a c) (rest : Verified xs) : Verified ((a,c)::xs) :=
  fun x hx => (List.mem_cons.mp hx).elim
    (fun he => by rw [he]; exact h) (rest x)

def Missing (xs : List Key) : Prop :=
  (∀ j ∈ Replay.jobsA, Replay.source j ∉ xs → Replay.Numbers j) ∧
  (∀ j ∈ Replay.jobsB, ¬IsProved j → Replay.source j ∉ xs → Replay.Numbers j)

open scoped Classical

theorem reduce {xs : List Key} (hv : Verified xs) (h : Missing xs) : Exceptions :=
  have result : ∀ ss : List Stage, ∀ js : List Replay.Job, js.map Replay.source = Replay.requests ss →
      Replay.Checked js → Enum.allList valid ss = true →
      (∀ j ∈ js, ¬IsProved j → Replay.source j ∉ xs → Replay.Numbers j) →
      ∀ a ∈ ss, StageDone a :=
    fun ss js heq hvalid stages incomplete a ha c hc =>
      have hmem : (a,c) ∈ js.map Replay.source := heq.symm ▸ Replay.request_mem ha hc
      let ⟨j,hj,hac⟩ := List.mem_map.mp hmem
      have ea : j.a = a := congrArg Prod.fst hac
      have ec : j.c = c := congrArg Prod.snd hac
      have hs : valid j.a = true := ea.symm ▸ (Enum.allList_iff _ _).mp stages a ha
      have ex : Excluded j.a j.c :=
        if hx : IsProved j then covered_pilot hx else
        if hw : Replay.source j ∈ xs then hv _ hw else
        Replay.exclusion hs (hvalid _ hj) (Replay.numbers_priced (incomplete j hj hx hw))
      by simpa only [ea,ec] using ex
  ⟨result stagesA Replay.jobsA Replay.matchedA Replay.checkedA validA (fun _ hj _ => h.1 _ hj),
   result stagesB Replay.jobsB Replay.matchedB Replay.checkedB validB h.2⟩

end Thomson18.Ordered.Regrid

