import T18.DrawingEmbedBatches

/-!
A necessary condition for *any* target below a partially erased seed.
A vertex with excess δ must lose δ incident edges. A neighbour currently
of degree five can absorb only one deletion, which consumes a place in
the terminal budget of six degree-four vertices.
-/
noncomputable section
open Finset Thomson18.Drawing
open scoped Classical
namespace Thomson18.Deletion.Debt

def removed (T A : Atlas) (i : Label) := T.nbr i \ A.nbr i
def excess (T : Atlas) (i : Label) := T.degree i - 6
def fours (T : Atlas) := (univ.filter fun i => T.degree i = 4).card
def common (T : Atlas) (i j : Label) := (T.nbr i ∩ T.nbr j).card
def usable (T : Atlas) (i : Label) (k : ℕ) :=
  (T.nbr i).filter fun j => k ≤ T.degree j ∧ 2 ≤ common T i j
def demand (T : Atlas) (i : Label) := excess T i - (usable T i 6).card
def doubleCap (T : Atlas) (i : Label) := min (excess T i) (usable T i 7).card

variable {T A : Atlas} {n : ℕ} {i j : Label}

theorem regular_below (h : T.Reverse A n) (ht : T.Regular) : A.Regular := by
  cases h with
  | start => exact ht
  | erase c _ _ _ => exact c.reg

theorem contained (h : T.Reverse A n) (i : Label) : A.nbr i ⊆ T.nbr i :=
  fun _ hj => Atlas.mem_nbr.mpr (Generation.carries h _ _ (Atlas.mem_nbr.mp hj))

theorem degree_diff (h : T.Reverse A n) (i : Label) :
    (removed T A i).card + A.degree i = T.degree i :=
  card_sdiff_add_card_eq_card (contained h i)

theorem sum_diff (h : T.Reverse A n) : (∑ i, (removed T A i).card) = 2*n :=
  have ht := sum_congr (s₁ := univ) rfl (fun i _ => degree_diff h i)
  by
    rw [sum_add_distrib,h.degree_sum] at ht
    omega

theorem symm (h : T.Reverse A n) (ht : T.Regular) :
    j ∈ removed T A i ↔ i ∈ removed T A j :=
  have ha := regular_below h ht
  by
    simp only [removed,mem_sdiff,Atlas.mem_nbr]
    exact and_congr ⟨ht.rev,ht.rev⟩ (not_congr ⟨ha.rev,ha.rev⟩)

theorem retained_common (h : T.Reverse A n) (ij : j ∈ removed T A i) : 2 ≤ common T i j := by
  induction h with
  | start => simp [removed] at ij
  | @erase A x u y v n c _ can h ih =>
    obtain ⟨a,b⟩ := mem_sdiff.mp ij
    by_cases q : j ∈ (A.split x u y v).nbr i
    · have eq : (i = x ∧ j = y) ∨ (i = y ∧ j = x) :=
        Or.resolve_left (Atlas.mem_nbr.mp q) (fun e => b (Atlas.mem_nbr.mpr e))
      have neighbors : 2 ≤ common (A.split x u y v) i j := by
        have uv := (c.old.dist c.reg).2.2.2.2.1
        have e := can.2.2.2.1
        rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · simp [common,e,uv]
        · rw [common,inter_comm,e]; simp [uv]
      exact neighbors.trans <| card_le_card (inter_subset_inter (contained h i) (contained h j))
    · exact ih (mem_sdiff.mpr ⟨a,q⟩)

theorem removable_degree (h : T.Reverse A n) (ht : T.Regular) (ij : j ∈ removed T A i) :
    5 ≤ T.degree j :=
  have hj := (symm h ht).mp ij
  have hd : 4 ≤ A.degree j := (regular_below h ht).degree j
  have hp := card_pos.mpr (show (removed T A j).Nonempty from ⟨i,hj⟩)
  have he := degree_diff h j
  by omega

theorem transpose_count (h : T.Reverse A n) (ht : T.Regular) (P : Label → Prop) [DecidablePred P] :
    (∑ i, ((removed T A i).filter P).card) =
      ∑ j, if P j then (removed T A j).card else 0 :=
  have eval (s : Finset Label) : s.card = ∑ j, if j ∈ s then 1 else 0 := by simp
  calc
    _ = ∑ i, ∑ j, if j ∈ (removed T A i).filter P then 1 else 0 :=
      sum_congr rfl fun _ _ => eval _
    _ = ∑ j, ∑ i, if j ∈ (removed T A i).filter P then 1 else 0 := sum_comm
    _ = _ := sum_congr rfl fun j _ => by
      by_cases pj : P j
      · simp only [mem_filter,pj,and_true,↓reduceIte]
        exact (sum_congr rfl (fun i _ => if_congr (symm h ht) rfl rfl)).trans (eval _).symm
      · simp [pj]

theorem enough (h : T.Reverse A n) (env : A.Envelope 0) (i : Label) :
    excess T i ≤ (removed T A i).card :=
  have hi := degree_diff h i
  have hu := env.1 i
  by unfold excess; omega

theorem enough_usable (h : T.Reverse A n) (ht : T.Regular) (env : A.Envelope 0) (i : Label) :
    excess T i ≤ (usable T i 5).card :=
  (enough h env i).trans <| card_le_card <| fun _ e =>
    mem_filter.mpr ⟨(mem_sdiff.mp e).1,removable_degree h ht e,retained_common h e⟩

theorem split_budget (h : T.Reverse A n) (env : A.Envelope 0)
    {k : ℕ} (i : Label) :
    excess T i ≤ ((removed T A i).filter fun j => T.degree j < k).card +
      (usable T i k).card :=
  have sub : removed T A i ⊆ ((removed T A i).filter fun j => T.degree j < k) ∪ usable T i k :=
    fun j e => if hj : T.degree j < k then mem_union_left _ (mem_filter.mpr ⟨e,hj⟩)
      else mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp e).1,le_of_not_gt hj,retained_common h e⟩)
  (enough h env i).trans ((card_le_card sub).trans (card_union_le _ _))

set_option maxHeartbeats 350000 in
theorem weak_budget (h : T.Reverse A n) (ht : T.Regular) (env : A.Envelope 0) :
    (∑ i, demand T i) + fours T ≤ 6 :=
  have first : (∑ i, demand T i) ≤
      ∑ j, if T.degree j < 6 then (removed T A j).card else 0 :=
    (sum_le_sum (s := univ) (fun i _ => show demand T i ≤
      ((removed T A i).filter fun j => T.degree j < 6).card from
        Nat.sub_le_iff_le_add.mpr (split_budget (k := 6) h env i))).trans_eq
          (transpose_count h ht (fun j => T.degree j < 6))
  have step (i) :
      (if T.degree i < 6 then (removed T A i).card else 0) +
        (if T.degree i = 4 then 1 else 0) ≤ (if A.degree i = 4 then 1 else 0) :=
    have lo : 4 ≤ A.degree i := (regular_below h ht).degree i
    have eq := degree_diff h i
    by split_ifs <;> omega
  have total : (∑ i, if T.degree i < 6 then (removed T A i).card else 0) +
      fours T ≤ fours A :=
    by simpa only [sum_add_distrib,sum_boole,Nat.cast_id,fours] using
      sum_le_sum (s := univ) (fun i _ => step i)
  (Nat.add_le_add_right first _).trans (total.trans env.2.1)

set_option maxHeartbeats 350000 in
theorem high_budget (h : T.Reverse A n) (ht : T.Regular) (env : A.Envelope 0) :
    2*T.surplus ≤ 2*n + ∑ i, doubleCap T i :=
  let ext (i : Label) := ((removed T A i).filter fun j => T.degree j < 7).card
  let starts (i : Label) := if T.degree i < 7 then 0 else (removed T A i).card
  have eq : (∑ i, (starts i + ext i)) = 2*n := by
    rw [sum_add_distrib,show (∑ i, ext i) =
        ∑ j, if T.degree j < 7 then (removed T A j).card else 0 from
      transpose_count h ht (fun j => T.degree j < 7),← sum_add_distrib]
    exact (sum_congr rfl (fun i _ => show starts i +
        (if T.degree i < 7 then (removed T A i).card else 0) = (removed T A i).card by
      unfold starts;split <;> simp)).trans (sum_diff h)
  have bound (i) : 2*excess T i ≤ (starts i + ext i) + doubleCap T i :=
    have a := enough h env i
    have b : excess T i ≤ ext i + (usable T i 7).card := split_budget (k := 7) h env i
    by
      unfold starts doubleCap
      split
      · unfold excess;omega
      · omega
  have total := sum_le_sum (s := univ) (fun i _ => bound i)
  by
    rw [sum_add_distrib,eq,← mul_sum] at total
    exact total

/-- The screen is independent of the particular diagonal score. -/
structure Possible (T : Atlas) (d : ℕ) : Prop where
  individual : ∀ i, T.degree i ≤ 6 + d
  incident : ∀ i, excess T i ≤ (usable T i 5).card
  weak : (∑ i, demand T i) + fours T ≤ 6
  paired : 2*T.surplus ≤ 2*d + ∑ i, doubleCap T i

theorem possible (h : T.Reverse A n) (ht : T.Regular) (env : A.Envelope 0)
    {d : ℕ} (hd : n ≤ d) : Possible T d :=
  have e : T.Envelope (0+n) := h.bounds 0 env
  ⟨fun i => le_trans (e.1 i) (by omega),enough_usable h ht env,
    weak_budget h ht env, le_trans (high_budget h ht env) (by omega)⟩

theorem no_target (ht : T.Regular) {d : ℕ} (dead : ¬Possible T d) (hn : n ≤ d)
    (h : T.Reverse A n) : ¬A.Envelope 0 :=
  fun env => dead (possible h ht env hn)

#print axioms no_target
end Thomson18.Deletion.Debt
