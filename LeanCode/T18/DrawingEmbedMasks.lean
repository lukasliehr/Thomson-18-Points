import T18.DrawingEmbedCredit
import T18.DrawingEmbedProjection
import T18.DrawingEmbedDebtWalk

/-!
The projection voucher replaces all split checks for a selected vertex.
A nonvouched vertex is passed to the earlier preferred checker.
-/

noncomputable section
open CAP.Enum
open Thomson18.Queue (Vertex vertex edge)
open Thomson18.Drawing Finset
open scoped Classical
namespace Thomson18.Generation.Priority.Projection

variable {q : Graph} {n : ℕ} {p : Equiv.Perm Vertex}
variable {G H : AdjTable} {u v a b : Vertex}

/-- The row and column of the proposed outside vertex and the pivot
are fixed for every member of a split group. -/
inductive Entry where
  | skip (w : Vertex) (k : ℕ)
  | masks (cards : List Vertex)
  | link (r : Ring)

def check (q n : ℕ) (entries : List Entry) (out : List Graph) :=
  allBelow (fun i =>
    Nat.blt 0 (degree (edge q) (vertex i)) &&
    match entries[i]? with
    | none => false
    | some (.skip w k) => Group.blocked (edge q) (vertex i) w k
    | some (.masks cards) => shared (edge q) (vertex i) cards
    | some (.link r) => options false out q n (vertex i) r) n

variable {entries : List Entry} {out : List Graph}

theorem active (ok : check q n entries out = true) : Prefix n q :=
  fun i hi =>
    have h := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp ok i.val hi)).1
    have eq : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have ⟨j,hj⟩ := card_pos.mp (by simpa only [degree_eq,eq] using h :
      0 < (hood (edge q) i).card)
    ⟨j,hood_mem.mp hj⟩

theorem pivot (ok : check q n entries out = true) (m : Mesh H)
    (h : Contractible H u v a b) (best : Best false H u v)
    (hn : n < 18) (size : (support (merge H u v)).card = n)
    (e : Same (edge q) (merge H u v)) :
    ∃ (i : Vertex) (R : Ring) (x y : Vertex) (C : Vertex → Bool),
      options false out q n i R = true ∧ ActiveCut (edge q) i x y C ∧
      ∀ k, Keeps false i n (detached (edge q) n i x y C k) H := by
  have hq := active ok

  obtain ⟨p,fresh,ep⟩ := hq.rename hn e size h.merged_sym Contractible.merged_deleted
  have c := h.rename p
  have t : Thomson18.Queue.edge q = merge (pull H p) (p.symm u) (p.symm v) := by
    rw [← pull_merge]
    exact funext fun i => funext fun j => ep i j
  have hv : (p.symm v).val = n :=
    have heq : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    by rw [heq]; exact Nat.mod_eq_of_lt hn
  have hl : (p.symm u).val < n := by
    rw [← hq.positions hn size ep, p.apply_symm_apply]
    exact mem_support.mpr ⟨a,h.mark_a⟩
  have opt : ∃ R, options false out q n (p.symm u) R = true := by
    have v₁ := (Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp ok _ hl)).2
    rw [show vertex (p.symm u).val = p.symm u from Fin.ext (Nat.mod_eq_of_lt (p.symm u).isLt)] at v₁
    split at v₁
    · contradiction
    · rename_i w k he
      have bad := (Group.rename ep (p.symm u) w k).symm.trans v₁
      rw [p.apply_symm_apply] at bad
      exact (Group.excludes m h best bad).elim
    · exact (impossible m h best ep v₁).elim
    · exact ⟨_,v₁⟩
  obtain ⟨R,hr⟩ := opt
  refine ⟨p.symm u,R,p.symm a,p.symm b,(pull H p) (p.symm v),hr,?_,fun k => ?_⟩
  · rw [t]; exact c.active
  · rw [t]
    let w := (exchange (p.symm u) (p.symm v) k).trans p
    have ec (i j : Vertex) : detached (merge (pull H p) (p.symm u) (p.symm v))
        n (p.symm u) (p.symm a) (p.symm b) (pull H p (p.symm v)) k i j = H (w i) (w j) :=
      c.expand_exact hv k i j
    have hv' : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    refine ⟨⟨w,ec⟩,?_⟩
    cases k
    · exact Or.inr (transport ec (by simpa [w,exchange,← hv'] using best))
    · exact Or.inl (transport ec (by simpa [w,exchange,← hv'] using best))

theorem split (ok : check q n entries out = true) (m : Mesh H)
    (h : Contractible H u v a b) (best : Best false H u v)
    (hn : n < 18) (size : (support (merge H u v)).card = n)
    (e : Same (edge q) (merge H u v))
    (fit : ∀ K, Same K H → eligible n K = true) :
    ∃ g ∈ out, Same (edge g) H := by
  obtain ⟨i,R,u,v,C,t,c,graphs⟩ := pivot ok m h best hn size e
  have hc := (Bool.and_eq_true_iff.mp t).1
  simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨hp,_⟩,hcard⟩,adj⟩,link⟩ := hc
  let p := R.order.perm hp
  have hl : Link (edge q) i R.d p := by
    refine ⟨hcard.trans hn,fun j => ?_,(allBelow_iff _ _).mp link⟩
    change edge _ _ (R.order.fn j) = true ↔ _
    rw [eq_of_beq (Thomson18.Queue.allV_sound adj j),Nat.blt_eq]
  obtain ⟨s,r,h₁,h₂,h₃,h₄⟩ := convert_cut (R := R) hl (fun _ => rfl) c graphs
  obtain ⟨g,hg,f,hf⟩ := options_sound t h₁ h₂ h₃ (fit _ h₄.1) h₄
  obtain ⟨j,hj⟩ := h₄.1
  refine ⟨g,hg,f.symm.trans j,fun x y => ?_⟩
  simpa [Equiv.trans_apply] using
    (hf (f.symm x) (f.symm y)).symm.trans (hj (f.symm x) (f.symm y))


def Layer (n : ℕ) (src dst : List Graph) : Prop :=
  ∀ g ∈ src, ∃ (entries : List Entry) (out : List Graph),
    check g n entries out = true ∧ out ⊆ dst

theorem step {n : ℕ} {src dst : List Graph}
    (prev : Reached n src) (lo : 6 ≤ n) (hi : n < 18)
    (cert : Layer n src dst) : Reached (n+1) dst :=
  fun G m hc hs hn hw fit =>
    have ⟨u,v,a,b,c,best⟩ := choose_edge false m hc hs (by omega) hw
    have hv : v ∈ support G := mem_support.mpr ⟨_,m.rev c.edge⟩
    have size : (support (merge G u v)).card = n :=
      by rw [c.merge_support,card_erase_of_mem hv,hn];omega
    have limits : ∀ H, Same H (merge G u v) → eligible (n-1) H = true :=
      fun _ _ => by simp [eligible,Nat.beq_eq,show n-1 ≠ 17 by omega]
    have ⟨q,hq,e⟩ := prev _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
      size (c.weight hw) limits
    have ⟨entries,out,ok,sub⟩ := cert q hq
    have ⟨t,ht,f⟩ := split ok m c best hi size e fit
    ⟨t,sub ht,f⟩

def Remaining (lists : ℕ → List Graph) : Prop :=
  lists 10 = Primer.output9 ∧
    ∀ n, 10 ≤ n → n < 18 → Layer n (lists n) (lists (n+1))

theorem Remaining.final {lists : ℕ → List Graph} (h : Remaining lists) : Reached 18 (lists 18) :=
  have go : ∀ n, 10 ≤ n → n ≤ 18 → Reached n (lists n) :=
    fun n lo hi => by
      induction n,lo using Nat.le_induction with
      | base => rw [h.1]; exact ten
      | succ n hn ih =>
        exact step (ih (by omega)) (by omega) hi (h.2 n hn hi)
  go 18 (by decide) le_rfl


#print axioms Remaining.final
end Thomson18.Generation.Priority.Projection

namespace Thomson18.Deletion.Debt

theorem projection_traversal {xs : List Whole.Block} {lists : ℕ → List Graph}
    (h : Generation.Priority.Projection.Remaining lists) (walk : Walks xs (lists 18)) : Cover.Traversal xs :=
  fun T A d hs hd path env bound =>
    if cut : Cover.CutPair A.edge then Or.inr (Or.inr cut)
    else
      have hl := Generation.linked_of_no_cut hs.sphere.toRegular path cut
      have ⟨g,hg,p,read⟩ := Generation.Priority.root h.final hs hl
      have ⟨blocks,t,sub,ht⟩ := walk g hg
      have good := viable_of_possible read (possible path hs.sphere.toRegular env hd)
      have origin : Ready blocks (5-d+d) T p := by
        rw [Nat.sub_add_cancel hd]
        exact ⟨g,[],t,read,by simp [Records],by simpa [no_bypass good] using ht⟩
      have henv : A.Envelope (5-d) :=
        ⟨fun i => le_trans (env.1 i) (by omega),env.2.1,le_trans env.2.2 (by omega)⟩
      have self : Goal A (5-d) := ⟨A,0,Nat.zero_le _,.start,env⟩
      have ⟨_,_,_,rd,_,ok⟩ := Ready.descend path henv self origin
      (verdict rd env (by omega) _ (scan_here ok)).extend sub

#print axioms projection_traversal
end Thomson18.Deletion.Debt
