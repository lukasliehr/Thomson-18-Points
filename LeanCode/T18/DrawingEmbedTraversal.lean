import T18.DrawingEmbedInduction
import T18.DrawingEmbedVerdict
import T18.DrawingEmbed

/-!
# C07 reduction to Boolean tables

All inverse contractions, all link orientations, all admissible insertion
ties and all budgets are accounted for by the kernel-checked implications.
The data-dependent inputs are successive split tables, followed by five
rounds of reverse deletion over the surviving terminal seeds.
-/

noncomputable section
open CAP.Enum
open Thomson18.Queue (Vertex edge allPairs allPairs_sound)
open Thomson18.Drawing Finset
open scoped Classical

namespace Thomson18.Generation

def startOk (keys : List Graph) :=
  keys.any fun g => allPairs fun i j => edge g i j == octahedral i j

theorem start_covers {keys : List Graph} (h : startOk keys = true) : Covers 6 keys :=
  have ⟨g,hg,h₀⟩ := List.any_eq_true.mp h
  fun G e => by
    cases e with
    | start h =>
      obtain ⟨p,hp⟩ := h
      exact ⟨g,hg,p,fun i j => (eq_of_beq (allPairs_sound h₀ i j)).trans (hp i j)⟩
    | grow prev _ _ =>
      have small : ∀ n G, Built n G → 6 ≤ n := by
        intro n G h
        induction h <;> omega
      have := small _ _ prev
      omega

def keysOf (last : List Graph) : List (List Row) → List Graph
  | [] => last
  | rows :: _ => rows.map Row.g

def layersOK (last : List Graph) : ℕ → List (List Row) → Bool
  | n, [] => n == 18
  | n, rows :: rest =>
    Nat.blt n 18 && level n rows (keysOf last rest) && layersOK last (n+1) rest

theorem covers_final {n : ℕ} {layers : List (List Row)} {last : List Graph}
    (lo : 6 ≤ n) (src : Covers n (keysOf last layers)) (ok : layersOK last n layers = true) :
    Covers 18 last := by
  induction layers generalizing n with
  | nil =>
    have e : n = 18 := eq_of_beq ok
    exact e ▸ (show Covers n last from src)
  | cons rows rest ih =>
    have ⟨h,k⟩ := Bool.and_eq_true_iff.mp ok
    have ⟨lt,hl⟩ := Bool.and_eq_true_iff.mp h
    exact ih (Nat.le_succ_of_le lo) (Covers.extend (src := rows) src ⟨lo,Nat.blt_eq.mp lt⟩ hl) k

theorem carries {A T : Atlas} {n : ℕ} (path : T.Reverse A n) (i j : Vertex)
    (e : A.edge i j) : T.edge i j := by
  induction path with
  | start => exact e
  | erase s hm can r ih => exact ih (Or.inl e)

/-- Even a disconnected seed poses no gap in the finite specification.
A partition with no edges between its parts persists under deletion,
and two unused labels can be removed without destroying its witnesses. -/
theorem linked_of_no_cut {A T : Atlas} {d : ℕ} (hT : T.Regular) (path : T.Reverse A d)
    (hn : ¬ Cover.CutPair A.edge) :
    Linked (relation T) (support (relation T)) :=
  fun P hc i hi pi j hj =>
    Classical.byContradiction fun pj =>
      have hne : i ≠ j := fun e => pj (e ▸ pi)
      have sz : 1 < (((univ : Finset Label).erase i).erase j).card := by
        rw [card_erase_of_mem (show j ∈ (univ : Finset Label).erase i by simp [hne.symm]),card_erase_of_mem (mem_univ i)]
        decide
      have ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp sz
      have u1 := mem_erase.mp hu
      have v1 := mem_erase.mp hv
      have step (x y : Label) (e : A.edge x y) (px : P x) : P y :=
        have a := carries path _ _ e
        have ex := relation_edge.mpr a
        have ey : y ∈ support (relation T) := by
          exact mem_support.mpr ⟨x,relation_edge.mpr (hT.rev a)⟩
        hc x y (mem_support.mpr ⟨y,ex⟩) ey ex px
      hn ⟨u,v,i,j,P,huv,⟨(mem_erase.mp u1.2).1.symm,(mem_erase.mp v1.2).1.symm⟩,
        ⟨u1.1.symm,v1.1.symm⟩,pi,pj,fun a b _ _ => step a b⟩

theorem seed_covered {last : List Graph} (c : Covers 18 last)
    {T : Atlas} (ht : Seed T) (hl : Linked (relation T) (support (relation T))) :
    ∃ g ∈ last, ∃ p, Deletion.Reads T g p :=
  have q := connected_reduction T ht.sphere ht.triangular ht.budget ht.darts hl
  have e := q.built le_rfl (fun _ _ h => final_budget ht.budget h)
  have ⟨g,hg,p,hp⟩ := c _ e
  ⟨g,hg,p,fun i j => (iff_of_eq (congrArg (· = true) (hp i j))).trans relation_edge⟩

end Thomson18.Generation

namespace Thomson18.Deletion
open Thomson18.Generation (Covers linked_of_no_cut seed_covered Row startOk keysOf layersOK covers_final start_covers)

abbrev Forest := List (Graph × Proof)
def records (w : Forest) : List Graph := w.map Prod.fst
def forestOK (xs : List Whole.Block) (w : Forest) : Bool :=
  allList (fun t => check xs 5 t.1 [] t.2) w

theorem traversal_of_forest {xs : List Whole.Block} {w : Forest}
    (hv : Covers 18 (records w)) (hw : forestOK xs w = true) : Cover.Traversal xs :=
  fun T A d hs hd path env bound =>
    if cut : Cover.CutPair A.edge then Or.inr (Or.inr cut)
    else
      have hl := linked_of_no_cut hs.sphere.toRegular path cut
      have ⟨g,hg,p,read⟩ := seed_covered hv hs hl
      have ⟨r,hr,he⟩ := List.mem_map.mp (show g ∈ w.map Prod.fst from hg)
      have ht : check xs 5 g [] r.2 = true :=
        he ▸ (allList_iff (fun t : Graph × Proof => check xs 5 t.1 [] t.2) w).mp hw r hr
      have root : Checked xs (5-d+d) T p := by
        rw [Nat.sub_add_cancel hd]
        exact ⟨g,[],r.2,read,by simp [Records],ht⟩
      have henv : A.Envelope (5-d) :=
        ⟨fun i => le_trans (env.1 i) (by omega),env.2.1,le_trans env.2.2 (by omega)⟩
      (Checked.descend path henv root).terminal env (by omega)

def completeCheck (xs : List Whole.Block) (layers : List (List Row)) (w : Forest) : Bool :=
  startOk (keysOf (records w) layers) && layersOK (records w) 6 layers && forestOK xs w

theorem traversal_of_check {xs : List Whole.Block} {layers : List (List Row)} {w : Forest}
    (h : completeCheck xs layers w = true) : Cover.Traversal xs :=
  have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  traversal_of_forest (covers_final le_rfl (start_covers c) d) b

#print axioms traversal_of_check

end Thomson18.Deletion

