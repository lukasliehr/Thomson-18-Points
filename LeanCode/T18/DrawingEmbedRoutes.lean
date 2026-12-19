import T18.DrawingEmbedGuard

/-!
# A07 and C07 using preferred contractions

The initial verified ten-site prefix remains usable. From size ten on,
a cover is needed only for meshes that can occur in contraction induction.
Each such mesh is recovered by at least one split with neither orientation
of the preferred spoke lost. The final target and reverse-walk statements
are unchanged.
-/
noncomputable section
open Thomson18.Queue (edge)
open Thomson18.Drawing Finset
open scoped Classical
namespace Thomson18.Generation.Priority

def Reached (n : ℕ) (src : List Graph) : Prop :=
  ∀ G : AdjTable, Mesh G → Linked G (support G) → Separates G →
    (support G).card = n →
    (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
    (∀ H, Same H G → eligible (n-1) H = true) → ∃ g ∈ src, Same (edge g) G

theorem ten : Reached 10 Primer.output9 :=
  fun G m hc hs hn hw _ =>
    have stack := reduce_mesh 4 G m hc hs hn hw
    Primer.coversTen G (stack.built (by decide) (fun h => by omega))

def Layer (high : Bool) (n : ℕ) (src dst : List Graph) : Prop :=
  ∀ g ∈ src, ∃ (rows : List Row) (out : List Graph),
    g ∈ rows.map Row.g ∧ checked high n rows out = true ∧ out ⊆ dst

theorem Reached.step {n : ℕ} {src dst : List Graph} {high : Bool}
    (prev : Reached n src) (lo : 6 ≤ n) (hi : n < 18)
    (cert : Layer high n src dst) : Reached (n+1) dst :=
  fun G m hc hs hn hw fit =>
    have ⟨u,v,a,b,c,best⟩ := choose_edge high m hc hs (by omega) hw
    have hv : v ∈ support G := mem_support.mpr ⟨_,m.rev c.edge⟩
    have size : (support (merge G u v)).card = n :=
      by rw [c.merge_support,card_erase_of_mem hv,hn];omega
    have limits : ∀ H, Same H (merge G u v) → eligible (n-1) H = true :=
      fun _ _ => by simp [eligible,Nat.beq_eq,show n-1 ≠ 17 by omega]
    have ⟨q,hq,e⟩ := prev _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
      size (c.weight hw) limits
    have ⟨rows,out,mem,ok,sub⟩ := cert q hq
    have sp := inverse c best hi size e (prefix_of_level ok mem)
    have ⟨t,ht,f⟩ := split_sound hi ok mem sp fit
    ⟨t,sub ht,f⟩

def Remaining (lists : ℕ → List Graph) : Prop :=
  lists 10 = Primer.output9 ∧
    ∀ n, 10 ≤ n → n < 18 → ∃ high, Layer high n (lists n) (lists (n+1))

theorem Remaining.final {lists : ℕ → List Graph} (h : Remaining lists) : Reached 18 (lists 18) :=
  have go : ∀ n, 10 ≤ n → n ≤ 18 → Reached n (lists n) :=
    fun n lo hi => by
      induction n,lo using Nat.le_induction with
      | base => rw [h.1]; exact ten
      | succ n hn ih =>
        obtain ⟨flag,hf⟩ := h.2 n hn hi
        exact (ih (by omega)).step (by omega) hi hf
  go 18 (by decide) le_rfl

theorem root {T : Atlas} {l : List Graph} (h : Reached 18 l)
    (t : Seed T) (conn : Linked (relation T) (support (relation T))) :
    ∃ g ∈ l, ∃ p, Deletion.Reads T g p :=
  have s := relation_support t.sphere.toRegular
  have he : (support (relation T)).card = 18 := by rw [s]; decide
  have e : (∑ i ∈ support (relation T), (hood (relation T) i).card) + 12 =
      6 * (support (relation T)).card := by
    rw [s]
    exact (congrArg (· + 12) ((sum_congr rfl (fun i _ =>
      congrArg Finset.card (relation_hood T i))).trans t.darts)).trans
        (by decide : 96 + 12 = 6 * (univ : Finset Label).card)
  have ⟨g,hg,p,hp⟩ := h _ (relation_mesh t.sphere.toRegular t.triangular) conn
    (sphere_separation t.sphere t.triangular) he e (fun _ h' => final_budget t.budget h')
  ⟨g,hg,p,fun i j => (iff_of_eq (congrArg (· = true) (hp i j))).trans relation_edge⟩

theorem traversal {xs : List Whole.Block} {lists : ℕ → List Graph} (h : Remaining lists)
    (walk : Deletion.Walks xs (lists 18)) : Cover.Traversal xs :=
  fun T A d hs hd path env bound =>
    if cut : Cover.CutPair A.edge then Or.inr (Or.inr cut)
    else
      have hl := linked_of_no_cut hs.sphere.toRegular path cut
      have ⟨g,hg,p,read⟩ := root h.final hs hl
      have ⟨blocks,t,sub,ht⟩ := walk g hg
      have origin : Deletion.Checked blocks (5-d+d) T p := by
        rw [Nat.sub_add_cancel hd]
        exact ⟨g,[],t,read,by simp [Deletion.Records],ht⟩
      have henv : A.Envelope (5-d) :=
        ⟨fun i => le_trans (env.1 i) (by omega),env.2.1,le_trans env.2.2 (by omega)⟩
      ((Deletion.Checked.descend path henv origin).terminal env (by omega)).extend sub

#print axioms traversal
end Thomson18.Generation.Priority

