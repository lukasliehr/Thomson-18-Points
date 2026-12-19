import T18.TreeDomain
import T18.TreeLedger

/-! Reduction from the first-pass alternatives to the exact 70-record queue.
The grid and every run are specified by the source graph of a verified tree.
The remaining analytical hypothesis on these trees is leaf pricing. -/
namespace Thomson18.Tree
noncomputable section
open scoped RealInnerProductSpace
open Queue

def rdr (x : ℝ) : ℝ := ↑⌊(10:ℝ)^9 * √(2 - 2*x)⌋₊

def grid (s : Ticket) : Grid := fun p k =>
  let ij := Ordered.ends p
  let b := interval s ij.1 ij.2
  ((32 - (k:ℝ))*rdr b.2 + k*(rdr b.1+1))/(32*10^9)

theorem grid_cover {Y : Configuration} {s : Ticket} (ha : Admissible Y)
    (hb : Geometric Y) (hr : Realizes Y s.source) : Contains (grid s) (chord Y) full :=
  fun p =>
    let i := (Ordered.ends p).1
    let j := (Ordered.ends p).2
    have hi : i.val < j.val := Nat.blt_eq.mp
      (Bool.and_eq_true_iff.mp (Ordered.every_sound (Bool.and_eq_true_iff.mp Ordered.lex_checked).1 p)).1
    have h := in_interval ha hb (s := s) hr (i := i) (j := j) (Fin.ne_of_lt hi)
    have e : chord Y p = √(2 - 2 * ⟪Y i,Y j⟫) :=
      (Real.sqrt_sq (show 0 ≤ chord Y p from norm_nonneg _)).symm.trans
        (congrArg Real.sqrt (chord_sq ha p))
    have hl : rdr (interval s i j).2 ≤ 10^9 * chord Y p :=
      (Nat.floor_le (by positivity : 0 ≤ (10:ℝ)^9 * √(2-2*(interval s i j).2))).trans
        (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt (by linarith only [h.2] :
             2-2*(interval s i j).2 ≤ 2-2*⟪Y i,Y j⟫)).trans_eq e.symm) (by positivity))
    have hu : 10^9 * chord Y p ≤ rdr (interval s i j).1+1 :=
      (mul_le_mul_of_nonneg_left
        (e.trans_le (Real.sqrt_le_sqrt (by linarith only [h.1] :
          2-2*⟪Y i,Y j⟫ ≤ 2-2*(interval s i j).1))) (by positivity : (0:ℝ) ≤ 10^9)).trans
        (Nat.lt_floor_add_one _).le
    show ((32 - (↑(0:Nat):ℝ))*rdr (interval s i j).2 +
      (↑(0:Nat):ℝ)*(rdr (interval s i j).1+1))/(32*10^9) ≤ chord Y p ∧
       chord Y p ≤ ((32 - (↑(32:Nat):ℝ))*rdr (interval s i j).2 +
       (↑(32:Nat):ℝ)*(rdr (interval s i j).1+1))/(32*10^9) from by
      norm_num at hl hu ⊢
      constructor <;> linarith only [hl,hu]

theorem realizes_move {Y : Configuration} {s : Ticket} (hr : Realizes Y s.target)
    {π : Equiv.Perm Label}
    (he : ∀ i j, edge s.target i j = edge s.source (π i) (π j)) :
    Realizes (Y ∘ π.symm) s.source :=
  fun i j =>
    have hm := he (π.symm i) (π.symm j)
    by simpa only [π.apply_symm_apply, Contact, Function.comp_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      hm] using hr (π.symm i) (π.symm j)

def RootCover : Prop :=
  ∀ X, Competitive X → ∃ (σ : Equiv.Perm Label) (g : ℕ), g ∈ roots ∧ Realizes (X ∘ σ) g

def LeafPrices : Prop := ∀ s ∈ archive, Priced s (grid s) chord

/-- This is definitionally the first subdivision premise in Whole.to_queue. -/
theorem firstCut_of (hd : DomainConditions) (hp : LeafPrices) :
    ∀ s ∈ archive, ∀ Y, Competitive Y → Realizes Y s.target → False :=
  fun s hs Y hY hr =>
    let checked := archive_valid s hs
    let ⟨π,he⟩ := relabel checked
    let hz := competitive_perm hY π.symm
    have hm := realizes_move (s := s) hr he
    ordinary checked (hp s hs) ⟨hz.1,hz.2.2⟩ (grid_cover hz.1 (hd _ hz) hm)

theorem queueCover_of (hd : DomainConditions) (hc : RootCover) (hp : LeafPrices) :
    QueueCover :=
  fun X hx =>
    let ⟨σ,g,hg,hr⟩ := hc X hx
    (List.mem_append.mp (complete.mem_iff.mp hg)).elim
      (fun h =>
        let ⟨s, hs, e⟩ := List.mem_map.mp h
        (firstCut_of hd hp s hs _ (competitive_perm hx σ) (e.symm ▸ hr)).elim)
      (fun h => ⟨σ,g,h,hr⟩)

end
end Thomson18.Tree

