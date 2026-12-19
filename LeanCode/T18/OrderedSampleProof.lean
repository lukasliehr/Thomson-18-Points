import T18.OrderedSamples

namespace Thomson18.Ordered.Samples
open D6 Slots Zonal CAP
noncomputable section

theorem row_verified {r : Region} (h : good r = true) (s : Fin 8) :
    Rows (line r s.val) (line r (s.val+1)) (pCol r s) (qCol r s) :=
  let h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
  fun j =>
    let hk := Bool.and_eq_true_iff.mp (every_spec (every_spec h₁ s) j)
    let hv := Bool.and_eq_true_iff.mp hk.2
    ⟨of_decide_eq_true hk.1, of_decide_eq_true hv.1, fun i =>
      let hp := Bool.and_eq_true_iff.mp (every_spec hv.2 i)
      ⟨of_decide_eq_true hp.1, of_decide_eq_true hp.2⟩⟩

theorem score_verified {r : Region} (h : good r = true) {z : Degree → ℤ} {m : ℤ}
    (hc : signedCheck z m r.p r.q = true) (j : Slots.Row) :
    m ≤ score z (fun k => val (r.p k) j) (val r.q j) :=
  let h₁ := Bool.and_eq_true_iff.mp h
  let hv := (Bool.and_eq_true_iff.mp h₁.2).1
  signed_sound (fun k => (Bool.and_eq_true_iff.mp (every_spec hv k)).1)
    (fun k => (Bool.and_eq_true_iff.mp (every_spec hv k)).2) h₁.1 hc j

theorem cell_verified {r : Region} (h : good r = true) {z : Degree → ℤ} {m : ℤ}
    (hc : signedCheck z m r.p r.q = true) : Cell (line r) (0,8) z m :=
  ⟨by decide, by decide, fun s _ hs =>
    let v : Fin 8 := ⟨s,hs⟩
    ⟨pCol r v,qCol r v,row_verified h v,fun j => score_verified h hc (atRow v j)⟩⟩

namespace Sample

variable {x : Sample} {R : Regions}
def grid8 (x : Sample) (R : Regions) : D6.Grid := fun i => line (x.region R i)
def runs8 : Tree.Box := fun _ => (0,8)

theorem numeric8 (hr : ∀ i, good (R i) = true) (ht : x.priceCheck R = true) :
    Numeric (x.grid8 R) runs8 :=
  have he : x.raw = total x.F x.m := by
    simp only [raw, add_spec, gram_spec, total, pairs]
  let ⟨hp,ha⟩ := Bool.and_eq_true_iff.mp ht
  have hacc : accept (total x.F x.m) :=
    he ▸ (show 120084467448 * 2^42 < x.raw / 2^14 * 10^9 from of_decide_eq_true ha)
  ⟨x.F, x.m, hacc, fun i j hij =>
    let hh := every_spec (every_spec hp i) j
    let hcheck := (if_pos hij).symm.trans hh
    have valid : good (x.region R (pos i j)) = true := hr _
    have hz : Slots.gram x.F i j = D6.gram x.F i j := gram_spec _ _ _
    hz ▸ cell_verified valid hcheck⟩

theorem same_endpoints (hb : x.boxCheck R = true) (i : Pair) :
    realGrid (x.grid8 R) i 0 = grid x.a x.c i 0 ∧
    realGrid (x.grid8 R) i 8 = grid x.a x.c i 32 :=
  let h := Bool.and_eq_true_iff.mp (every_sound hb i)
  have hlo : (x.region R i).lo = floorD (atCut x.a x.c i).2 := Nat.beq_eq.mp h.1
  have hhi : (x.region R i).hi = floorD (atCut x.a x.c i).1 + 1 := Nat.beq_eq.mp h.2
  by norm_num [grid8,realGrid,grid,gridPoint,line,hlo,hhi]; constructor <;> ring

theorem whole_price (hr : ∀ i, good (R i) = true) (ht : x.priceCheck R = true)
    (hb : x.boxCheck R = true) {Y : Configuration} (hy : Admissible Y)
    (hd : Tree.Contains (grid x.a x.c) (Tree.chord Y) Tree.full) : U < energy Y :=
  numerical_sound (numeric8 hr ht) hy fun i =>
    let hh := same_endpoints hb i
    ⟨hh.1.trans_le (hd i).1, (hd i).2.trans_eq hh.2.symm⟩

theorem excluded (hr : ∀ i, good (R i) = true) (ht : x.priceCheck R = true)
    (hb : x.boxCheck R = true) : Excluded x.a x.c :=
  fun _ hy he => whole_price hr ht hb hy (exceptional_chord hy he)

end Sample
end
end Thomson18.Ordered.Samples

