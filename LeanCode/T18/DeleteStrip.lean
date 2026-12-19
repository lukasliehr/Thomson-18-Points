import T18.DeletePeel

/-!
Cover every possible first move directly from the graph6 key and
one high vertex. No list of tickets is stored or replayed.
-/

noncomputable section
open CAP CAP.Enum Finset
open Thomson18.Queue (Vertex edge)
open Thomson18.Generation (sumV)
open Thomson18.Sweep (atRow)
namespace Thomson18.Deletion.Strip
open Trail (high low grade threshold Ticket)

theorem force (n : ℕ) (f : ℕ → Bool) : frcN n f = f n := rfl

def active (d eta four : ℕ) :=
  Nat.ble 5 d && Nat.ble (four + low (d-1)) 6 && Nat.ble eta (9 + high (d-1))

def maskAt (a levels eta four bar d i : ℕ) :=
  Nat.land (atRow a i) (atRow levels (required eta four bar (d-1)))

def line (a levels eta four bar i : ℕ) :=
  frcN (dv a i) fun d =>
    !active d eta four || frcN (maskAt a levels eta four bar d i) (peel a i 18)

def sweep (a eta four bar : ℕ) :=
  frcN (strata a 18) fun levels => allBelow (line a levels eta four bar) 18

def surplus (a : ℕ) := sumV fun i => dv a i.val - 6
def fours (a : ℕ) := sumV fun i => (dv a i.val == 4).toNat

def inspect (test : ℕ → ℕ → ℕ → Bool) (d e f : ℕ) :=
  frcN d fun x =>
    Nat.blt 6 x && frcN e fun eta =>
      frcN f fun four => frcN (threshold x eta four 5) (test eta four)

def verify (g : Graph) (z : Vertex) :=
  frcN (unpack g) fun a => inspect (sweep a) (dv a z.val) (surplus a) (fours a)

variable {g : Graph} {i j z : Vertex} {eta four bar : ℕ}

theorem force_ok (n : ℕ) (f : ℕ → Bool) (h : frcN n f = true) : f n = true := h

theorem active_of {a b : ℕ} (h : 5 ≤ a)
    (f : four + low (a-1) + low (b-1) ≤ 6)
    (e : eta ≤ 8 + high (a-1) + high (b-1)) :
    active a eta four = true :=
  have top : high (b-1) ≤ 1 := by grind [high]
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Nat.ble_eq.mpr h,Nat.ble_eq.mpr (by omega)⟩,Nat.ble_eq.mpr (by omega)⟩

theorem line_ok (ok : line (unpack g) (strata (unpack g) 18) eta four bar i.val = true)
    (adj : edge g i j = true) (hi : 5 ≤ Rank.degree g i) (hj : 5 ≤ Rank.degree g j)
    (cost : bar ≤ grade (Rank.degree g i-1) (Rank.degree g j-1))
    (f : four + low (Rank.degree g i-1) + low (Rank.degree g j-1) ≤ 6)
    (e : eta ≤ 8 + high (Rank.degree g i-1) + high (Rank.degree g j-1)) :
    Covered g i j :=
  let a := unpack g
  let levels := strata a 18
  let mask := fun d => maskAt a levels eta four bar d i.val
  have checked : (!active (dv a i.val) eta four || peel a i.val 18 (mask (dv a i.val))) = true :=
    by simpa only [line,force,mask,levels,a] using ok
  have passed : (!active (Rank.degree g i) eta four ||
      peel a i.val 18 (mask (Rank.degree g i))) = true :=
    (congrArg (fun d => !active d eta four || peel a i.val 18 (mask d))
      (degree_eq g i)).symm.trans checked
  have act := active_of hi f e
  have run := (Bool.or_eq_true_iff.mp passed).resolve_left (by simp [act])
  have need := (required_lt hj cost f e).trans_eq (degree_eq g j).symm
  have on : (mask (Rank.degree g i)).testBit j.val = true :=
    (Nat.testBit_and _ _ _).trans (Bool.and_eq_true_iff.mpr
      ⟨(bit_eq g i j).trans adj,reaches a _ j need⟩)
  peel_ok (g := g) (i := i) (j := j) 18 (mask (Rank.degree g i)) run on

theorem surplus_eq (g : Graph) : surplus (unpack g) = Trail.total g :=
  congrArg sumV (funext fun i => congrArg (· - 6) (degree_eq g i))

theorem fours_eq (g : Graph) : fours (unpack g) = Deletion.fours g :=
  congrArg sumV (funext fun i => congrArg (fun x => (x == 4).toNat) (degree_eq g i))

theorem inspect_ok (test : ℕ → ℕ → ℕ → Bool) {x y z d e f limit : ℕ}
    (hx : x = d) (hy : y = e) (hz : z = f) (ht : threshold d e f 5 = limit)
    (ok : inspect test x y z = true) :
    Nat.blt 6 d = true ∧ test e f limit = true :=
  have t : (Nat.blt 6 x && test y z (threshold x y z 5)) = true := ok
  by simpa only [hx,hy,hz,ht,Bool.and_eq_true] using t

theorem verified (h : verify g z = true) :
    Nat.blt 6 (Rank.degree g z) = true ∧
      sweep (unpack g) (Trail.total g) (Deletion.fours g) (Trail.lower g 5 z) = true :=
  inspect_ok (sweep (unpack g))
    (x := dv (unpack g) z.val) (y := surplus (unpack g)) (z := fours (unpack g))
    (d := Rank.degree g z) (e := Trail.total g) (f := Deletion.fours g)
    (limit := Trail.lower g 5 z) (degree_eq g z) (surplus_eq g) (fours_eq g) rfl
    (force_ok (unpack g) (fun a => inspect (sweep a) (dv a z.val) (surplus a) (fours a)) h)

/-- Only the logical witness uses the finite list. -/
private theorem image_list {α β : Type} [Fintype α] (f : α → β) (h : Function.Surjective f) :
    ∃ xs : List β, ∀ b, b ∈ xs :=
  ⟨univ.toList.map f,fun b =>
    have ⟨a,eq⟩ := h b
    List.mem_map.mpr ⟨a,mem_toList.mpr (mem_univ _),eq⟩⟩

theorem complete_list : ∃ l : List Ticket, ∀ w, w ∈ l :=
  image_list (fun p : Pair × Pair => Ticket.mk p.1 p.2) (fun w => ⟨(w.del,w.alt),rfl⟩)

def row (g : Graph) (z : Vertex) : Trail.Row := ⟨g,z,Classical.choose complete_list⟩

theorem dispatch {b : Trail.Row} (h : sweep (unpack b.g) (Trail.total b.g)
    (Deletion.fours b.g) (Trail.lower b.g 5 b.z) = true) (guard : b.guard i j = true) :
    Covered b.g i j :=
  let a := unpack b.g
  have lines := force_ok (strata a 18) (fun m =>
    allBelow (line a m (Trail.total b.g) (Deletion.fours b.g) (Trail.lower b.g 5 b.z)) 18) h
  have raw := (allBelow_iff _ 18).mp lines i.val i.isLt
  have gate := Trail.Cache.test_ok guard
  have facts :
      ((edge b.g i j = true ∧ Trail.lower b.g 5 b.z ≤ Trail.offer b.g i j) ∧
        (5 ≤ Rank.degree b.g i ∧ 5 ≤ Rank.degree b.g j)) ∧
      (Deletion.fours b.g + low (Rank.degree b.g i-1) + low (Rank.degree b.g j-1) ≤ 6 ∧
        Trail.total b.g ≤ 8 + high (Rank.degree b.g i-1) + high (Rank.degree b.g j-1)) :=
    by simpa only [Trail.Cache.test,Trail.offer,Bool.and_eq_true,Nat.ble_eq] using gate
  have ⟨⟨⟨adj,cost⟩,hi,hj⟩,few,cap⟩ := facts
  line_ok (g := b.g) (i := i) (j := j) raw adj hi hj cost few cap

theorem row_ok {b : Trail.Row} (all : ∀ w, w ∈ b.cards)
    (hi : Nat.blt 6 (Rank.degree b.g b.z) = true)
    (lines : sweep (unpack b.g) (Trail.total b.g) (Deletion.fours b.g)
      (Trail.lower b.g 5 b.z) = true) : b.exclude = true :=
  Bool.and_eq_true_iff.mpr ⟨hi,Trail.Row.pairs fun i j =>
    Bool.or_eq_true_iff.mpr <|
      if e : b.guard i j = true then
        have ⟨w,ends,two,cheap⟩ := dispatch (b := b) lines e
        Or.inr (List.any_eq_true.mpr ⟨w,all w,Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨ends,two⟩,cheap⟩⟩)
      else Or.inl (by simp [e])⟩

theorem exclude (h : verify g z = true) : (row g z).exclude = true :=
  have ⟨hi,lines⟩ := verified h
  row_ok (b := row g z) (Classical.choose_spec complete_list) hi lines

#print axioms exclude
end Thomson18.Deletion.Strip

