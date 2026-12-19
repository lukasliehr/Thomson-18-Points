import T18.LabelledLiteSound
import T18.LabelledLitePair
import T18.LabelledUpper

/-! Restore all semantic fields of the lightweight pair calculation. -/
noncomputable section
namespace Thomson18.Labelled.Lite
open CAP.Wsos Queue

def Raw.full (R : Raw) (h : K.Valid R.d.full) : K.Raw :=
  ⟨R.d.full,h,R.rows,R.indices,R.shares,R.zones⟩
def LineBlock.full (b : LineBlock) : K.LineBlock := ⟨b.deg,b.rank,b.exp,b.M⟩
def Minor.full (m : Minor) : K.Minor :=
  ⟨m.lo.full,m.hi.full,m.s,m.cp,m.cn,m.n,m.bits,m.p,m.neg⟩
def Claims.full (s : Claims) (h : K.Valid s.raw.d.full) : K.Claims :=
  ⟨s.raw.full h,s.L,s.w,s.pen,s.list.map Minor.full⟩

variable {P : Params}

theorem e_power (x : K.E P) : ∀ n, erase (K.power x n) = power (erase x) n
  | 0 => rfl
  | n+1 => congrArg (· * erase x) (e_power x n)
theorem e_neg (x : K.E P) : erase (K.minus x) = minus (erase x) := rfl
theorem e_zero (x : K.E P) : K.zeroTest x = zeroTest (erase x) := rfl

theorem e_leg (x : K.E P) : ∀ n, erase (K.legE x n) = legE (erase x) n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [K.legE,legE]
    simp only [e_div,e_sub,e_mul,e_nat,e_leg x n,e_leg x (n+1)]

theorem e_coord (e : Side) (x : K.F) : erase (K.coord e x) = coord e (erase x) := by
  dsimp only [K.coord,coord]
  split_ifs <;> simp only [e_div,e_sub,e_add,e_mul,e_nat,e_neg] <;> rfl

theorem e_extra (Cen : Vertex → Vertex → ℤ) (pen : Bool)
    (hc : pen = true → Cen = Centers.target) (i j : Vertex) (x : K.F) :
    erase (K.extraF pen i j x) = extraF Cen pen i j (erase x) := by
  cases pen
  · rfl
  · rw [hc rfl]
    simp only [K.extraF,extraF,if_true,e_neg,e_div,e_power,e_sub,e_dif]
    rfl

theorem e_dot (n e : ℕ) (f g : ℕ → ℕ) :
    erase (K.dotE n e f g : K.E P) = dotE n e f g := by
  simp only [K.dotE,dotE,K.quot,quot,e_div,e_dif]
  rfl

theorem e_legPart (R : Raw) (h : K.Valid R.d.full) (i j : Vertex) (t : K.F) :
    erase ((R.full h).legPart i j t) = R.legPart i j (erase t) := by
  simp only [K.Raw.legPart,Raw.legPart,e_sum,e_mul,e_leg,e_dot]
  rfl

theorem e_rootE (R : Raw) (h : K.Valid R.d.full) (w : ℕ)
    (i j k : Vertex) (u v t : K.F) :
    erase ((R.full h).rootE w i j k u v t) = R.rootE w i j k (erase u) (erase v) (erase t) := by
  change erase (K.root R.d.full (R.ampRow i j) (R.ampRow i k) u v t
    (K.coord (ee w i j) u) (K.coord (ee w i k) v)) = _
  rw [e_root,e_coord,e_coord]
  rfl

theorem e_pairE (R : Raw) (h : K.Valid R.d.full) (Cen : Vertex → Vertex → ℤ)
    (w : ℕ) (pen : Bool) (hc : pen = true → Cen = Centers.target)
    (i j : Vertex) (t : K.F) :
    erase ((R.full h).pairE w pen i j t) = R.pairE Cen w pen i j (erase t) := by
  have hs (k : Vertex) :
      erase (K.sh (R.full h).d ((R.full h).shareRow i j k) (K.coord (K.ee w i j) t)) =
      sh R.d (R.shareRow i j k) (coord (ee w i j) (erase t)) :=
    (e_sh R.d _ _).trans (congrArg (sh R.d (R.shareRow i j k)) (e_coord _ t))
  simp only [K.Raw.pairE,Raw.pairE,K.sigma,sigma,e_add,e_sub,e_mul,e_sum,
    apply_ite erase,hs,e_rootE,e_legPart,e_nat,e_extra Cen pen hc]
  rfl

theorem e_lhsPair (s : Claims) (h : K.Valid s.raw.d.full)
    (hc : s.pen = true → s.Cen = Centers.target) (i j : Vertex) :
    erase ((s.raw.full h).pLhs s.L s.w s.pen i j) =
      s.raw.pLhs s.Cen s.L s.w s.pen i j := by
  simp only [K.Raw.pLhs,Raw.pLhs,e_sub,e_mul,e_pairE s.raw h s.Cen _ _ hc]
  rfl

theorem e_colE (b : LineBlock) (r : ℕ) :
    erase (K.colE b.full r) = colE b r := by
  simp only [K.colE,colE,e_sum,e_mul,e_cheb,e_scaled]
  rfl

theorem e_blockE (b : LineBlock) : erase (K.blockE b.full) = blockE b := by
  simp only [K.blockE,blockE,e_sum,e_power,e_colE]
  rfl

theorem e_polyE (m : Minor) : erase m.full.polyE = m.polyE := by
  simp only [K.Minor.polyE,Minor.polyE,e_div,e_add,e_sum,e_mul,e_cheb,e_dif]
  rfl

theorem e_sqE (m : Minor) : erase m.full.sqE = m.sqE := by
  simp only [K.Minor.sqE, Minor.sqE, Minor.full,e_add,e_mul,e_blockE]
  rfl

theorem e_test (m : Minor) (r ℓ : ℕ) (f : K.F) :
    m.full.test r ℓ f = m.test r ℓ (erase f) := by
  rw [K.Minor.test,Minor.test,e_zero,e_sub,e_add,e_polyE,e_sqE]
  rfl

theorem e_cost (n : ℕ) (x : K.F) : K.cost n x = cost n (erase x) := by
  rw [K.cost,cost,e_zero,e_sub,e_div,e_dif]
  rfl

theorem cost_ok (s : Claims) (h : K.Valid s.raw.d.full) :
    (s.full h).costOK = s.costOK := by
  simp only [K.Claims.costOK, K.Claims.rootE,K.Claims.labelE,Claims.costOK,
    Claims.rootE,Claims.labelE,Claims.full,e_cost]
  refine congrArg allV (funext fun i => ?_)
  exact congrArg₂ (· && ·)
    (congrArg (cost (Labelled.slot s.L.roots i.val))
      (e_rootE s.raw h s.w i i i (K.nat 1) (K.nat 1) (K.nat 1)))
    (congrArg (cost (Labelled.slot s.L.traces i.val)) (e_legPart s.raw h i i (K.nat 1)))

theorem minor_eq (s : Claims) (h : K.Valid s.raw.d.full) (i j : Vertex) :
    (s.full h).minor i j = (s.minor i j).full :=
  List.getD_map (l := s.list) (d := ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,0,0,0,0,0,0,0⟩)
    (n := pairNo (min i j) (max i j)) Minor.full

theorem upper_eq (s : Claims) (h : K.Valid s.raw.d.full)
    (hc : s.pen = true → s.Cen = Centers.target) (i : Vertex) :
    (s.full h).upperRow i = s.upperRow i := by
  have he (j : Vertex) : (s.full h).raw.pLhs (s.full h).L (s.full h).w (s.full h).pen i j =
      (s.raw.full h).pLhs s.L s.w s.pen i j := rfl
  simp only [K.Claims.upperRow,Claims.upperRow,minor_eq,he,e_test]
  refine congrArg allV (funext fun j => ?_)
  exact if_congr Iff.rfl
    (congrArg ((s.minor i j).test (s.L.edge (min i j) (max i j)).1 (s.L.loss i.val j.val))
      (e_lhsPair s h hc i j)) rfl

theorem complete (s : Claims) {b : ℕ} (h : K.Valid s.raw.d.full)
    (hc : s.pen = true → s.Cen = Centers.target)
    (hv : s.L.valid s.w b = true)
    (ht : (s.raw.full h).ForAll s.w s.L)
    (hcost : s.costOK = true) (hb : s.balanced = true) (hu : s.Upper) :
    Ledger.Realized hv (K.extraU s.pen) :=
  K.Claims.upper_complete (s.full h) hv ht ((cost_ok s h).trans hcost) hb
    (fun i => (upper_eq s h hc i).trans (hu i))

end Thomson18.Labelled.Lite
