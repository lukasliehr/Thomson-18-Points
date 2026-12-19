import T18.LabelledKey
import T18.LabelledNumbers

/-! Connect the normalized polynomial keys to a single certificate sheet.
Feature columns take the role of the factor in F=BBᵀ, so the intervening
positive matrix is the identity. -/
noncomputable section
namespace Thomson18.Labelled.K
open CAP.Wsos MvPolynomial
open Queue

structure Raw where
  d : Shape
  hd : Valid d
  rows : List ℕ
  indices : ℕ
  shares : List ℕ
  zones : ℕ

def ee (w : ℕ) (i j : Label) : Side := ends w (min i j) (max i j)
theorem ee_comm (w : ℕ) (i j : Label) : ee w j i = ee w i j :=
  by rw [ee,ee,min_comm j i,max_comm j i]

def normU (e : Side) : Uni :=
  Polynomial.C ((2 * 10^9 : ℝ) / ((e.2:ℝ)-e.1)) *
    (Polynomial.X - Polynomial.C (((e.1:ℝ) / 10^9 - 1 + ((e.2:ℝ) / 10^9 - 1)) / 2))

def evalU (u : RP) := Polynomial.eval₂RingHom (C : ℝ →+* RP) u
theorem evalU_C (u : RP) (x : ℝ) : evalU u (Polynomial.C x) = C x := Polynomial.eval₂_C _ _
theorem evalU_X (u : RP) : evalU u Polynomial.X = u := Polynomial.eval₂_X _ _

theorem norm_aff (e : Side) (he : e.1 < e.2) (x : RP) :
    evalU (affR e x) (normU e) = x :=
  have h₀ : (e.2:ℝ) - e.1 ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr he)).ne'
  have heq : (2 * 10^9 : ℝ) / ((e.2:ℝ)-e.1) *
      ((((e.2:ℝ) / 10^9 - 1) - ((e.1:ℝ) / 10^9 - 1)) / 2) = 1 :=
    by field_simp; ring
  by rw [normU,map_mul,map_sub,evalU_C,evalU_C,evalU_X,affR,add_sub_cancel_left,
      ← mul_assoc,← C_mul,heq,map_one,one_mul]

namespace Raw

def ampRow (R : Raw) (i j : Label) :=
  nth R.rows (CAP.slot 10 R.indices (i.val*18 + j.val))

def shareRow (R : Raw) (i j k : Label) :=
  CAP.slot (45*R.d.ns) (nth R.shares i.val) (j.val*18 + k.val)

def shareU (R : Raw) (w : ℕ) (i j k : Label) : Uni :=
  ∑ a : Fin R.d.ns, Polynomial.C (sg (CAP.slot 45 (R.shareRow i j k) a)/2^R.d.es) *
    tV (normU (ee w i j)) a.val

def featureU (R : Raw) (w : ℕ) (i j : Label) (m : Fin R.d.nk) (r : Fin R.d.nc) : Uni :=
  ∑ a : Fin (R.d.nk-m.val), Polynomial.C
    (sg (Dot.vec R.d.nc (R.ampRow i j) (idx R.d m a) r)/2^R.d.ea) *
      tV (normU (ee w i j)) a.val

def zone (R : Raw) (n : Fin R.d.nz) : Matrix Label (Fin R.d.ncz) ℝ :=
  fun i j => sg (Dot.vec R.d.ncz R.zones (18*n.val+i.val) j) / 2^R.d.ez

def data (R : Raw) (w : ℕ) : Data where
  nk := R.d.nk
  block i m := ⟨R.d.nc,1,Matrix.PosSemidef.one,fun j => R.featureU w i j m⟩
  nz := R.d.nz
  Z l := R.zone l * (R.zone l).conjTranspose
  psd _ := Matrix.posSemidef_self_mul_conjTranspose _
  share := R.shareU w

def key (R : Raw) (w : ℕ) (i j k : Label) : Key :=
  ⟨ee w i j,ee w i k,ee w j k,
   R.shareRow i j k,R.shareRow i k j,R.shareRow j k i,
   R.ampRow i j,R.ampRow i k,R.ampRow j i,R.ampRow j k,R.ampRow k i,R.ampRow k j⟩

theorem plug_share (R : Raw) (w : ℕ) (i j k : Label) (u x : RP)
    (he : evalU u (normU (ee w i j)) = x) :
    plug ((R.data w).share i j k) u = shR R.d (R.shareRow i j k) x := by
  change evalU u (R.shareU w i j k) = _
  simp only [shareU, shR, map_sum,map_mul,evalU_C,map_tV,he]

theorem plug_feature (R : Raw) (w : ℕ) (i j : Label) (m : Fin R.d.nk)
    (r : Fin R.d.nc) (u x : RP) (he : evalU u (normU (ee w i j)) = x) :
    plug (R.featureU w i j m r) u = amp R.d (R.ampRow i j) m x r := by
  change evalU u (R.featureU w i j m r) = _
  simp only [featureU,amp,map_sum,map_mul,evalU_C,map_tV,he]

theorem root_eq (R : Raw) (w : ℕ) (i j k : Label) (u v t x y : RP)
    (hu : evalU u (normU (ee w i j)) = x) (hv : evalU v (normU (ee w i k)) = y) :
    (R.data w).rootPoly i j k u v t = rootR R.d (R.ampRow i j) (R.ampRow i k) u v t x y := by
  change (∑ m : Fin R.d.nk, (∑ b : Fin R.d.nc, ∑ a : Fin R.d.nc,
    plug (R.featureU w i j m a) u * C ((1 : Matrix (Fin R.d.nc) (Fin R.d.nc) ℝ) a b) *
    plug (R.featureU w i k m b) v) * circle u v t m.val) = _
  simp only [rootR, betaR,Matrix.one_apply,apply_ite C,map_one,map_zero,mul_ite,mul_zero,
    mul_one,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    R.plug_feature w i j _ _ u x hu, R.plug_feature w i k _ _ v y hv]

def tripleU (R : Raw) (w : ℕ) (i j k : Label) (u v t : RP) :=
  (R.data w).triplePoly i j k u v t

theorem triple_eq (R : Raw) {L : Ledger} {w : ℕ} (h : L.chordCheck w = true)
    {i j k : Label} (hx : CAP.ThreePoint.Distinct3 i j k) :
    R.tripleU w i j k (affR (ee w i j) (X 0)) (affR (ee w i k) (X 1)) (affR (ee w j k) (X 2)) =
    keyPoly R.d (R.key w i j k) :=
  have p : ∀ a b : Label, a ≠ b → (ee w a b).1 < (ee w a b).2 :=
    fun _ _ e => (Ledger.entry h (Ledger.min_lt_max e)).1
  have e0 := norm_aff _ (p i j hx.1) (X 0)
  have e1 := norm_aff _ (p i k hx.2.1) (X 1)
  have e2 := norm_aff _ (p j k hx.2.2) (X 2)
  have e0' : evalU (affR (ee w i j) (X 0)) (normU (ee w j i)) = X 0 := by rw [ee_comm w i j,e0]
  have e1' : evalU (affR (ee w i k) (X 1)) (normU (ee w k i)) = X 1 := by rw [ee_comm w i k,e1]
  have e2' : evalU (affR (ee w j k) (X 2)) (normU (ee w k j)) = X 2 := by rw [ee_comm w j k,e2]
  by simp only [tripleU,Data.triplePoly,keyPoly,key, R.plug_share w i j k _ _ e0,
    R.plug_share w i k j _ _ e1,R.plug_share w j k i _ _ e2,
    R.root_eq w i j k _ _ _ _ _ e0 e1, R.root_eq w j i k _ _ _ _ _ e0' e2,
    R.root_eq w k i j _ _ _ _ _ e1' e2']

def ForAll (R : Raw) (w : ℕ) (L : Ledger) : Prop :=
  ∀ i j k : Label, CAP.ThreePoint.Distinct3 i j k →
    Claim R.d (R.key w i j k) (L.net i.val j.val k.val)

theorem span_eq {L : Ledger} {w : ℕ} (h : L.chordCheck w = true)
    {i j : Label} (hij : i ≠ j) (a : Fin 3) :
    (Ledger.select h i j).prod.affine a = affR (ee w i j) (X a) :=
  by simp only [Ledger.select,dif_pos hij,Ledger.segment,Ledger.productSpan,Span.affine,affR,ee]

theorem witnesses {R : Raw} {w : ℕ} {L : Ledger} (h : L.chordCheck w = true)
    (hA : R.ForAll w L) :
    ∃ T : Label → Label → Label → Witness, ∀ p : Label → Label → Witness,
      let S := Ledger.sheet h ⟨R.data w,p,T⟩
      (∀ i j k, CAP.ThreePoint.Distinct3 i j k → S.TripleCheck i j k) ∧
      ∀ i j k, CAP.ThreePoint.Distinct3 i j k → L.rawTriple i j k ≤ 10^30 * S.c i j k :=
  let T := fun i j k : Label => if hd : CAP.ThreePoint.Distinct3 i j k then
      (hA i j k hd).choose else witBase (tailOf ⟨1,1,1,1,1,1,1,1,1,1,1,1,1,1,1⟩ 1 0 0 0 0)
  have H (i j k : Label) (hd : CAP.ThreePoint.Distinct3 i j k) :
      keyPoly R.d (R.key w i j k) = (T i j k).expand (keyDet (R.key w i j k)) ∧
      L.rawTriple i j k ≤ 10^30 * (T i j k).tail.floor := by
    simpa only [T,dif_pos hd,Ledger.rawTriple] using (hA i j k hd).choose_spec
  ⟨T,fun _ =>
    ⟨fun i j k hd => by
       simp only [Sheet.TripleCheck,Ledger.sheet,span_eq h hd.1,span_eq h hd.2.1,span_eq h hd.2.2]
       exact (R.triple_eq h hd).trans (H i j k hd).1,
     fun i j k hd => (H i j k hd).2⟩⟩

end Raw

open Queue CAP.ThreePoint

def code (l : List ℕ) (i j k : Label) :=
  CAP.slot 13 (CAP.Wsos.nth l i.val) (18*j.val+k.val)

def step (fl : ℕ) (s : Key) (o : ℕ) : Option Entry → Bool
  | none => false
  | some e => Nat.ble fl e.fl && (e.key.reorder o == s)

theorem step_sound {d : Shape} {L : List Entry} (h : Classes d L)
    {fl o i : ℕ} {s : Key} (he : step fl s o L[i]? = true) : Claim d s fl :=
  if hi : i < L.length then
    have h₁ := List.getElem?_eq_getElem hi
    have h₂ : fl ≤ L[i].fl ∧ L[i].key.reorder o = s :=
      by simpa only [h₁,step,Bool.and_eq_true_iff,Nat.ble_eq,beq_iff_eq] using he
    have h₃ : Claim d L[i].key L[i].fl := h _ (List.getElem_mem hi)
    h₂.2 ▸ ((h₃.reorder o).weaken h₂.1)
  else
    have hn : L[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hi)
    False.elim (by simp only [hn,step,Bool.false_eq_true] at he)

def linkOne (R : Raw) (w : ℕ) (t : Ledger) (L : List Entry) (l : List ℕ)
    (i j k : Label) : Bool :=
  if i != j && i != k && j != k then
    let n := code l i j k
    step (t.net i.val j.val k.val) (R.key w i j k) (Nat.land 7 n) L[Nat.shiftRight n 3]?
  else true

def link (R : Raw) (w : ℕ) (t : Ledger) (L : List Entry) (l : List ℕ) : Bool :=
  allV fun i => allV fun j => allV fun k => linkOne R w t L l i j k

theorem linked {R : Raw} {w : ℕ} {t : Ledger} {L : List Entry} {l : List ℕ}
    (hs : Classes R.d L) (h : link R w t L l = true) : R.ForAll w t :=
  fun i j k hd =>
    have he := allV_sound (allV_sound (allV_sound h i) j) k
    have hh : (i != j && i != k && j != k) = true := by simp [hd.1,hd.2.1,hd.2.2]
    by
      simp only [linkOne,hh,if_true] at he
      exact step_sound hs he

end Thomson18.Labelled.K
