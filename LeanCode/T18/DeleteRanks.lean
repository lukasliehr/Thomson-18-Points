import T18.DeleteReceipts

/-!
Read every degree and common count from the reconstructed row matrix.
Pack the two lower layers of the secondary score only on a primary tie.
-/
noncomputable section
open CAP CAP.Enum Finset
open Thomson18.Queue (Vertex vertex adjacent)
open Thomson18.Generation (sumV sumV_eq)
open Thomson18.PriceScan (count18)
namespace Thomson18.Deletion.Speed

def encode (f : Vertex → ℕ) := sumV fun i => Nat.shiftLeft (f i) (72*i.val)
def read (w : ℕ) (i : Vertex) := slot 72 w i.val

theorem encode_eq (f : Vertex → ℕ) :
    encode f = packSum 72 18 (fun i => f (vertex i)) :=
  let t := fun i : ℕ => f (vertex i) * 2^(72*i)
  have eq (i : Vertex) : Nat.shiftLeft (f i) (72*i.val) = t i.val :=
    by simp only [t,Nat.shiftLeft_eq',Nat.shiftLeft_eq,Forest.vertex_id]
  (sumV_eq _).trans ((sum_congr rfl fun i _ => eq i).trans
    (Fin.sum_univ_eq_sum_range t 18))

theorem read_eq (f : Vertex → ℕ) (h : ∀ i, f i < 2^72) :
    read (encode f) = f :=
  funext fun i =>
    (congrArg (fun x => slot 72 x i.val) (encode_eq f)).trans
      ((slot_packSum 72 18 _ (fun j _ => h (vertex j)) _ i.isLt).trans
        (congrArg f (Forest.vertex_id i)))

theorem bound (f : Vertex → ℕ) (k : ℕ) (h : ∀ i, f i ≤ k) : sumV f ≤ 18*k :=
  have total : (∑ _ : Vertex, k) = 18*k := by simp [Queue.Vertex]
  (sumV_eq f).trans_le ((sum_le_sum (fun i _ => h i)).trans_eq total)

theorem limit (g : Graph) (i : Vertex) : Rank.degree g i ≤ 18 :=
  bound (fun j => (Queue.edge g i j).toNat) 1 (fun _ => Bool.toNat_le _)

theorem initial_bound (g : Graph) (i : Vertex) : Refine.initial g i < 2^72 :=
  have maxWeight (j : Vertex) : (2:ℕ)^(4*(Rank.degree g j-4)) ≤ 2^56 :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right (limit g j) 4))
  have per (j : Vertex) : (if Queue.edge g i j then (2:ℕ)^(4*(Rank.degree g j-4)) else 0) ≤ 2^56 :=
    if e : Queue.edge g i j = true then (if_pos e).trans_le (maxWeight j)
    else (if_neg e).trans_le (Nat.zero_le _)
  have top : neighborCost g i ≤ 18*(2^56) := bound _ _ per
  have d := limit g i
  show Rank.degree g i + 32*neighborCost g i < 2^72 from by omega

theorem round_bound (g : Graph) (f : Vertex → ℕ) (i : Vertex) :
    Refine.step g f i < 2^72 :=
  lt_trans (Nat.mod_lt _ (by decide : 0 < Refine.width)) (by decide)

def adj (a : ℕ) (i j : Vertex) := adjacent a i j
def degree (a : ℕ) (i : Vertex) := Strip.dv a i.val
def common (a : ℕ) (e : Pair) := count18 (Sweep.joint a e.1.val e.2.val)
def sum (a : ℕ) (f : Vertex → ℕ) (i : Vertex) :=
  sumV fun j => if adj a i j then f j else 0

def penalty (a : ℕ) (i : Vertex) :=
  sum a (fun j => Nat.shiftLeft 1 (4*(degree a j-4))) i

def initial (a : ℕ) (i : Vertex) := degree a i + 32*penalty a i
def step (a : ℕ) (f : Vertex → ℕ) (i : Vertex) :=
  (sum a (fun j => Refine.mix (f j)) i + 33 * f i) % Refine.width

def detail (a : ℕ) (e : Pair) :=
  frcN (encode (initial a)) fun x =>
    frcN (encode (step a (read x))) fun y =>
      let f := step a (read y)
      (f e.1 + f e.2) % Refine.width

def costOf (a : ℕ) (e : Pair) :=
  2^56*(degree a e.1 + degree a e.2) + 2^48*degree a e.1*degree a e.2 +
    penalty a e.1 + penalty a e.2

theorem adj_eq (g : Graph) (i j : Vertex) :
    adj (Strip.unpack g) i j = Queue.edge g i j := Wires.unpacked g i j

theorem deg_eq (g : Graph) (i : Vertex) :
    degree (Strip.unpack g) i = Rank.degree g i := Strip.degree_eq _ _

theorem common_eq (g : Graph) (e : Pair) :
    common (Strip.unpack g) e = Rank.common g e.1 e.2 := Strip.common_eq _ _ _

theorem sum_eq (g : Graph) (f : Vertex → ℕ) (i : Vertex) :
    sum (Strip.unpack g) f i = Refine.localValue g f i :=
  congrArg sumV (funext fun j => if_congr
    (iff_of_eq (congrArg (· = true) (adj_eq g i j))) rfl rfl)

theorem penalty_eq (g : Graph) (i : Vertex) :
    penalty (Strip.unpack g) i = neighborCost g i :=
  by simp only [penalty,sum_eq,Refine.localValue,neighborCost,deg_eq,Nat.shiftLeft_eq',
    Nat.one_shiftLeft]

theorem initial_eq (g : Graph) : initial (Strip.unpack g) = Refine.initial g :=
  funext fun i => congrArg₂ Nat.add (deg_eq g i) (congrArg (32 * ·) (penalty_eq g i))

theorem stage (g : Graph) : step (Strip.unpack g) = Refine.step g :=
  funext fun f => funext fun i =>
    congrArg (fun n => (n + 33 * f i) % Refine.width) (sum_eq g _ i)

theorem detail_eq (g : Graph) (e : Pair) : detail (Strip.unpack g) e = Refine.detail g e :=
  have first := read_eq _ (initial_bound g)
  have second := read_eq _ (round_bound g (Refine.initial g))
  by simp only [detail,Wires.force,stage,initial_eq,first,second,Refine.detail]

theorem cost_eq (g : Graph) (e : Pair) : costOf (Strip.unpack g) e = cost g e :=
  by simp only [costOf,cost,deg_eq,penalty_eq]

#print axioms detail_eq
#print axioms cost_eq
end Thomson18.Deletion.Speed
