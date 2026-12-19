import T18.MarkedBoxCover
import T18.MarkedBoxCache

/-! Common reduction for a full ordinary endpoint. The algebraic checks
depend only on the supplied cells, the shared mixed polynomial, and the
nine small univariate entries. -/
namespace Thomson18.Marked.Box12.Layer
open Thomson18.Marked.Box12.Cover CAP.Bernstein
noncomputable section

def checked (D : Endpoint) (X d : ℕ) (p q s : Patch) (c : Tree.Cell) : Bool :=
  Cache.tied X d p q s (Cache.correction D p q s) c &&
  Bind.tied c (Bind.guard p q s) c.Y

theorem ordinary {r : Fin 19} {X d : ℕ} {p : Fin 9 → Patch} {g : Fin 9 → Patch.Tests}
    {m : Model} {c : Fin 9 → Fin 9 → Fin 9 → Tree.Cell}
    (hd : 0 < d)
    (hM : ∀ u v w, Code.Mixed r u v w = pEval Cache.P X u v w / d)
    (h : grid p) (hp : ∀ i, Cache.patchOK (p i))
    (hm : m.test (endpoint r) = true)
    (ht : ∀ i, Patch.signs m (p i) (g i) = true)
    (hc : ∀ i j k, k ≤ j → j ≤ i → Tree.accepts (c i j k) = true)
    (ha : ∀ i j k, k ≤ j → j ≤ i →
      checked (endpoint r) X d (p i) (p j) (p k) (c i j k) = true) :
    EndpointTest r := by
  intro u v w eu ev ew hdet huv hvw
  obtain ⟨i,hi⟩ := Cover.select h eu
  obtain ⟨j,hj⟩ := Cover.select h ev
  obtain ⟨k,hk⟩ := Cover.select h ew
  have hkj := Cover.mono hj hk hvw
  have hji := Cover.mono hi hj huv
  obtain ⟨x,hx,ex⟩ := Cover.coord h eu hi
  obtain ⟨y,hy,ey⟩ := Cover.coord h ev hj
  obtain ⟨z,hz,ez⟩ := Cover.coord h ew hk
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (ha i j k hkj hji)
  have h₁ := Patch.valid hm (ht i) hx.1 hx.2
  have h₂ := Patch.valid hm (ht j) hy.1 hy.2
  have h₃ := Patch.valid hm (ht k) hz.1 hz.2
  have h₄ := Cache.lower_bound hd hM (hp i) (hp j) (hp k) (hc i j k hkj hji)
    a b hx hy hz
  rw [ex] at h₁
  rw [ey] at h₂
  rw [ez] at h₃
  rw [ex,ey,ez] at h₄
  exact (h₄ hdet).trans (minor_le eu ev ew hdet h₁ h₂ h₃)

#print axioms ordinary
end
end Thomson18.Marked.Box12.Layer
