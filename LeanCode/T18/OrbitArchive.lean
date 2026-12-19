import T18.OrbitPacked
import T18.LeafDispatch

/-! Proved exclusions by key can be combined with the ordinary numerical
records. The remaining arithmetic uses only keys not covered by either set. -/
noncomputable section
namespace Thomson18.OrbitCover

def Solved (keys : List ℕ) := ∀ k ∈ keys, Resolves k

theorem cons {k : ℕ} {keys : List ℕ} (h : Resolves k) (rest : Solved keys) :
    Solved (k :: keys) :=
  fun g hg => (List.mem_cons.mp hg).elim (fun e => e.symm ▸ h) (rest g)

def Remaining (keys : List ℕ) := Leaf.Run.Remaining (keys ++ Leaf.Run.keys)

theorem merge {keys : List ℕ} (extra : Solved keys) (left : Remaining keys) :
    Queue.TreeExclusions := by
  intro r hr hg Y ha hf
  by_cases hx : r.graph ∈ keys
  · exact extra _ hx r hr rfl Y ha hf
  obtain ⟨s,hs,he⟩ := List.mem_map.mp
    (show r.graph ∈ Compact.plans.map Prod.fst from Compact.keys.symm ▸ hg)
  have h : Strong.Arithmetic (Strong.integerGrid hr) s.2 Tree.full 0 :=
    if hk : r.graph ∈ Leaf.Run.keys then Leaf.Run.done_keys _ hk r hr s hs he rfl
    else left r hr s hs he (by simp [hx,hk])
  have hprice : Strong.Prices (Strong.recordGrid hr) s.2 Tree.full 0 :=
    (Strong.grid_eq hr) ▸ (Strong.compare_sound
       (Strong.compare_of_arithmetic (Compact.checked s hs) h) 0).2
  exact (Strong.apply_prices (Compact.checked s hs) hprice
    (perm_adm ha (Queue.perm hr).symm) (Strong.to_full hr ha hf)).trans_eq
    (perm_energy Y (Queue.perm hr).symm)

#print axioms merge
end Thomson18.OrbitCover
