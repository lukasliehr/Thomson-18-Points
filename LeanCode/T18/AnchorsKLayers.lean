import T18.AnchorsK

/-! # Combining the per-degree layer checks (`Init` only)

Each harmonic degree of the linear part is compared with its stored copy in a separate
kernel evaluation, so that the kernel never holds more than one degree in memory. -/
namespace Thomson18.Anchors.Refl

theorem layersOk_nil (D : Data) (τ : Pol) (n : Nat) : layersOk D τ n [] = true := rfl

theorem layersOk_cons {D : Data} {τ : Pol} {n : Nat} {l : Pol} {ls : List Pol}
    (h : isZero (sub (layerP D τ n) l) = true) (hs : layersOk D τ (n+1) ls = true) :
    layersOk D τ n (l :: ls) = true := andI h hs

end Thomson18.Anchors.Refl
