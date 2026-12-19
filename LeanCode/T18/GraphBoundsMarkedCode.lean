import T18.GraphBoundsMarkedBridge
import T18.GraphBoundsMarkedEntries

/-! Tie each common endpoint to the original trial expression. -/
noncomputable section
namespace Thomson18.Marked.Special
open CAP CAP.Bernstein Crossing
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option Elab.async false

def panel8 : Panel := ⟨E8.patch,E8.cost⟩
theorem valid8 : panel8.Validated 8 := by
  have h : costOK e8 panel8 E8.cap = true := by decide +kernel
  exact validated (i := 8) (M := E8.model) (s := E8.proofs) (g := E8.cap)
    E8.model_ok E8.patch_ok rfl rfl h

def panel9 : Panel := ⟨E9.patch,E9.cost⟩
theorem valid9 : panel9.Validated 9 := by
  have h : costOK e9 panel9 E9.cap = true := by decide +kernel
  exact validated (i := 9) (M := E9.model) (s := E9.proofs) (g := E9.cap)
    E9.model_ok E9.patch_ok rfl rfl h

def panel10 : Panel := ⟨E10.patch,E10.cost⟩
theorem valid10 : panel10.Validated 10 := by
  have h : costOK e10 panel10 E10.cap = true := by decide +kernel
  exact validated (i := 10) (M := E10.model) (s := E10.proofs) (g := E10.cap)
    E10.model_ok E10.patch_ok rfl rfl h

def panel11 : Panel := ⟨E11.patch,E11.cost⟩
theorem valid11 : panel11.Validated 11 := by
  have h : costOK e11 panel11 E11.cap = true := by decide +kernel
  exact validated (i := 11) (M := E11.model) (s := E11.proofs) (g := E11.cap)
    E11.model_ok E11.patch_ok rfl rfl h

def panel12 : Panel := ⟨E12.patch,E12.cost⟩
theorem valid12 : panel12.Validated 12 := by
  have h : costOK e12 panel12 E12.cap = true := by decide +kernel
  exact validated (i := 12) (M := E12.model) (s := E12.proofs) (g := E12.cap)
    E12.model_ok E12.patch_ok rfl rfl h

def panel13 : Panel := ⟨E13.patch,E13.cost⟩
theorem valid13 : panel13.Validated 13 := by
  have h : costOK e13 panel13 E13.cap = true := by decide +kernel
  exact validated (i := 13) (M := E13.model) (s := E13.proofs) (g := E13.cap)
    E13.model_ok E13.patch_ok rfl rfl h

def panel14 : Panel := ⟨E14.patch,E14.cost⟩
theorem valid14 : panel14.Validated 14 := by
  have h : costOK e14 panel14 E14.cap = true := by decide +kernel
  exact validated (i := 14) (M := E14.model) (s := E14.proofs) (g := E14.cap)
    E14.model_ok E14.patch_ok rfl rfl h

def panel15 : Panel := ⟨E15.patch,E15.cost⟩
theorem valid15 : panel15.Validated 15 := by
  have h : costOK e15 panel15 E15.cap = true := by decide +kernel
  exact validated (i := 15) (M := E15.model) (s := E15.proofs) (g := E15.cap)
    E15.model_ok E15.patch_ok rfl rfl h

def panel16 : Panel := ⟨E16.patch,E16.cost⟩
theorem valid16 : panel16.Validated 16 := by
  have h : costOK e16 panel16 E16.cap = true := by decide +kernel
  exact validated (i := 16) (M := E16.model) (s := E16.proofs) (g := E16.cap)
    E16.model_ok E16.patch_ok rfl rfl h

def panel17 : Panel := ⟨E17.patch,E17.cost⟩
theorem valid17 : panel17.Validated 17 := by
  have h : costOK e17 panel17 E17.cap = true := by decide +kernel
  exact validated (i := 17) (M := E17.model) (s := E17.proofs) (g := E17.cap)
    E17.model_ok E17.patch_ok rfl rfl h

def panel18 : Panel := ⟨E18.patch,E18.cost⟩
theorem valid18 : panel18.Validated 18 := by
  have h : costOK e18 panel18 E18.cap = true := by decide +kernel
  exact validated (i := 18) (M := E18.model) (s := E18.proofs) (g := E18.cap)
    E18.model_ok E18.patch_ok rfl rfl h

#print axioms valid8
#print axioms valid18
end Thomson18.Marked.Special
