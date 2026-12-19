import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S189

/-! Forest segment 189 occupies addresses 387072 to 389119 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S189
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 387072 389120 Forest.Seg.S189.here :=
  interval Forest.Seg.S189.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S189
