import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S122

/-! Forest segment 122 occupies addresses 249856 to 251903 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S122
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 249856 251904 Forest.Seg.S122.here :=
  interval Forest.Seg.S122.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S122
