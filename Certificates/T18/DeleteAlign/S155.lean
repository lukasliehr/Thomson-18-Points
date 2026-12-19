import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S155

/-! Forest segment 155 occupies addresses 317440 to 319487 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S155
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 317440 319488 Forest.Seg.S155.here :=
  interval Forest.Seg.S155.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S155
