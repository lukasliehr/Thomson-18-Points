import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S115

/-! Forest segment 115 occupies addresses 235520 to 237567 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S115
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 235520 237568 Forest.Seg.S115.here :=
  interval Forest.Seg.S115.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S115
