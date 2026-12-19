import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S147

/-! Forest segment 147 occupies addresses 301056 to 303103 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S147
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 301056 303104 Forest.Seg.S147.here :=
  interval Forest.Seg.S147.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S147
