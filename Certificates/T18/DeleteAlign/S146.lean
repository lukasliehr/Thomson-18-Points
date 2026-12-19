import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S146

/-! Forest segment 146 occupies addresses 299008 to 301055 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S146
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 299008 301056 Forest.Seg.S146.here :=
  interval Forest.Seg.S146.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S146
