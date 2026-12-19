import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S142

/-! Forest segment 142 occupies addresses 290816 to 292863 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S142
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 290816 292864 Forest.Seg.S142.here :=
  interval Forest.Seg.S142.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S142
