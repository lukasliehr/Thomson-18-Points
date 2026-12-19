import T18.DeleteAligned
import T18.DrawingEmbedLayer18Book
import T18.DeleteSeg.S104

/-! Forest segment 104 occupies addresses 212992 to 215039 of the layer-18 bank. -/
noncomputable section
namespace Thomson18.Deletion.Images.Align.S104
open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem window : Window Generation.Layer18.dictionary 212992 215040 Forest.Seg.S104.here :=
  interval Forest.Seg.S104.words Generation.Layer18.valid (by decide +kernel)

#print axioms window
end Thomson18.Deletion.Images.Align.S104
