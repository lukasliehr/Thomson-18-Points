import T18.DeleteForestRanges
import T18.DrawingEmbedAlignment
import T18.DeleteReceipts

/-! Consume a generator's actual ordered bank. All equalities concern
the low 156-bit graph keys. The generation bank remains a parameter. -/
noncomputable section
namespace Thomson18.Deletion.Images

open Thomson18.Generation.Packed (Bank plain)
open Thomson18.Generation.Packed.Alignment (Window words)

theorem interval {bank : Bank} {lo hi : ℕ} (ws : List ℕ)
    (good : bank.good = true) (h : words bank hi ws lo = true) :
    Window bank lo hi (ws.flatMap Forest.Range.keys) :=
  Window.of_words (ws := ws) good h

theorem from_bank {bank : Bank} {n : ℕ} {keys rest : List Graph}
    (aligned : Window bank 0 n keys) (reduction : Forest.Reduction keys rest)
    (completed : Done Whole.census rest)
    (generated : Generation.Priority.Reached 18 (bank.list.map plain))
    (other : Refine.Walks Whole.census (Funded.Ordered.remaining ((bank.list.map plain).drop n))) :
    Cover.Traversal Whole.census :=
  finish_prefix reduction completed (aligned.reached generated) other

#print axioms interval
#print axioms from_bank
end Thomson18.Deletion.Images

