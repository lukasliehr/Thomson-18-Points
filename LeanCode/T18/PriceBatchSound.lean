import T18.PriceBatchProof
import T18.PriceMatrix

/-! The small proof of the arithmetic pass specializes to the actual
graphs using the slot identity and the four-neighbour lower guard. -/
noncomputable section
namespace Thomson18.PriceBatch
open Whole

theorem table_ok : Proof.TableOK :=
  fun g h i j =>
    PriceMatrix.price_key g i j (Nat.add_le_add (Proof.degree_le h i) (Proof.degree_le h j))

theorem sound {xs : List Block} (h : Group xs) : Cover.PriceAudit xs :=
  PriceCore.sound (Proof.convert_group table_ok h)

#print axioms table_ok
#print axioms sound
end Thomson18.PriceBatch
