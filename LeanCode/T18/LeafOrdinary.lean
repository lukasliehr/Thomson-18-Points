import T18.LeafAlign
import T18.LeafOrdinary000
import T18.LeafOrdinary001
import T18.LeafOrdinary002
import T18.LeafOrdinary003
namespace Thomson18.Leaf.Short
open CAP
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
noncomputable def batch : List Record := [
  Tf03bc4eced001d62.proposal,
  T0df12231afdbc99d.proposal,
  T69dd367f89cb2483.proposal,
  T3f4ed45dc4a9140e.proposal,
  T0092a4dc6983ec5b.proposal,
  Tb13e60a307e01274.proposal,
  T2683c37fb91dd294.proposal,
  Tdf9b5e0341bd8ff3.proposal,
  T1fed3241e1be0368.proposal,
  Te641c07f1e2ebde4.proposal,
  T332bb2d1152bac03.proposal,
  T65e707c3a42043fa.proposal,
  T37191fd0d2cfe9a7.proposal,
  T4d366e9b79b4d92d.proposal,
  T9fffdc5abd8c8913.proposal,
  Ta4d3cebe6960c89f.proposal,
  T1249a75b3e37f033.proposal,
  T28c64698550dfe5c.proposal,
  T4e5e7a7176d552b0.proposal,
  Tf6b92d81eb0ce5be.proposal,
  Tdb3bcd614cad263c.proposal,
  Tcffce2bcc89d938d.proposal,
  T93a0e61203d3643e.proposal,
  T6f2ae2292852687f.proposal,
  T368906ad506a30f2.proposal,
  Tba30629aa8230bac.proposal,
  T476de62514528284.proposal,
  T24f0bfcc169e5606.proposal,
  Tb48c2fff08a6abe5.proposal,
  T304014c1683d4126.proposal,
  Tc63b1d63527ed6d9.proposal,
  Tc7735be5032900eb.proposal,
  T4471bf4f94e2340c.proposal,
  Tebac232ddd677ebc.proposal,
  T8206aec96b5d4da5.proposal,
  T71cd3e53242551fa.proposal,
  T1cc2c3a2b21dc16a.proposal,
  Te41e96d539b70561.proposal,
  T0b9dba5c8ce97ab3.proposal,
  Tebd822e5dfb6c639.proposal]

theorem cons_covered {r : Record} {xs : List Record} (hr : Accepted r) (hx : Covered xs) :
    Covered (r :: xs) :=
  fun x h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ hr) (hx x)

theorem all_paid : Covered batch := (cons_covered Tf03bc4eced001d62.ok (cons_covered T0df12231afdbc99d.ok (cons_covered T69dd367f89cb2483.ok (cons_covered T3f4ed45dc4a9140e.ok (cons_covered T0092a4dc6983ec5b.ok (cons_covered Tb13e60a307e01274.ok (cons_covered T2683c37fb91dd294.ok (cons_covered Tdf9b5e0341bd8ff3.ok (cons_covered T1fed3241e1be0368.ok (cons_covered Te641c07f1e2ebde4.ok (cons_covered T332bb2d1152bac03.ok (cons_covered T65e707c3a42043fa.ok (cons_covered T37191fd0d2cfe9a7.ok (cons_covered T4d366e9b79b4d92d.ok (cons_covered T9fffdc5abd8c8913.ok (cons_covered Ta4d3cebe6960c89f.ok (cons_covered T1249a75b3e37f033.ok (cons_covered T28c64698550dfe5c.ok (cons_covered T4e5e7a7176d552b0.ok (cons_covered Tf6b92d81eb0ce5be.ok (cons_covered Tdb3bcd614cad263c.ok (cons_covered Tcffce2bcc89d938d.ok (cons_covered T93a0e61203d3643e.ok (cons_covered T6f2ae2292852687f.ok (cons_covered T368906ad506a30f2.ok (cons_covered Tba30629aa8230bac.ok (cons_covered T476de62514528284.ok (cons_covered T24f0bfcc169e5606.ok (cons_covered Tb48c2fff08a6abe5.ok (cons_covered T304014c1683d4126.ok (cons_covered Tc63b1d63527ed6d9.ok (cons_covered Tc7735be5032900eb.ok (cons_covered T4471bf4f94e2340c.ok (cons_covered Tebac232ddd677ebc.ok (cons_covered T8206aec96b5d4da5.ok (cons_covered T71cd3e53242551fa.ok (cons_covered T1cc2c3a2b21dc16a.ok (cons_covered Te41e96d539b70561.ok (cons_covered T0b9dba5c8ce97ab3.ok (cons_covered Tebd822e5dfb6c639.ok (show Covered [] from fun _ h => nomatch h)))))))))))))))))))))))))))))))))))))))))
theorem batch_matched : matched Faster.tickets batch = true := by decide +kernel
theorem stats : batch.length = 40 ∧ (batch.map Record.n).sum = 429 ∧
    (batch.map Record.key).Nodup := by decide +kernel

def Outstanding : Prop := Pending batch
theorem discharge (h : Outstanding) : Faster.IntegerPrices := finish all_paid batch_matched h
#print axioms discharge

end
end Thomson18.Leaf.Short
