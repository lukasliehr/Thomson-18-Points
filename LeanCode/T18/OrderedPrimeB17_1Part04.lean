import T18.OrderedPrimeB17_1Part03

namespace Thomson18.Ordered.ExactPrime
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

namespace B17_1
theorem upto1288 : Dynamic.Range catalog job 1288 := Dynamic.step (m := 1280) (n := 8) upto1280 (by decide +kernel)
theorem upto1296 : Dynamic.Range catalog job 1296 := Dynamic.step (m := 1288) (n := 8) upto1288 (by decide +kernel)
theorem upto1304 : Dynamic.Range catalog job 1304 := Dynamic.step (m := 1296) (n := 8) upto1296 (by decide +kernel)
theorem upto1312 : Dynamic.Range catalog job 1312 := Dynamic.step (m := 1304) (n := 8) upto1304 (by decide +kernel)
theorem upto1320 : Dynamic.Range catalog job 1320 := Dynamic.step (m := 1312) (n := 8) upto1312 (by decide +kernel)
theorem upto1328 : Dynamic.Range catalog job 1328 := Dynamic.step (m := 1320) (n := 8) upto1320 (by decide +kernel)
theorem upto1336 : Dynamic.Range catalog job 1336 := Dynamic.step (m := 1328) (n := 8) upto1328 (by decide +kernel)
theorem upto1344 : Dynamic.Range catalog job 1344 := Dynamic.step (m := 1336) (n := 8) upto1336 (by decide +kernel)
theorem upto1352 : Dynamic.Range catalog job 1352 := Dynamic.step (m := 1344) (n := 8) upto1344 (by decide +kernel)
theorem upto1360 : Dynamic.Range catalog job 1360 := Dynamic.step (m := 1352) (n := 8) upto1352 (by decide +kernel)
theorem upto1368 : Dynamic.Range catalog job 1368 := Dynamic.step (m := 1360) (n := 8) upto1360 (by decide +kernel)
theorem upto1376 : Dynamic.Range catalog job 1376 := Dynamic.step (m := 1368) (n := 8) upto1368 (by decide +kernel)
theorem upto1384 : Dynamic.Range catalog job 1384 := Dynamic.step (m := 1376) (n := 8) upto1376 (by decide +kernel)
theorem upto1392 : Dynamic.Range catalog job 1392 := Dynamic.step (m := 1384) (n := 8) upto1384 (by decide +kernel)
theorem upto1400 : Dynamic.Range catalog job 1400 := Dynamic.step (m := 1392) (n := 8) upto1392 (by decide +kernel)
theorem upto1408 : Dynamic.Range catalog job 1408 := Dynamic.step (m := 1400) (n := 8) upto1400 (by decide +kernel)
theorem upto1416 : Dynamic.Range catalog job 1416 := Dynamic.step (m := 1408) (n := 8) upto1408 (by decide +kernel)
theorem upto1424 : Dynamic.Range catalog job 1424 := Dynamic.step (m := 1416) (n := 8) upto1416 (by decide +kernel)
theorem upto1432 : Dynamic.Range catalog job 1432 := Dynamic.step (m := 1424) (n := 8) upto1424 (by decide +kernel)
theorem upto1440 : Dynamic.Range catalog job 1440 := Dynamic.step (m := 1432) (n := 8) upto1432 (by decide +kernel)
theorem upto1448 : Dynamic.Range catalog job 1448 := Dynamic.step (m := 1440) (n := 8) upto1440 (by decide +kernel)
theorem upto1456 : Dynamic.Range catalog job 1456 := Dynamic.step (m := 1448) (n := 8) upto1448 (by decide +kernel)
theorem upto1464 : Dynamic.Range catalog job 1464 := Dynamic.step (m := 1456) (n := 8) upto1456 (by decide +kernel)
theorem upto1472 : Dynamic.Range catalog job 1472 := Dynamic.step (m := 1464) (n := 8) upto1464 (by decide +kernel)
theorem upto1480 : Dynamic.Range catalog job 1480 := Dynamic.step (m := 1472) (n := 8) upto1472 (by decide +kernel)
theorem upto1488 : Dynamic.Range catalog job 1488 := Dynamic.step (m := 1480) (n := 8) upto1480 (by decide +kernel)
theorem upto1496 : Dynamic.Range catalog job 1496 := Dynamic.step (m := 1488) (n := 8) upto1488 (by decide +kernel)
theorem upto1504 : Dynamic.Range catalog job 1504 := Dynamic.step (m := 1496) (n := 8) upto1496 (by decide +kernel)
theorem upto1512 : Dynamic.Range catalog job 1512 := Dynamic.step (m := 1504) (n := 8) upto1504 (by decide +kernel)
theorem upto1520 : Dynamic.Range catalog job 1520 := Dynamic.step (m := 1512) (n := 8) upto1512 (by decide +kernel)
theorem upto1528 : Dynamic.Range catalog job 1528 := Dynamic.step (m := 1520) (n := 8) upto1520 (by decide +kernel)
theorem upto1536 : Dynamic.Range catalog job 1536 := Dynamic.step (m := 1528) (n := 8) upto1528 (by decide +kernel)
theorem upto1544 : Dynamic.Range catalog job 1544 := Dynamic.step (m := 1536) (n := 8) upto1536 (by decide +kernel)
theorem upto1552 : Dynamic.Range catalog job 1552 := Dynamic.step (m := 1544) (n := 8) upto1544 (by decide +kernel)
theorem upto1560 : Dynamic.Range catalog job 1560 := Dynamic.step (m := 1552) (n := 8) upto1552 (by decide +kernel)
theorem upto1564 : Dynamic.Range catalog job 1564 := Dynamic.step (m := 1560) (n := 4) upto1560 (by decide +kernel)

theorem closed : Excluded stageB17 c :=
  Dynamic.certified (D := catalog) (job := job) (n := 1564) (t := tape) (root := root)
    grid_ok shape_ok paths upto1564

#print axioms closed

end B17_1

end
end Thomson18.Ordered.ExactPrime
