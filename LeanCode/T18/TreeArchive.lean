import T18.TreeParts.Chunk50
import T18.TreeParts.Chunk51
import T18.TreeParts.Chunk52
import T18.TreeParts.Chunk53
import T18.TreeParts.Chunk54
namespace Thomson18.Tree
noncomputable section
open CAP.Enum
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000

def Checked (xs : List Ticket) : Prop := ∀ s ∈ xs, valid s = true
theorem join {xs ys : List Ticket} (h : allList valid xs = true) (k : Checked ys) :
    Checked (xs ++ ys) :=
  fun s hs => (List.mem_append.mp hs).elim ((allList_iff _ _).mp h s) (k s)

def arc55 : List Ticket := []
theorem ok55 : Checked arc55 := fun _ h => nomatch h
def arc54 : List Ticket := batch54 ++ arc55
theorem ok54 : Checked arc54 := join (xs := batch54) (ys := arc55) checked54 ok55
def arc53 : List Ticket := batch53 ++ arc54
theorem ok53 : Checked arc53 := join (xs := batch53) (ys := arc54) checked53 ok54
def arc52 : List Ticket := batch52 ++ arc53
theorem ok52 : Checked arc52 := join (xs := batch52) (ys := arc53) checked52 ok53
def arc51 : List Ticket := batch51 ++ arc52
theorem ok51 : Checked arc51 := join (xs := batch51) (ys := arc52) checked51 ok52
def arc50 : List Ticket := batch50 ++ arc51
theorem ok50 : Checked arc50 := join (xs := batch50) (ys := arc51) checked50 ok51
def arc49 : List Ticket := batch49 ++ arc50
theorem ok49 : Checked arc49 := join (xs := batch49) (ys := arc50) checked49 ok50
def arc48 : List Ticket := batch48 ++ arc49
theorem ok48 : Checked arc48 := join (xs := batch48) (ys := arc49) checked48 ok49
def arc47 : List Ticket := batch47 ++ arc48
theorem ok47 : Checked arc47 := join (xs := batch47) (ys := arc48) checked47 ok48
def arc46 : List Ticket := batch46 ++ arc47
theorem ok46 : Checked arc46 := join (xs := batch46) (ys := arc47) checked46 ok47
def arc45 : List Ticket := batch45 ++ arc46
theorem ok45 : Checked arc45 := join (xs := batch45) (ys := arc46) checked45 ok46
def arc44 : List Ticket := batch44 ++ arc45
theorem ok44 : Checked arc44 := join (xs := batch44) (ys := arc45) checked44 ok45
def arc43 : List Ticket := batch43 ++ arc44
theorem ok43 : Checked arc43 := join (xs := batch43) (ys := arc44) checked43 ok44
def arc42 : List Ticket := batch42 ++ arc43
theorem ok42 : Checked arc42 := join (xs := batch42) (ys := arc43) checked42 ok43
def arc41 : List Ticket := batch41 ++ arc42
theorem ok41 : Checked arc41 := join (xs := batch41) (ys := arc42) checked41 ok42
def arc40 : List Ticket := batch40 ++ arc41
theorem ok40 : Checked arc40 := join (xs := batch40) (ys := arc41) checked40 ok41
def arc39 : List Ticket := batch39 ++ arc40
theorem ok39 : Checked arc39 := join (xs := batch39) (ys := arc40) checked39 ok40
def arc38 : List Ticket := batch38 ++ arc39
theorem ok38 : Checked arc38 := join (xs := batch38) (ys := arc39) checked38 ok39
def arc37 : List Ticket := batch37 ++ arc38
theorem ok37 : Checked arc37 := join (xs := batch37) (ys := arc38) checked37 ok38
def arc36 : List Ticket := batch36 ++ arc37
theorem ok36 : Checked arc36 := join (xs := batch36) (ys := arc37) checked36 ok37
def arc35 : List Ticket := batch35 ++ arc36
theorem ok35 : Checked arc35 := join (xs := batch35) (ys := arc36) checked35 ok36
def arc34 : List Ticket := batch34 ++ arc35
theorem ok34 : Checked arc34 := join (xs := batch34) (ys := arc35) checked34 ok35
def arc33 : List Ticket := batch33 ++ arc34
theorem ok33 : Checked arc33 := join (xs := batch33) (ys := arc34) checked33 ok34
def arc32 : List Ticket := batch32 ++ arc33
theorem ok32 : Checked arc32 := join (xs := batch32) (ys := arc33) checked32 ok33
def arc31 : List Ticket := batch31 ++ arc32
theorem ok31 : Checked arc31 := join (xs := batch31) (ys := arc32) checked31 ok32
def arc30 : List Ticket := batch30 ++ arc31
theorem ok30 : Checked arc30 := join (xs := batch30) (ys := arc31) checked30 ok31
def arc29 : List Ticket := batch29 ++ arc30
theorem ok29 : Checked arc29 := join (xs := batch29) (ys := arc30) checked29 ok30
def arc28 : List Ticket := batch28 ++ arc29
theorem ok28 : Checked arc28 := join (xs := batch28) (ys := arc29) checked28 ok29
def arc27 : List Ticket := batch27 ++ arc28
theorem ok27 : Checked arc27 := join (xs := batch27) (ys := arc28) checked27 ok28
def arc26 : List Ticket := batch26 ++ arc27
theorem ok26 : Checked arc26 := join (xs := batch26) (ys := arc27) checked26 ok27
def arc25 : List Ticket := batch25 ++ arc26
theorem ok25 : Checked arc25 := join (xs := batch25) (ys := arc26) checked25 ok26
def arc24 : List Ticket := batch24 ++ arc25
theorem ok24 : Checked arc24 := join (xs := batch24) (ys := arc25) checked24 ok25
def arc23 : List Ticket := batch23 ++ arc24
theorem ok23 : Checked arc23 := join (xs := batch23) (ys := arc24) checked23 ok24
def arc22 : List Ticket := batch22 ++ arc23
theorem ok22 : Checked arc22 := join (xs := batch22) (ys := arc23) checked22 ok23
def arc21 : List Ticket := batch21 ++ arc22
theorem ok21 : Checked arc21 := join (xs := batch21) (ys := arc22) checked21 ok22
def arc20 : List Ticket := batch20 ++ arc21
theorem ok20 : Checked arc20 := join (xs := batch20) (ys := arc21) checked20 ok21
def arc19 : List Ticket := batch19 ++ arc20
theorem ok19 : Checked arc19 := join (xs := batch19) (ys := arc20) checked19 ok20
def arc18 : List Ticket := batch18 ++ arc19
theorem ok18 : Checked arc18 := join (xs := batch18) (ys := arc19) checked18 ok19
def arc17 : List Ticket := batch17 ++ arc18
theorem ok17 : Checked arc17 := join (xs := batch17) (ys := arc18) checked17 ok18
def arc16 : List Ticket := batch16 ++ arc17
theorem ok16 : Checked arc16 := join (xs := batch16) (ys := arc17) checked16 ok17
def arc15 : List Ticket := batch15 ++ arc16
theorem ok15 : Checked arc15 := join (xs := batch15) (ys := arc16) checked15 ok16
def arc14 : List Ticket := batch14 ++ arc15
theorem ok14 : Checked arc14 := join (xs := batch14) (ys := arc15) checked14 ok15
def arc13 : List Ticket := batch13 ++ arc14
theorem ok13 : Checked arc13 := join (xs := batch13) (ys := arc14) checked13 ok14
def arc12 : List Ticket := batch12 ++ arc13
theorem ok12 : Checked arc12 := join (xs := batch12) (ys := arc13) checked12 ok13
def arc11 : List Ticket := batch11 ++ arc12
theorem ok11 : Checked arc11 := join (xs := batch11) (ys := arc12) checked11 ok12
def arc10 : List Ticket := batch10 ++ arc11
theorem ok10 : Checked arc10 := join (xs := batch10) (ys := arc11) checked10 ok11
def arc9 : List Ticket := batch9 ++ arc10
theorem ok9 : Checked arc9 := join (xs := batch9) (ys := arc10) checked9 ok10
def arc8 : List Ticket := batch8 ++ arc9
theorem ok8 : Checked arc8 := join (xs := batch8) (ys := arc9) checked8 ok9
def arc7 : List Ticket := batch7 ++ arc8
theorem ok7 : Checked arc7 := join (xs := batch7) (ys := arc8) checked7 ok8
def arc6 : List Ticket := batch6 ++ arc7
theorem ok6 : Checked arc6 := join (xs := batch6) (ys := arc7) checked6 ok7
def arc5 : List Ticket := batch5 ++ arc6
theorem ok5 : Checked arc5 := join (xs := batch5) (ys := arc6) checked5 ok6
def arc4 : List Ticket := batch4 ++ arc5
theorem ok4 : Checked arc4 := join (xs := batch4) (ys := arc5) checked4 ok5
def arc3 : List Ticket := batch3 ++ arc4
theorem ok3 : Checked arc3 := join (xs := batch3) (ys := arc4) checked3 ok4
def arc2 : List Ticket := batch2 ++ arc3
theorem ok2 : Checked arc2 := join (xs := batch2) (ys := arc3) checked2 ok3
def arc1 : List Ticket := batch1 ++ arc2
theorem ok1 : Checked arc1 := join (xs := batch1) (ys := arc2) checked1 ok2
def arc0 : List Ticket := batch0 ++ arc1
theorem ok0 : Checked arc0 := join (xs := batch0) (ys := arc1) checked0 ok1
def archive := arc0
theorem archive_valid : Checked archive := ok0

end
end Thomson18.Tree
