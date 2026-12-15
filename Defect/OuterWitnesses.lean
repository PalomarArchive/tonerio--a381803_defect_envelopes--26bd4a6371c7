module

public import Defect.SpectrumRecords

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace Spectrum.Records
open Arithmetic (Order Tests Residue certifyOrder)

theorem ord_3_7_6 : Order 3 7 6 := by
  have h0 := Residue.one 3 7
  have h1 : Residue 3 7 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 7 3 6 := h1.bit (t:=3) rfl
  have h6 : Residue 3 7 6 1 := h3.sq (t:=5) rfl
  have f2 : Tests 3 7 6 2 := Tests.leaf primeTwo.arith (t:=3) rfl
    (h3.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 7 2 2 := h1.sq (t:=1) rfl
  have f3 : Tests 3 7 6 3 := Tests.leaf primeThree.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h6 (f2.pair f3)

theorem prime_7 : Prime 7 := lucas (a:=3) (k:=6) (by decide) rfl ord_3_7_6

theorem ord_41_421_420 : Order 41 421 420 := by
  have h0 := Residue.one 41 421
  have h1 : Residue 41 421 1 41 := h0.bit (t:=0) rfl
  have h3 : Residue 41 421 3 298 := h1.bit (t:=163) rfl
  have h6 : Residue 41 421 6 394 := h3.sq (t:=210) rfl
  have h13 : Residue 41 421 13 419 := h6.bit (t:=15117) rfl
  have h26 : Residue 41 421 26 4 := h13.sq (t:=417) rfl
  have h52 : Residue 41 421 52 16 := h26.sq (t:=0) rfl
  have h105 : Residue 41 421 105 392 := h52.bit (t:=24) rfl
  have h210 : Residue 41 421 210 420 := h105.sq (t:=364) rfl
  have h420 : Residue 41 421 420 1 := h210.sq (t:=419) rfl
  have f2 : Tests 41 421 420 2 := Tests.leaf primeTwo.arith (t:=210) rfl
    (h210.miss (by decide) (by decide) (by decide))
  have h2 : Residue 41 421 2 418 := h1.sq (t:=3) rfl
  have h4 : Residue 41 421 4 9 := h2.sq (t:=415) rfl
  have h8 : Residue 41 421 8 81 := h4.sq (t:=0) rfl
  have h17 : Residue 41 421 17 403 := h8.bit (t:=638) rfl
  have h35 : Residue 41 421 35 233 := h17.bit (t:=15816) rfl
  have h70 : Residue 41 421 70 401 := h35.sq (t:=128) rfl
  have h140 : Residue 41 421 140 400 := h70.sq (t:=381) rfl
  have f3 : Tests 41 421 420 3 := Tests.leaf primeThree.arith (t:=140) rfl
    (h140.miss (by decide) (by decide) (by decide))
  have h5 : Residue 41 421 5 369 := h2.bit (t:=17015) rfl
  have h10 : Residue 41 421 10 178 := h5.sq (t:=323) rfl
  have h21 : Residue 41 421 21 259 := h10.bit (t:=3085) rfl
  have h42 : Residue 41 421 42 142 := h21.sq (t:=159) rfl
  have h84 : Residue 41 421 84 377 := h42.sq (t:=47) rfl
  have f5 : Tests 41 421 420 5 := Tests.leaf five_prime.arith (t:=84) rfl
    (h84.miss (by decide) (by decide) (by decide))
  have h7 : Residue 41 421 7 156 := h3.bit (t:=8648) rfl
  have h15 : Residue 41 421 15 6 := h7.bit (t:=2370) rfl
  have h30 : Residue 41 421 30 36 := h15.sq (t:=0) rfl
  have h60 : Residue 41 421 60 33 := h30.sq (t:=3) rfl
  have f7 : Tests 41 421 420 7 := Tests.leaf prime_7.arith (t:=60) rfl
    (h60.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h420 ((f2.pair f2).pair (f3.pair (f5.pair f7)))

theorem prime_421 : Prime 421 := lucas (a:=41) (k:=420) (by decide) rfl ord_41_421_420

theorem ord_421_41_40 : Order 421 41 40 := by
  have h0 := Residue.one 421 41
  have h1 : Residue 421 41 1 11 := h0.bit (t:=10) rfl
  have h2 : Residue 421 41 2 39 := h1.sq (t:=2) rfl
  have h5 : Residue 421 41 5 3 := h2.bit (t:=15618) rfl
  have h10 : Residue 421 41 10 9 := h5.sq (t:=0) rfl
  have h20 : Residue 421 41 20 40 := h10.sq (t:=1) rfl
  have h40 : Residue 421 41 40 1 := h20.sq (t:=39) rfl
  have f2 : Tests 421 41 40 2 := Tests.leaf primeTwo.arith (t:=20) rfl
    (h20.miss (by decide) (by decide) (by decide))
  have h4 : Residue 421 41 4 4 := h2.sq (t:=37) rfl
  have h8 : Residue 421 41 8 16 := h4.sq (t:=0) rfl
  have f5 : Tests 421 41 40 5 := Tests.leaf five_prime.arith (t:=8) rfl
    (h8.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h40 ((f2.pair f2).pair (f2.pair f5))

theorem prime_41 : Prime 41 := lucas (a:=421) (k:=40) (by decide) rfl ord_421_41_40

theorem ord_41_177241_176820 : Order 41 177241 176820 := by
  have h0 := Residue.one 41 177241
  have h1 : Residue 41 177241 1 41 := h0.bit (t:=0) rfl
  have h2 : Residue 41 177241 2 1681 := h1.sq (t:=0) rfl
  have h5 : Residue 41 177241 5 117828 := h2.bit (t:=653) rfl
  have h10 : Residue 41 177241 10 150054 := h5.sq (t:=78330) rfl
  have h21 : Residue 41 177241 21 140031 := h10.bit (t:=5208525) rfl
  have h43 : Residue 41 177241 43 137174 := h21.bit (t:=4535947) rfl
  have h86 : Residue 41 177241 86 92752 := h43.sq (t:=106164) rfl
  have h172 : Residue 41 177241 172 9846 := h86.sq (t:=48538) rfl
  have h345 : Residue 41 177241 345 62931 := h172.bit (t:=22425) rfl
  have h690 : Residue 41 177241 690 37857 := h345.sq (t:=22344) rfl
  have h1381 : Residue 41 177241 1381 136848 := h690.bit (t:=331521) rfl
  have h2762 : Residue 41 177241 2762 91044 := h1381.sq (t:=105660) rfl
  have h5525 : Residue 41 177241 5525 69854 := h2762.bit (t:=1917442) rfl
  have h11051 : Residue 41 177241 11051 105555 := h5525.bit (t:=1128761) rfl
  have h22102 : Residue 41 177241 22102 134283 := h11051.sq (t:=62862) rfl
  have h44205 : Residue 41 177241 44205 165003 := h22102.bit (t:=4171206) rfl
  have h88410 : Residue 41 177241 88410 177240 := h44205.sq (t:=153609) rfl
  have h176820 : Residue 41 177241 176820 1 := h88410.sq (t:=177239) rfl
  have f2 : Tests 41 177241 176820 2 := Tests.leaf primeTwo.arith (t:=88410) rfl
    (h88410.miss (by decide) (by decide) (by decide))
  have h3 : Residue 41 177241 3 68921 := h1.bit (t:=0) rfl
  have h7 : Residue 41 177241 7 90671 := h3.bit (t:=1098810) rfl
  have h14 : Residue 41 177241 14 83697 := h7.sq (t:=46384) rfl
  have h28 : Residue 41 177241 28 91766 := h14.sq (t:=39523) rfl
  have h57 : Residue 41 177241 57 89262 := h28.bit (t:=1947974) rfl
  have h115 : Residue 41 177241 115 167448 := h57.bit (t:=1843116) rfl
  have h230 : Residue 41 177241 230 15468 := h115.sq (t:=158196) rfl
  have h460 : Residue 41 177241 460 160915 := h230.sq (t:=1349) rfl
  have h920 : Residue 41 177241 920 145053 := h460.sq (t:=146092) rfl
  have h1841 : Residue 41 177241 1841 119598 := h920.bit (t:=4867131) rfl
  have h3683 : Residue 41 177241 3683 1507 := h1841.bit (t:=3308777) rfl
  have h7367 : Residue 41 177241 7367 61484 := h3683.bit (t:=525) rfl
  have h14735 : Residue 41 177241 14735 166949 := h7367.bit (t:=874467) rfl
  have h29470 : Residue 41 177241 29470 112387 := h14735.sq (t:=157254) rfl
  have h58940 : Residue 41 177241 58940 112386 := h29470.sq (t:=71263) rfl
  have f3 : Tests 41 177241 176820 3 := Tests.leaf primeThree.arith (t:=58940) rfl
    (h58940.miss (by decide) (by decide) (by decide))
  have h4 : Residue 41 177241 4 167146 := h2.sq (t:=15) rfl
  have h8 : Residue 41 177241 8 172691 := h4.sq (t:=157625) rfl
  have h17 : Residue 41 177241 17 172592 := h8.bit (t:=6898569) rfl
  have h34 : Residue 41 177241 34 167040 := h17.sq (t:=168064) rfl
  have h69 : Residue 41 177241 69 108330 := h34.bit (t:=6454470) rfl
  have h138 : Residue 41 177241 138 85049 := h69.sq (t:=66211) rfl
  have h276 : Residue 41 177241 276 127191 := h138.sq (t:=40810) rfl
  have h552 : Residue 41 177241 552 55447 := h276.sq (t:=91274) rfl
  have h1105 : Residue 41 177241 1105 148476 := h552.bit (t:=711173) rfl
  have h2210 : Residue 41 177241 2210 64237 := h1105.sq (t:=124379) rfl
  have h4420 : Residue 41 177241 4420 44448 := h2210.sq (t:=23281) rfl
  have h8841 : Residue 41 177241 8841 57936 := h4420.bit (t:=457008) rfl
  have h17682 : Residue 41 177241 17682 167279 := h8841.sq (t:=18937) rfl
  have h35364 : Residue 41 177241 35364 163725 := h17682.sq (t:=157876) rfl
  have f5 : Tests 41 177241 176820 5 := Tests.leaf five_prime.arith (t:=35364) rfl
    (h35364.miss (by decide) (by decide) (by decide))
  have h6 : Residue 41 177241 6 45441 := h3.sq (t:=26800) rfl
  have h12 : Residue 41 177241 12 26831 := h6.sq (t:=11650) rfl
  have h24 : Residue 41 177241 24 126860 := h12.sq (t:=4061) rfl
  have h49 : Residue 41 177241 49 112246 := h24.bit (t:=3722794) rfl
  have h98 : Residue 41 177241 98 165272 := h49.sq (t:=71084) rfl
  have h197 : Residue 41 177241 197 123143 := h98.bit (t:=6318561) rfl
  have h394 : Residue 41 177241 394 167453 := h197.sq (t:=85556) rfl
  have h789 : Residue 41 177241 789 164903 := h394.bit (t:=6486426) rfl
  have h1578 : Residue 41 177241 1578 153466 := h789.sq (t:=153423) rfl
  have h3157 : Residue 41 177241 3157 128670 := h1578.bit (t:=5448086) rfl
  have h6315 : Residue 41 177241 6315 156197 := h3157.bit (t:=3829783) rfl
  have h12630 : Residue 41 177241 12630 101918 := h6315.sq (t:=137651) rfl
  have h25260 : Residue 41 177241 25260 69919 := h12630.sq (t:=58605) rfl
  have f7 : Tests 41 177241 176820 7 := Tests.leaf prime_7.arith (t:=25260) rfl
    (h25260.miss (by decide) (by decide) (by decide))
  have h13 : Residue 41 177241 13 36625 := h6.bit (t:=477656) rfl
  have h26 : Residue 41 177241 26 30737 := h13.sq (t:=7568) rfl
  have h52 : Residue 41 177241 52 68639 := h26.sq (t:=5330) rfl
  have h105 : Residue 41 177241 105 5444 := h52.bit (t:=1089837) rfl
  have h210 : Residue 41 177241 210 37889 := h105.sq (t:=167) rfl
  have h420 : Residue 41 177241 420 101462 := h210.sq (t:=8099) rfl
  have f421 : Tests 41 177241 176820 421 := Tests.leaf prime_421.arith (t:=420) rfl
    (h420.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h176820 ((f2.pair (f2.pair f3)).pair (f5.pair (f7.pair f421)))

theorem hit_7266881 : Preimage 16799 7266881 :=
  ray_pin (a:=420) (b:=40) (k:=40) prime_421 prime_41 (by decide) rfl rfl
    ord_41_177241_176820 ord_421_41_40 rfl rfl (by decide)

theorem ord_2_29_28 : Order 2 29 28 := by
  have h0 := Residue.one 2 29
  have h1 : Residue 2 29 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 29 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 29 7 12 := h3.bit (t:=4) rfl
  have h14 : Residue 2 29 14 28 := h7.sq (t:=4) rfl
  have h28 : Residue 2 29 28 1 := h14.sq (t:=27) rfl
  have f2 : Tests 2 29 28 2 := Tests.leaf primeTwo.arith (t:=14) rfl
    (h14.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 29 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 29 4 16 := h2.sq (t:=0) rfl
  have f7 : Tests 2 29 28 7 := Tests.leaf prime_7.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h28 (f2.pair (f2.pair f7))

theorem prime_29 : Prime 29 := lucas (a:=2) (k:=28) (by decide) rfl ord_2_29_28

theorem ord_3_233_232 : Order 3 233 232 := by
  have h0 := Residue.one 3 233
  have h1 : Residue 3 233 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 233 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 233 7 90 := h3.bit (t:=9) rfl
  have h14 : Residue 3 233 14 178 := h7.sq (t:=34) rfl
  have h29 : Residue 3 233 29 221 := h14.bit (t:=407) rfl
  have h58 : Residue 3 233 58 144 := h29.sq (t:=209) rfl
  have h116 : Residue 3 233 116 232 := h58.sq (t:=88) rfl
  have h232 : Residue 3 233 232 1 := h116.sq (t:=231) rfl
  have f2 : Tests 3 233 232 2 := Tests.leaf primeTwo.arith (t:=116) rfl
    (h116.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 233 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 233 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 233 8 37 := h4.sq (t:=28) rfl
  have f29 : Tests 3 233 232 29 := Tests.leaf prime_29.arith (t:=8) rfl
    (h8.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h232 ((f2.pair f2).pair (f2.pair f29))

theorem prime_233 : Prime 233 := lucas (a:=3) (k:=232) (by decide) rfl ord_3_233_232

theorem ord_37_467_466 : Order 37 467 466 := by
  have h0 := Residue.one 37 467
  have h1 : Residue 37 467 1 37 := h0.bit (t:=0) rfl
  have h3 : Residue 37 467 3 217 := h1.bit (t:=108) rfl
  have h7 : Residue 37 467 7 383 := h3.bit (t:=3730) rfl
  have h14 : Residue 37 467 14 51 := h7.sq (t:=314) rfl
  have h29 : Residue 37 467 29 35 := h14.bit (t:=206) rfl
  have h58 : Residue 37 467 58 291 := h29.sq (t:=2) rfl
  have h116 : Residue 37 467 116 154 := h58.sq (t:=181) rfl
  have h233 : Residue 37 467 233 466 := h116.bit (t:=1878) rfl
  have h466 : Residue 37 467 466 1 := h233.sq (t:=465) rfl
  have f2 : Tests 37 467 466 2 := Tests.leaf primeTwo.arith (t:=233) rfl
    (h233.miss (by decide) (by decide) (by decide))
  have h2 : Residue 37 467 2 435 := h1.sq (t:=2) rfl
  have f233 : Tests 37 467 466 233 := Tests.leaf prime_233.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h466 (f2.pair f233)

theorem prime_467 : Prime 467 := lucas (a:=37) (k:=466) (by decide) rfl ord_37_467_466

theorem ord_2_37_36 : Order 2 37 36 := by
  have h0 := Residue.one 2 37
  have h1 : Residue 2 37 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 37 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 37 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 37 9 31 := h4.bit (t:=13) rfl
  have h18 : Residue 2 37 18 36 := h9.sq (t:=25) rfl
  have h36 : Residue 2 37 36 1 := h18.sq (t:=35) rfl
  have f2 : Tests 2 37 36 2 := Tests.leaf primeTwo.arith (t:=18) rfl
    (h18.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 37 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 37 6 27 := h3.sq (t:=1) rfl
  have h12 : Residue 2 37 12 26 := h6.sq (t:=19) rfl
  have f3 : Tests 2 37 36 3 := Tests.leaf primeThree.arith (t:=12) rfl
    (h12.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h36 ((f2.pair f2).pair (f3.pair f3))

theorem prime_37 : Prime 37 := lucas (a:=2) (k:=36) (by decide) rfl ord_2_37_36

theorem ord_467_37_12 : Order 467 37 12 := by
  have h0 := Residue.one 467 37
  have h1 : Residue 467 37 1 23 := h0.bit (t:=12) rfl
  have h3 : Residue 467 37 3 31 := h1.bit (t:=6676) rfl
  have h6 : Residue 467 37 6 36 := h3.sq (t:=25) rfl
  have h12 : Residue 467 37 12 1 := h6.sq (t:=35) rfl
  have f2 : Tests 467 37 12 2 := Tests.leaf primeTwo.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  have h2 : Residue 467 37 2 11 := h1.sq (t:=14) rfl
  have h4 : Residue 467 37 4 10 := h2.sq (t:=3) rfl
  have f3 : Tests 467 37 12 3 := Tests.leaf primeThree.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h12 (f2.pair (f2.pair f3))

theorem ord_37_218089_217622 : Order 37 218089 217622 := by
  have h0 := Residue.one 37 218089
  have h1 : Residue 37 218089 1 37 := h0.bit (t:=0) rfl
  have h3 : Residue 37 218089 3 50653 := h1.bit (t:=0) rfl
  have h6 : Residue 37 218089 6 127413 := h3.sq (t:=11764) rfl
  have h13 : Residue 37 218089 13 179342 := h6.bit (t:=2754199) rfl
  have h26 : Residue 37 218089 26 5333 := h13.sq (t:=147479) rfl
  have h53 : Residue 37 218089 53 33468 := h26.bit (t:=4825) rfl
  have h106 : Residue 37 218089 106 1920 := h53.sq (t:=5136) rfl
  have h212 : Residue 37 218089 212 196976 := h106.sq (t:=16) rfl
  have h425 : Residue 37 218089 425 93828 := h212.bit (t:=6582556) rfl
  have h850 : Residue 37 218089 850 94921 := h425.sq (t:=40367) rfl
  have h1700 : Residue 37 218089 1700 85384 := h850.sq (t:=41313) rfl
  have h3400 : Residue 37 218089 3400 148364 := h1700.sq (t:=33428) rfl
  have h6800 : Residue 37 218089 6800 153726 := h3400.sq (t:=100930) rfl
  have h13601 : Residue 37 218089 13601 41007 := h6800.bit (t:=4009245) rfl
  have h27202 : Residue 37 218089 27202 107859 := h13601.sq (t:=7710) rfl
  have h54405 : Residue 37 218089 54405 40475 := h27202.bit (t:=1973698) rfl
  have h108811 : Residue 37 218089 108811 218088 := h54405.bit (t:=277933) rfl
  have h217622 : Residue 37 218089 217622 1 := h108811.sq (t:=218087) rfl
  have f2 : Tests 37 218089 217622 2 := Tests.leaf primeTwo.arith (t:=108811) rfl
    (h108811.miss (by decide) (by decide) (by decide))
  have h7 : Residue 37 218089 7 134412 := h3.bit (t:=435289) rfl
  have h14 : Residue 37 218089 14 92984 := h7.sq (t:=82840) rfl
  have h29 : Residue 37 218089 29 138267 := h14.bit (t:=1466845) rfl
  have h58 : Residue 37 218089 58 81549 := h29.sq (t:=87660) rfl
  have h116 : Residue 37 218089 116 51524 := h58.sq (t:=30493) rfl
  have h233 : Residue 37 218089 233 66780 := h116.bit (t:=450388) rfl
  have h467 : Residue 37 218089 467 74290 := h233.bit (t:=756590) rfl
  have h934 : Residue 37 218089 934 43866 := h467.sq (t:=25306) rfl
  have f233 : Tests 37 218089 217622 233 := Tests.leaf prime_233.arith (t:=934) rfl
    (h934.miss (by decide) (by decide) (by decide))
  have h466 : Residue 37 218089 466 84528 := h233.sq (t:=20448) rfl
  have f467 : Tests 37 218089 217622 467 := Tests.leaf prime_467.arith (t:=466) rfl
    (h466.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h217622 (f2.pair (f233.pair f467))

theorem hit_8069293 : Preimage 16799 8069293 :=
  ray_pin (a:=466) (b:=36) (k:=12) prime_467 prime_37 (by decide) rfl rfl
    ord_37_218089_217622 ord_467_37_12 rfl rfl (by decide)

theorem ord_29_601_600 : Order 29 601 600 := by
  have h0 := Residue.one 29 601
  have h1 : Residue 29 601 1 29 := h0.bit (t:=0) rfl
  have h2 : Residue 29 601 2 240 := h1.sq (t:=1) rfl
  have h4 : Residue 29 601 4 505 := h2.sq (t:=95) rfl
  have h9 : Residue 29 601 9 420 := h4.bit (t:=12305) rfl
  have h18 : Residue 29 601 18 307 := h9.sq (t:=293) rfl
  have h37 : Residue 29 601 37 474 := h18.bit (t:=4547) rfl
  have h75 : Residue 29 601 75 163 := h37.bit (t:=10841) rfl
  have h150 : Residue 29 601 150 125 := h75.sq (t:=44) rfl
  have h300 : Residue 29 601 300 600 := h150.sq (t:=25) rfl
  have h600 : Residue 29 601 600 1 := h300.sq (t:=599) rfl
  have f2 : Tests 29 601 600 2 := Tests.leaf primeTwo.arith (t:=300) rfl
    (h300.miss (by decide) (by decide) (by decide))
  have h3 : Residue 29 601 3 349 := h1.bit (t:=40) rfl
  have h6 : Residue 29 601 6 399 := h3.sq (t:=202) rfl
  have h12 : Residue 29 601 12 537 := h6.sq (t:=264) rfl
  have h25 : Residue 29 601 25 387 := h12.bit (t:=13914) rfl
  have h50 : Residue 29 601 50 120 := h25.sq (t:=249) rfl
  have h100 : Residue 29 601 100 577 := h50.sq (t:=23) rfl
  have h200 : Residue 29 601 200 576 := h100.sq (t:=553) rfl
  have f3 : Tests 29 601 600 3 := Tests.leaf primeThree.arith (t:=200) rfl
    (h200.miss (by decide) (by decide) (by decide))
  have h7 : Residue 29 601 7 152 := h3.bit (t:=5877) rfl
  have h15 : Residue 29 601 15 502 := h7.bit (t:=1114) rfl
  have h30 : Residue 29 601 30 185 := h15.sq (t:=419) rfl
  have h60 : Residue 29 601 60 569 := h30.sq (t:=56) rfl
  have h120 : Residue 29 601 120 423 := h60.sq (t:=538) rfl
  have f5 : Tests 29 601 600 5 := Tests.leaf five_prime.arith (t:=120) rfl
    (h120.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h600 ((f2.pair (f2.pair f2)).pair (f3.pair (f5.pair f5)))

theorem prime_601 : Prime 601 := lucas (a:=29) (k:=600) (by decide) rfl ord_29_601_600

theorem ord_601_29_28 : Order 601 29 28 := by
  have h0 := Residue.one 601 29
  have h1 : Residue 601 29 1 21 := h0.bit (t:=20) rfl
  have h3 : Residue 601 29 3 10 := h1.bit (t:=9139) rfl
  have h7 : Residue 601 29 7 12 := h3.bit (t:=2072) rfl
  have h14 : Residue 601 29 14 28 := h7.sq (t:=4) rfl
  have h28 : Residue 601 29 28 1 := h14.sq (t:=27) rfl
  have f2 : Tests 601 29 28 2 := Tests.leaf primeTwo.arith (t:=14) rfl
    (h14.miss (by decide) (by decide) (by decide))
  have h2 : Residue 601 29 2 6 := h1.sq (t:=15) rfl
  have h4 : Residue 601 29 4 7 := h2.sq (t:=1) rfl
  have f7 : Tests 601 29 28 7 := Tests.leaf prime_7.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h28 (f2.pair (f2.pair f7))

theorem ord_29_361201_360600 : Order 29 361201 360600 := by
  have h0 := Residue.one 29 361201
  have h1 : Residue 29 361201 1 29 := h0.bit (t:=0) rfl
  have h2 : Residue 29 361201 2 841 := h1.sq (t:=0) rfl
  have h5 : Residue 29 361201 5 283893 := h2.bit (t:=56) rfl
  have h11 : Residue 29 361201 11 230015 := h5.bit (t:=6470806) rfl
  have h22 : Residue 29 361201 22 344951 := h11.sq (t:=146474) rfl
  have h44 : Residue 29 361201 44 24569 := h22.sq (t:=329432) rfl
  have h88 : Residue 29 361201 88 68890 := h44.sq (t:=1671) rfl
  have h176 : Residue 29 361201 176 12161 := h88.sq (t:=13139) rfl
  have h352 : Residue 29 361201 352 158712 := h176.sq (t:=409) rfl
  have h704 : Residue 29 361201 704 63606 := h352.sq (t:=69738) rfl
  have h1408 : Residue 29 361201 1408 272036 := h704.sq (t:=11200) rfl
  have h2817 : Residue 29 361201 2817 58406 := h1408.bit (t:=5941578) rfl
  have h5634 : Residue 29 361201 5634 78592 := h2817.sq (t:=9444) rfl
  have h11268 : Residue 29 361201 11268 165364 := h5634.sq (t:=17100) rfl
  have h22537 : Residue 29 361201 22537 222497 := h11268.bit (t:=2195487) rfl
  have h45075 : Residue 29 361201 45075 37425 := h22537.bit (t:=3974636) rfl
  have h90150 : Residue 29 361201 90150 254348 := h45075.sq (t:=3877) rfl
  have h180300 : Residue 29 361201 180300 361200 := h90150.sq (t:=179104) rfl
  have h360600 : Residue 29 361201 360600 1 := h180300.sq (t:=361199) rfl
  have f2 : Tests 29 361201 360600 2 := Tests.leaf primeTwo.arith (t:=180300) rfl
    (h180300.miss (by decide) (by decide) (by decide))
  have h3 : Residue 29 361201 3 24389 := h1.bit (t:=0) rfl
  have h7 : Residue 29 361201 7 152 := h3.bit (t:=47757) rfl
  have h14 : Residue 29 361201 14 23104 := h7.sq (t:=0) rfl
  have h29 : Residue 29 361201 29 58407 := h14.bit (t:=42857) rfl
  have h58 : Residue 29 361201 58 195405 := h29.sq (t:=9444) rfl
  have h117 : Residue 29 361201 117 240291 := h58.bit (t:=3065634) rfl
  have h234 : Residue 29 361201 234 340027 := h117.sq (t:=159854) rfl
  have h469 : Residue 29 361201 469 18808 := h234.bit (t:=9282733) rfl
  have h939 : Residue 29 361201 939 15455 := h469.bit (t:=28401) rfl
  have h1878 : Residue 29 361201 1878 103164 := h939.sq (t:=661) rfl
  have h3756 : Residue 29 361201 3756 23431 := h1878.sq (t:=29465) rfl
  have h7512 : Residue 29 361201 7512 347442 := h3756.sq (t:=1519) rfl
  have h15025 : Residue 29 361201 15025 98350 := h7512.bit (t:=9692006) rfl
  have h30050 : Residue 29 361201 30050 120921 := h15025.sq (t:=26779) rfl
  have h60100 : Residue 29 361201 60100 110560 := h30050.sq (t:=40481) rfl
  have h120200 : Residue 29 361201 120200 110559 := h60100.sq (t:=33841) rfl
  have f3 : Tests 29 361201 360600 3 := Tests.leaf primeThree.arith (t:=120200) rfl
    (h120200.miss (by decide) (by decide) (by decide))
  have h4 : Residue 29 361201 4 346080 := h2.sq (t:=1) rfl
  have h8 : Residue 29 361201 8 4408 := h4.sq (t:=331592) rfl
  have h17 : Residue 29 361201 17 9896 := h8.bit (t:=1560) rfl
  have h35 : Residue 29 361201 35 231402 := h17.bit (t:=7862) rfl
  have h70 : Residue 29 361201 70 282158 := h35.sq (t:=148246) rfl
  have h140 : Residue 29 361201 140 102152 := h70.sq (t:=220412) rfl
  have h281 : Residue 29 361201 281 259412 := h140.bit (t:=837804) rfl
  have h563 : Residue 29 361201 563 351249 := h281.bit (t:=5402927) rfl
  have h1126 : Residue 29 361201 1126 73230 := h563.sq (t:=341571) rfl
  have h2253 : Residue 29 361201 2253 179947 := h1126.bit (t:=430553) rfl
  have h4507 : Residue 29 361201 4507 13671 := h2253.bit (t:=2599790) rfl
  have h9015 : Residue 29 361201 9015 169984 := h4507.bit (t:=15005) rfl
  have h18030 : Residue 29 361201 18030 286261 := h9015.sq (t:=79995) rfl
  have h36060 : Residue 29 361201 36060 50452 := h18030.sq (t:=226869) rfl
  have h72120 : Residue 29 361201 72120 20857 := h36060.sq (t:=7047) rfl
  have f5 : Tests 29 361201 360600 5 := Tests.leaf five_prime.arith (t:=72120) rfl
    (h72120.miss (by decide) (by decide) (by decide))
  have h9 : Residue 29 361201 9 127832 := h4.bit (t:=9616168) rfl
  have h18 : Residue 29 361201 18 286984 := h9.sq (t:=45240) rfl
  have h37 : Residue 29 361201 37 282944 := h18.bit (t:=6612480) rfl
  have h75 : Residue 29 361201 75 218927 := h37.bit (t:=6427617) rfl
  have h150 : Residue 29 361201 150 187036 := h75.sq (t:=132693) rfl
  have h300 : Residue 29 361201 300 148446 := h150.sq (t:=96850) rfl
  have h600 : Residue 29 361201 600 64308 := h300.sq (t:=61008) rfl
  have f601 : Tests 29 361201 360600 601 := Tests.leaf prime_601.arith (t:=600) rfl
    (h600.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h360600 ((f2.pair (f2.pair f2)).pair ((f3.pair f5).pair (f5.pair f601)))

theorem hit_10474829 : Preimage 16799 10474829 :=
  ray_pin (a:=600) (b:=28) (k:=28) prime_601 prime_29 (by decide) rfl rfl
    ord_29_361201_360600 ord_601_29_28 rfl rfl (by decide)

theorem ord_17_1051_1050 : Order 17 1051 1050 := by
  have h0 := Residue.one 17 1051
  have h1 : Residue 17 1051 1 17 := h0.bit (t:=0) rfl
  have h2 : Residue 17 1051 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 1051 4 492 := h2.sq (t:=79) rfl
  have h8 : Residue 17 1051 8 334 := h4.sq (t:=230) rfl
  have h16 : Residue 17 1051 16 150 := h8.sq (t:=106) rfl
  have h32 : Residue 17 1051 32 429 := h16.sq (t:=21) rfl
  have h65 : Residue 17 1051 65 921 := h32.bit (t:=2976) rfl
  have h131 : Residue 17 1051 131 377 := h65.bit (t:=13720) rfl
  have h262 : Residue 17 1051 262 244 := h131.sq (t:=135) rfl
  have h525 : Residue 17 1051 525 1050 := h262.bit (t:=962) rfl
  have h1050 : Residue 17 1051 1050 1 := h525.sq (t:=1049) rfl
  have f2 : Tests 17 1051 1050 2 := Tests.leaf primeTwo.arith (t:=525) rfl
    (h525.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 1051 5 1007 := h2.bit (t:=1350) rfl
  have h10 : Residue 17 1051 10 885 := h5.sq (t:=964) rfl
  have h21 : Residue 17 1051 21 757 := h10.bit (t:=12668) rfl
  have h43 : Residue 17 1051 43 114 := h21.bit (t:=9269) rfl
  have h87 : Residue 17 1051 87 222 := h43.bit (t:=210) rfl
  have h175 : Residue 17 1051 175 181 := h87.bit (t:=797) rfl
  have h350 : Residue 17 1051 350 180 := h175.sq (t:=31) rfl
  have f3 : Tests 17 1051 1050 3 := Tests.leaf primeThree.arith (t:=350) rfl
    (h350.miss (by decide) (by decide) (by decide))
  have h3 : Residue 17 1051 3 709 := h1.bit (t:=4) rfl
  have h6 : Residue 17 1051 6 303 := h3.sq (t:=478) rfl
  have h13 : Residue 17 1051 13 18 := h6.bit (t:=1485) rfl
  have h26 : Residue 17 1051 26 324 := h13.sq (t:=0) rfl
  have h52 : Residue 17 1051 52 927 := h26.sq (t:=99) rfl
  have h105 : Residue 17 1051 105 744 := h52.bit (t:=13899) rfl
  have h210 : Residue 17 1051 210 710 := h105.sq (t:=526) rfl
  have f5 : Tests 17 1051 1050 5 := Tests.leaf five_prime.arith (t:=210) rfl
    (h210.miss (by decide) (by decide) (by decide))
  have h9 : Residue 17 1051 9 423 := h4.bit (t:=3915) rfl
  have h18 : Residue 17 1051 18 259 := h9.sq (t:=170) rfl
  have h37 : Residue 17 1051 37 42 := h18.bit (t:=1085) rfl
  have h75 : Residue 17 1051 75 560 := h37.bit (t:=28) rfl
  have h150 : Residue 17 1051 150 402 := h75.sq (t:=298) rfl
  have f7 : Tests 17 1051 1050 7 := Tests.leaf prime_7.arith (t:=150) rfl
    (h150.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1050 ((f2.pair f3).pair (f5.pair (f5.pair f7)))

theorem prime_1051 : Prime 1051 := lucas (a:=17) (k:=1050) (by decide) rfl ord_17_1051_1050

theorem ord_1051_17_16 : Order 1051 17 16 := by
  have h0 := Residue.one 1051 17
  have h1 : Residue 1051 17 1 14 := h0.bit (t:=61) rfl
  have h2 : Residue 1051 17 2 9 := h1.sq (t:=11) rfl
  have h4 : Residue 1051 17 4 13 := h2.sq (t:=4) rfl
  have h8 : Residue 1051 17 8 16 := h4.sq (t:=9) rfl
  have h16 : Residue 1051 17 16 1 := h8.sq (t:=15) rfl
  have f2 : Tests 1051 17 16 2 := Tests.leaf primeTwo.arith (t:=8) rfl
    (h8.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h16 ((f2.pair f2).pair (f2.pair f2))

theorem prime_17 : Prime 17 := lucas (a:=1051) (k:=16) (by decide) rfl ord_1051_17_16

theorem ord_17_1104601_1103550 : Order 17 1104601 1103550 := by
  have h0 := Residue.one 17 1104601
  have h1 : Residue 17 1104601 1 17 := h0.bit (t:=0) rfl
  have h2 : Residue 17 1104601 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 1104601 4 83521 := h2.sq (t:=0) rfl
  have h8 : Residue 17 1104601 8 202126 := h4.sq (t:=6315) rfl
  have h16 : Residue 17 1104601 16 147290 := h8.sq (t:=36986) rfl
  have h33 : Residue 17 1104601 33 772421 := h16.bit (t:=333879) rfl
  have h67 : Residue 17 1104601 67 344994 := h33.bit (t:=9182303) rfl
  have h134 : Residue 17 1104601 134 102286 := h67.sq (t:=107750) rfl
  have h269 : Residue 17 1104601 269 594714 := h134.bit (t:=161018) rfl
  have h538 : Residue 17 1104601 538 338404 := h269.sq (t:=320192) rfl
  have h1077 : Residue 17 1104601 1077 556232 := h538.bit (t:=1762440) rfl
  have h2155 : Residue 17 1104601 2155 697181 := h1077.bit (t:=4761627) rfl
  have h4310 : Residue 17 1104601 4310 454928 := h2155.sq (t:=440033) rfl
  have h8621 : Residue 17 1104601 8621 209786 := h4310.bit (t:=3185142) rfl
  have h17242 : Residue 17 1104601 17242 652754 := h8621.sq (t:=39842) rfl
  have h34485 : Residue 17 1104601 34485 584808 := h17242.bit (t:=6557564) rfl
  have h68971 : Residue 17 1104601 68971 136243 := h34485.bit (t:=5263445) rfl
  have h137943 : Residue 17 1104601 137943 849759 := h68971.bit (t:=285674) rfl
  have h275887 : Residue 17 1104601 275887 237282 := h137943.bit (t:=11113095) rfl
  have h551775 : Residue 17 1104601 551775 1104600 := h275887.bit (t:=866508) rfl
  have h1103550 : Residue 17 1104601 1103550 1 := h551775.sq (t:=1104599) rfl
  have f2 : Tests 17 1104601 1103550 2 := Tests.leaf primeTwo.arith (t:=551775) rfl
    (h551775.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 1104601 5 315256 := h2.bit (t:=1) rfl
  have h11 : Residue 17 1104601 11 8739 := h5.bit (t:=1529573) rfl
  have h22 : Residue 17 1104601 22 152652 := h11.sq (t:=69) rfl
  have h44 : Residue 17 1104601 44 1075009 := h22.sq (t:=21095) rfl
  have h89 : Residue 17 1104601 89 1066812 := h44.bit (t:=17785565) rfl
  have h179 : Residue 17 1104601 179 328680 := h89.bit (t:=17515368) rfl
  have h359 : Residue 17 1104601 359 761392 := h179.bit (t:=1662608) rfl
  have h718 : Residue 17 1104601 718 1080844 := h359.sq (t:=524820) rfl
  have h1436 : Residue 17 1104601 1436 1048539 := h718.sq (t:=1057597) rfl
  have h2873 : Residue 17 1104601 2873 562978 := h1436.bit (t:=16920479) rfl
  have h5747 : Residue 17 1104601 5747 406802 := h2873.bit (t:=4877826) rfl
  have h11495 : Residue 17 1104601 11495 919982 := h5747.bit (t:=2546886) rfl
  have h22990 : Residue 17 1104601 22990 606705 := h11495.sq (t:=766219) rfl
  have h45981 : Residue 17 1104601 45981 382642 := h22990.bit (t:=5664983) rfl
  have h91962 : Residue 17 1104601 91962 37614 := h45981.sq (t:=132550) rfl
  have h183925 : Residue 17 1104601 183925 238758 := h91962.bit (t:=21774) rfl
  have h367850 : Residue 17 1104601 367850 238757 := h183925.sq (t:=51607) rfl
  have f3 : Tests 17 1104601 1103550 3 := Tests.leaf primeThree.arith (t:=367850) rfl
    (h367850.miss (by decide) (by decide) (by decide))
  have h3 : Residue 17 1104601 3 4913 := h1.bit (t:=0) rfl
  have h6 : Residue 17 1104601 6 940948 := h3.sq (t:=21) rfl
  have h13 : Residue 17 1104601 13 316369 := h6.bit (t:=13626199) rfl
  have h26 : Residue 17 1104601 26 342950 := h13.sq (t:=90611) rfl
  have h53 : Residue 17 1104601 53 626390 := h26.bit (t:=1810110) rfl
  have h107 : Residue 17 1104601 107 349544 := h53.bit (t:=6038556) rfl
  have h215 : Residue 17 1104601 215 878926 := h107.bit (t:=1880386) rfl
  have h431 : Residue 17 1104601 431 290416 := h215.bit (t:=11889076) rfl
  have h862 : Residue 17 1104601 862 748302 := h431.sq (t:=76354) rfl
  have h1724 : Residue 17 1104601 1724 498274 := h862.sq (t:=506930) rfl
  have h3448 : Residue 17 1104601 3448 230710 := h1724.sq (t:=224766) rfl
  have h6897 : Residue 17 1104601 6897 350126 := h3448.bit (t:=819174) rfl
  have h13794 : Residue 17 1104601 13794 701497 := h6897.sq (t:=110979) rfl
  have h27588 : Residue 17 1104601 27588 504711 := h13794.sq (t:=445498) rfl
  have h55177 : Residue 17 1104601 55177 889270 := h27588.bit (t:=3920387) rfl
  have h110355 : Residue 17 1104601 110355 989735 := h55177.bit (t:=12170565) rfl
  have h220710 : Residue 17 1104601 220710 843612 := h110355.sq (t:=886813) rfl
  have f5 : Tests 17 1104601 1103550 5 := Tests.leaf five_prime.arith (t:=220710) rfl
    (h220710.miss (by decide) (by decide) (by decide))
  have h9 : Residue 17 1104601 9 122339 := h4.bit (t:=107358) rfl
  have h19 : Residue 17 1104601 19 122115 := h9.bit (t:=230342) rfl
  have h38 : Residue 17 1104601 38 1064326 := h19.sq (t:=13499) rfl
  have h76 : Residue 17 1104601 76 521357 := h38.sq (t:=1025519) rfl
  have h153 : Residue 17 1104601 153 931383 := h76.bit (t:=4183250) rfl
  have h307 : Residue 17 1104601 307 61734 := h153.bit (t:=13350579) rfl
  have h615 : Residue 17 1104601 615 312399 := h307.bit (t:=58653) rfl
  have h1231 : Residue 17 1104601 1231 211442 := h615.bit (t:=1501975) rfl
  have h2463 : Residue 17 1104601 2463 569729 := h1231.bit (t:=688059) rfl
  have h4926 : Residue 17 1104601 4926 815788 := h2463.sq (t:=293853) rfl
  have h9853 : Residue 17 1104601 9853 749334 := h4926.bit (t:=10242314) rfl
  have h19706 : Residue 17 1104601 19706 721827 := h9853.sq (t:=508329) rfl
  have h39412 : Residue 17 1104601 39412 553835 := h19706.sq (t:=471694) rfl
  have h78825 : Residue 17 1104601 78825 1092549 := h39412.bit (t:=4720676) rfl
  have h157650 : Residue 17 1104601 157650 547973 := h78825.sq (t:=1080628) rfl
  have f7 : Tests 17 1104601 1103550 7 := Tests.leaf prime_7.arith (t:=157650) rfl
    (h157650.miss (by decide) (by decide) (by decide))
  have h32 : Residue 17 1104601 32 1085061 := h16.sq (t:=19639) rfl
  have h65 : Residue 17 1104601 65 161724 := h32.bit (t:=18119733) rfl
  have h131 : Residue 17 1104601 131 674068 := h65.bit (t:=402524) rfl
  have h262 : Residue 17 1104601 262 1093284 := h131.sq (t:=411340) rfl
  have h525 : Residue 17 1104601 525 97742 := h262.bit (t:=18395410) rfl
  have h1050 : Residue 17 1104601 1050 909116 := h525.sq (t:=8648) rfl
  have f1051 : Tests 17 1104601 1103550 1051 := Tests.leaf prime_1051.arith (t:=1050) rfl
    (h1050.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1103550 ((f2.pair (f3.pair f5)).pair (f5.pair (f7.pair f1051)))

theorem hit_18778217 : Preimage 16799 18778217 :=
  ray_pin (a:=1050) (b:=16) (k:=16) prime_1051 prime_17 (by decide) rfl rfl
    ord_17_1104601_1103550 ord_1051_17_16 rfl rfl (by decide)

theorem collision4 : Pack (Preimage 16799) 4 := by
  have chain : Pack (Above 16799 0) 4 := by
    refine insert_above (y:=7266881) (by decide) hit_7266881 ?_
    refine insert_above (y:=8069293) (by decide) hit_8069293 ?_
    refine insert_above (y:=10474829) (by decide) hit_10474829 ?_
    refine insert_above (y:=18778217) (by decide) hit_18778217 ?_
    exact .nil
  exact chain.mono (fun _ h => h.1)


theorem ord_2_11_10 : Order 2 11 10 := by
  have h0 := Residue.one 2 11
  have h1 : Residue 2 11 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 11 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 11 5 10 := h2.bit (t:=2) rfl
  have h10 : Residue 2 11 10 1 := h5.sq (t:=9) rfl
  have f2 : Tests 2 11 10 2 := Tests.leaf primeTwo.arith (t:=5) rfl
    (h5.miss (by decide) (by decide) (by decide))
  have f5 : Tests 2 11 10 5 := Tests.leaf five_prime.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h10 (f2.pair f5)

theorem prime_11 : Prime 11 := lucas (a:=2) (k:=10) (by decide) rfl ord_2_11_10

theorem ord_5_23_22 : Order 5 23 22 := by
  have h0 := Residue.one 5 23
  have h1 : Residue 5 23 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 23 2 2 := h1.sq (t:=1) rfl
  have h5 : Residue 5 23 5 20 := h2.bit (t:=0) rfl
  have h11 : Residue 5 23 11 22 := h5.bit (t:=86) rfl
  have h22 : Residue 5 23 22 1 := h11.sq (t:=21) rfl
  have f2 : Tests 5 23 22 2 := Tests.leaf primeTwo.arith (t:=11) rfl
    (h11.miss (by decide) (by decide) (by decide))
  have f11 : Tests 5 23 22 11 := Tests.leaf prime_11.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h22 (f2.pair f11)

theorem prime_23 : Prime 23 := lucas (a:=5) (k:=22) (by decide) rfl ord_5_23_22

theorem ord_3_4831_4830 : Order 3 4831 4830 := by
  have h0 := Residue.one 3 4831
  have h1 : Residue 3 4831 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 4831 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 4831 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 4831 9 359 := h4.bit (t:=4) rfl
  have h18 : Residue 3 4831 18 3275 := h9.sq (t:=26) rfl
  have h37 : Residue 3 4831 37 2415 := h18.bit (t:=6660) rfl
  have h75 : Residue 3 4831 75 3624 := h37.bit (t:=3621) rfl
  have h150 : Residue 3 4831 150 2718 := h75.sq (t:=2718) rfl
  have h301 : Residue 3 4831 301 2775 := h150.bit (t:=4587) rfl
  have h603 : Residue 3 4831 603 33 := h301.bit (t:=4782) rfl
  have h1207 : Residue 3 4831 1207 3267 := h603.bit (t:=0) rfl
  have h2415 : Residue 3 4831 2415 4830 := h1207.bit (t:=6627) rfl
  have h4830 : Residue 3 4831 4830 1 := h2415.sq (t:=4829) rfl
  have f2 : Tests 3 4831 4830 2 := Tests.leaf primeTwo.arith (t:=2415) rfl
    (h2415.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 4831 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 4831 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 4831 12 31 := h6.sq (t:=110) rfl
  have h25 : Residue 3 4831 25 2883 := h12.bit (t:=0) rfl
  have h50 : Residue 3 4831 50 2369 := h25.sq (t:=1720) rfl
  have h100 : Residue 3 4831 100 3370 := h50.sq (t:=1161) rfl
  have h201 : Residue 3 4831 201 2488 := h100.bit (t:=7052) rfl
  have h402 : Residue 3 4831 402 1633 := h201.sq (t:=1281) rfl
  have h805 : Residue 3 4831 805 4762 := h402.bit (t:=1655) rfl
  have h1610 : Residue 3 4831 1610 4761 := h805.sq (t:=4693) rfl
  have f3 : Tests 3 4831 4830 3 := Tests.leaf primeThree.arith (t:=1610) rfl
    (h1610.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 4831 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 4831 15 837 := h7.bit (t:=2970) rfl
  have h30 : Residue 3 4831 30 74 := h15.sq (t:=145) rfl
  have h60 : Residue 3 4831 60 645 := h30.sq (t:=1) rfl
  have h120 : Residue 3 4831 120 559 := h60.sq (t:=86) rfl
  have h241 : Residue 3 4831 241 229 := h120.bit (t:=194) rfl
  have h483 : Residue 3 4831 483 2731 := h241.bit (t:=32) rfl
  have h966 : Residue 3 4831 966 4128 := h483.sq (t:=1543) rfl
  have f5 : Tests 3 4831 4830 5 := Tests.leaf five_prime.arith (t:=966) rfl
    (h966.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 4831 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 4831 10 1077 := h5.sq (t:=12) rfl
  have h21 : Residue 3 4831 21 1467 := h10.bit (t:=720) rfl
  have h43 : Residue 3 4831 43 2051 := h21.bit (t:=1336) rfl
  have h86 : Residue 3 4831 86 3631 := h43.sq (t:=870) rfl
  have h172 : Residue 3 4831 172 362 := h86.sq (t:=2729) rfl
  have h345 : Residue 3 4831 345 1821 := h172.bit (t:=81) rfl
  have h690 : Residue 3 4831 690 1975 := h345.sq (t:=686) rfl
  have f7 : Tests 3 4831 4830 7 := Tests.leaf prime_7.arith (t:=690) rfl
    (h690.miss (by decide) (by decide) (by decide))
  have h13 : Residue 3 4831 13 93 := h6.bit (t:=330) rfl
  have h26 : Residue 3 4831 26 3818 := h13.sq (t:=1) rfl
  have h52 : Residue 3 4831 52 1997 := h26.sq (t:=3017) rfl
  have h105 : Residue 3 4831 105 2471 := h52.bit (t:=2476) rfl
  have h210 : Residue 3 4831 210 4288 := h105.sq (t:=1263) rfl
  have f23 : Tests 3 4831 4830 23 := Tests.leaf prime_23.arith (t:=210) rfl
    (h210.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h4830 ((f2.pair f3).pair (f5.pair (f7.pair f23)))

theorem prime_4831 : Prime 4831 := lucas (a:=3) (k:=4830) (by decide) rfl ord_3_4831_4830

theorem ord_12433_57973_57972 : Order 12433 57973 57972 := by
  have h0 := Residue.one 12433 57973
  have h1 : Residue 12433 57973 1 12433 := h0.bit (t:=0) rfl
  have h3 : Residue 12433 57973 3 36834 := h1.bit (t:=33151411) rfl
  have h7 : Residue 12433 57973 7 10537 := h3.bit (t:=290969807) rfl
  have h14 : Residue 12433 57973 14 10074 := h7.sq (t:=1915) rfl
  have h28 : Residue 12433 57973 28 32726 := h14.sq (t:=1750) rfl
  have h56 : Residue 12433 57973 56 55847 := h28.sq (t:=18473) rfl
  have h113 : Residue 12433 57973 113 12515 := h56.bit (t:=668882534) rfl
  have h226 : Residue 12433 57973 226 40152 := h113.sq (t:=2701) rfl
  have h452 : Residue 12433 57973 452 11947 := h226.sq (t:=27809) rfl
  have h905 : Residue 12433 57973 905 8964 := h452.bit (t:=30610321) rfl
  have h1811 : Residue 12433 57973 1811 52608 := h905.bit (t:=17232720) rfl
  have h3623 : Residue 12433 57973 3623 14860 := h1811.bit (t:=593545124) rfl
  have h7246 : Residue 12433 57973 7246 443 := h3623.sq (t:=3809) rfl
  have h14493 : Residue 12433 57973 14493 54166 := h7246.bit (t:=42087) rfl
  have h28986 : Residue 12433 57973 28986 57972 := h14493.sq (t:=50608) rfl
  have h57972 : Residue 12433 57973 57972 1 := h28986.sq (t:=57971) rfl
  have f2 : Tests 12433 57973 57972 2 := Tests.leaf primeTwo.arith (t:=28986) rfl
    (h28986.miss (by decide) (by decide) (by decide))
  have h2 : Residue 12433 57973 2 23471 := h1.sq (t:=2666) rfl
  have h4 : Residue 12433 57973 4 28395 := h2.sq (t:=9502) rfl
  have h9 : Residue 12433 57973 9 1109 := h4.bit (t:=172915492) rfl
  have h18 : Residue 12433 57973 18 12448 := h9.sq (t:=21) rfl
  have h37 : Residue 12433 57973 37 2036 := h18.bit (t:=33231452) rfl
  have h75 : Residue 12433 57973 75 4384 := h37.bit (t:=889008) rfl
  have h150 : Residue 12433 57973 150 30393 := h75.sq (t:=331) rfl
  have h301 : Residue 12433 57973 301 20340 := h150.bit (t:=198105849) rfl
  have h603 : Residue 12433 57973 603 33145 := h301.bit (t:=88726235) rfl
  have h1207 : Residue 12433 57973 1207 39746 := h603.bit (t:=235605923) rfl
  have h2415 : Residue 12433 57973 2415 46887 := h1207.bit (t:=338795017) rfl
  have h4831 : Residue 12433 57973 4831 31894 := h2415.bit (t:=471471071) rfl
  have h9662 : Residue 12433 57973 9662 32978 := h4831.sq (t:=17546) rfl
  have h19324 : Residue 12433 57973 19324 32977 := h9662.sq (t:=18759) rfl
  have f3 : Tests 12433 57973 57972 3 := Tests.leaf primeThree.arith (t:=19324) rfl
    (h19324.miss (by decide) (by decide) (by decide))
  have h6 : Residue 12433 57973 6 1437 := h3.sq (t:=23403) rfl
  have h12 : Residue 12433 57973 12 35914 := h6.sq (t:=35) rfl
  have f4831 : Tests 12433 57973 57972 4831 := Tests.leaf prime_4831.arith (t:=12) rfl
    (h12.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h57972 ((f2.pair f2).pair (f3.pair f4831))

theorem prime_57973 : Prime 57973 := lucas (a:=12433) (k:=57972) (by decide) rfl ord_12433_57973_57972

theorem ord_13_12433_12432 : Order 13 12433 12432 := by
  have h0 := Residue.one 13 12433
  have h1 : Residue 13 12433 1 13 := h0.bit (t:=0) rfl
  have h3 : Residue 13 12433 3 2197 := h1.bit (t:=0) rfl
  have h6 : Residue 13 12433 6 2805 := h3.sq (t:=388) rfl
  have h12 : Residue 13 12433 12 10369 := h6.sq (t:=632) rfl
  have h24 : Residue 13 12433 24 8010 := h12.sq (t:=8647) rfl
  have h48 : Residue 13 12433 48 5820 := h24.sq (t:=5160) rfl
  have h97 : Residue 13 12433 97 1639 := h48.bit (t:=35417) rfl
  have h194 : Residue 13 12433 194 793 := h97.sq (t:=216) rfl
  have h388 : Residue 13 12433 388 7199 := h194.sq (t:=50) rfl
  have h777 : Residue 13 12433 777 976 := h388.bit (t:=54189) rfl
  have h1554 : Residue 13 12433 1554 7668 := h777.sq (t:=76) rfl
  have h3108 : Residue 13 12433 3108 2567 := h1554.sq (t:=4729) rfl
  have h6216 : Residue 13 12433 6216 12432 := h3108.sq (t:=529) rfl
  have h12432 : Residue 13 12433 12432 1 := h6216.sq (t:=12431) rfl
  have f2 : Tests 13 12433 12432 2 := Tests.leaf primeTwo.arith (t:=6216) rfl
    (h6216.miss (by decide) (by decide) (by decide))
  have h2 : Residue 13 12433 2 169 := h1.sq (t:=0) rfl
  have h4 : Residue 13 12433 4 3695 := h2.sq (t:=2) rfl
  have h8 : Residue 13 12433 8 1591 := h4.sq (t:=1098) rfl
  have h16 : Residue 13 12433 16 7382 := h8.sq (t:=203) rfl
  have h32 : Residue 13 12433 32 85 := h16.sq (t:=4383) rfl
  have h64 : Residue 13 12433 64 7225 := h32.sq (t:=0) rfl
  have h129 : Residue 13 12433 129 2552 := h64.bit (t:=54581) rfl
  have h259 : Residue 13 12433 259 8855 := h129.bit (t:=6809) rfl
  have h518 : Residue 13 12433 518 8527 := h259.sq (t:=6306) rfl
  have h1036 : Residue 13 12433 1036 1545 := h518.sq (t:=5848) rfl
  have h2072 : Residue 13 12433 2072 12322 := h1036.sq (t:=191) rfl
  have h4144 : Residue 13 12433 4144 12321 := h2072.sq (t:=12211) rfl
  have f3 : Tests 13 12433 12432 3 := Tests.leaf primeThree.arith (t:=4144) rfl
    (h4144.miss (by decide) (by decide) (by decide))
  have h13 : Residue 13 12433 13 10467 := h6.bit (t:=8226) rfl
  have h27 : Residue 13 12433 27 5275 := h13.bit (t:=114554) rfl
  have h55 : Residue 13 12433 55 7423 := h27.bit (t:=29094) rfl
  have h111 : Residue 13 12433 111 9648 := h55.bit (t:=57613) rfl
  have h222 : Residue 13 12433 222 10466 := h111.sq (t:=7486) rfl
  have h444 : Residue 13 12433 444 2426 := h222.sq (t:=8810) rfl
  have h888 : Residue 13 12433 888 4667 := h444.sq (t:=473) rfl
  have h1776 : Residue 13 12433 1776 10706 := h888.sq (t:=1751) rfl
  have f7 : Tests 13 12433 12432 7 := Tests.leaf prime_7.arith (t:=1776) rfl
    (h1776.miss (by decide) (by decide) (by decide))
  have h5 : Residue 13 12433 5 10736 := h2.bit (t:=29) rfl
  have h10 : Residue 13 12433 10 7786 := h5.sq (t:=9270) rfl
  have h21 : Residue 13 12433 21 5210 := h10.bit (t:=63386) rfl
  have h42 : Residue 13 12433 42 2861 := h21.sq (t:=2183) rfl
  have h84 : Residue 13 12433 84 4407 := h42.sq (t:=658) rfl
  have h168 : Residue 13 12433 168 1303 := h84.sq (t:=1562) rfl
  have h336 : Residue 13 12433 336 6921 := h168.sq (t:=136) rfl
  have f37 : Tests 13 12433 12432 37 := Tests.leaf prime_37.arith (t:=336) rfl
    (h336.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h12432 ((f2.pair (f2.pair f2)).pair ((f2.pair f3).pair (f7.pair f37)))

theorem prime_12433 : Prime 12433 := lucas (a:=13) (k:=12432) (by decide) rfl ord_13_12433_12432

theorem ord_57973_12433_336 : Order 57973 12433 336 := by
  have h0 := Residue.one 57973 12433
  have h1 : Residue 57973 12433 1 8241 := h0.bit (t:=4) rfl
  have h2 : Residue 57973 12433 2 5035 := h1.sq (t:=5462) rfl
  have h5 : Residue 57973 12433 5 466 := h2.bit (t:=118208523) rfl
  have h10 : Residue 57973 12433 10 5795 := h5.sq (t:=17) rfl
  have h21 : Residue 57973 12433 21 1414 := h10.bit (t:=156587367) rfl
  have h42 : Residue 57973 12433 42 10116 := h21.sq (t:=160) rfl
  have h84 : Residue 57973 12433 84 9866 := h42.sq (t:=8230) rfl
  have h168 : Residue 57973 12433 168 12432 := h84.sq (t:=7828) rfl
  have h336 : Residue 57973 12433 336 1 := h168.sq (t:=12431) rfl
  have f2 : Tests 57973 12433 336 2 := Tests.leaf primeTwo.arith (t:=168) rfl
    (h168.miss (by decide) (by decide) (by decide))
  have h3 : Residue 57973 12433 3 4514 := h1.bit (t:=316672003) rfl
  have h7 : Residue 57973 12433 7 8906 := h3.bit (t:=95010794) rfl
  have h14 : Residue 57973 12433 14 6729 := h7.sq (t:=6379) rfl
  have h28 : Residue 57973 12433 28 10888 := h14.sq (t:=3641) rfl
  have h56 : Residue 57973 12433 56 12322 := h28.sq (t:=9534) rfl
  have h112 : Residue 57973 12433 112 12321 := h56.sq (t:=12211) rfl
  have f3 : Tests 57973 12433 336 3 := Tests.leaf primeThree.arith (t:=112) rfl
    (h112.miss (by decide) (by decide) (by decide))
  have h6 : Residue 57973 12433 6 10942 := h3.sq (t:=1638) rfl
  have h12 : Residue 57973 12433 12 10007 := h6.sq (t:=9629) rfl
  have h24 : Residue 57973 12433 24 4667 := h12.sq (t:=8054) rfl
  have h48 : Residue 57973 12433 48 10706 := h24.sq (t:=1751) rfl
  have f7 : Tests 57973 12433 336 7 := Tests.leaf prime_7.arith (t:=48) rfl
    (h48.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h336 ((f2.pair (f2.pair f2)).pair (f2.pair (f3.pair f7)))

theorem ord_12433_3360868729_3360810756 : Order 12433 3360868729 3360810756 := by
  have h0 := Residue.one 12433 3360868729
  have h1 : Residue 12433 3360868729 1 12433 := h0.bit (t:=0) rfl
  have h3 : Residue 12433 3360868729 3 2830742478 := h1.bit (t:=571) rfl
  have h6 : Residue 12433 3360868729 6 1958097485 := h3.sq (t:=2384235631) rfl
  have h12 : Residue 12433 3360868729 12 1475854575 := h6.sq (t:=1140819850) rfl
  have h25 : Residue 12433 3360868729 25 2180046342 := h12.bit (t:=8057707823427) rfl
  have h50 : Residue 12433 3360868729 50 53297115 := h25.sq (t:=1414099281) rfl
  have h100 : Residue 12433 3360868729 100 3104522257 := h50.sq (t:=845192) rfl
  have h200 : Residue 12433 3360868729 200 170062582 := h100.sq (t:=2867728323) rfl
  have h400 : Residue 12433 3360868729 400 1483711753 := h200.sq (t:=8605299) rfl
  have h801 : Residue 12433 3360868729 801 369101234 := h400.bit (t:=8143731708647) rfl
  have h1602 : Residue 12433 3360868729 1602 3219725900 := h801.sq (t:=40535864) rfl
  have h3205 : Residue 12433 3360868729 3205 1079228320 := h1602.bit (t:=38349718999920) rfl
  have h6410 : Residue 12433 3360868729 6410 2909045521 := h3205.sq (t:=346557351) rfl
  have h12820 : Residue 12433 3360868729 12820 23989035 := h6410.sq (t:=2517963814) rfl
  have h25640 : Residue 12433 3360868729 25640 2330370742 := h12820.sq (t:=171227) rfl
  have h51281 : Residue 12433 3360868729 51281 1268379421 := h25640.bit (t:=20089744890879) rfl
  have h102563 : Residue 12433 3360868729 102563 404028488 := h51281.bit (t:=5951449572185) rfl
  have h205127 : Residue 12433 3360868729 205127 477470579 := h102563.bit (t:=603876821237) rfl
  have h410255 : Residue 12433 3360868729 410255 3162439135 := h205127.bit (t:=843368966442) rfl
  have h820510 : Residue 12433 3360868729 820510 2489111859 := h410255.sq (t:=2975725054) rfl
  have h1641020 : Residue 12433 3360868729 1641020 86469420 := h820510.sq (t:=1843475109) rfl
  have h3282041 : Residue 12433 3360868729 3282041 425318601 := h1641020.bit (t:=27659828031) rfl
  have h6564083 : Residue 12433 3360868729 6564083 3232316415 := h3282041.bit (t:=669195693042) rfl
  have h13128167 : Residue 12433 3360868729 13128167 774605565 := h6564083.bit (t:=38650233260340) rfl
  have h26256334 : Residue 12433 3360868729 26256334 1127029766 := h13128167.sq (t:=178529371) rfl
  have h52512668 : Residue 12433 3360868729 52512668 3161282041 := h26256334.sq (t:=377936835) rfl
  have h105025336 : Residue 12433 3360868729 105025336 1538112768 := h52512668.sq (t:=2973547897) rfl
  have h210050672 : Residue 12433 3360868729 210050672 1095061625 := h105025336.sq (t:=703922431) rfl
  have h420101344 : Residue 12433 3360868729 420101344 323546870 := h210050672.sq (t:=356800595) rfl
  have h840202689 : Residue 12433 3360868729 840202689 2659913379 := h420101344.bit (t:=387256565449) rfl
  have h1680405378 : Residue 12433 3360868729 1680405378 3360868728 := h840202689.sq (t:=2105151897) rfl
  have h3360810756 : Residue 12433 3360868729 3360810756 1 := h1680405378.sq (t:=3360868727) rfl
  have f2 : Tests 12433 3360868729 3360810756 2 := Tests.leaf primeTwo.arith (t:=1680405378) rfl
    (h1680405378.miss (by decide) (by decide) (by decide))
  have h2 : Residue 12433 3360868729 2 154579489 := h1.sq (t:=0) rfl
  have h4 : Residue 12433 3360868729 4 2964767615 := h2.sq (t:=7109714) rfl
  have h8 : Residue 12433 3360868729 8 2266731841 := h4.sq (t:=2615349696) rfl
  have h16 : Residue 12433 3360868729 16 180618855 := h8.sq (t:=1528793194) rfl
  have h33 : Residue 12433 3360868729 33 3020213987 := h16.bit (t:=120684238222) rfl
  have h66 : Residue 12433 3360868729 66 1524740663 := h33.sq (t:=2714087714) rfl
  have h133 : Residue 12433 3360868729 133 887514400 := h66.bit (t:=8600354421513) rfl
  have h267 : Residue 12433 3360868729 267 622458929 := h133.bit (t:=2913903736199) rfl
  have h534 : Residue 12433 3360868729 534 1790145577 := h267.sq (t:=115284216) rfl
  have h1068 : Residue 12433 3360868729 1068 1259336954 := h534.sq (t:=953509775) rfl
  have h2136 : Residue 12433 3360868729 2136 1378877027 := h1068.sq (t:=471880841) rfl
  have h4273 : Residue 12433 3360868729 4273 1331179754 := h2136.bit (t:=7033564199207) rfl
  have h8546 : Residue 12433 3360868729 8546 616991103 := h4273.sq (t:=527256397) rfl
  have h17093 : Residue 12433 3360868729 17093 11944036 := h8546.bit (t:=1408257869909) rfl
  have h34187 : Residue 12433 3360868729 34187 59177542 := h17093.bit (t:=527747994) rfl
  have h68375 : Residue 12433 3360868729 68375 1777444928 := h34187.bit (t:=12955024196) rfl
  have h136751 : Residue 12433 3360868729 136751 3301859045 := h68375.bit (t:=11687367245363) rfl
  have h273503 : Residue 12433 3360868729 273503 198786241 := h136751.bit (t:=40331227739496) rfl
  have h547006 : Residue 12433 3360868729 547006 986352296 := h273503.sq (t:=11757665) rfl
  have h1094013 : Residue 12433 3360868729 1094013 112302593 := h547006.bit (t:=3599055165815) rfl
  have h2188027 : Residue 12433 3360868729 2188027 408699216 := h1094013.bit (t:=46655618569) rfl
  have h4376055 : Residue 12433 3360868729 4376055 6202364 := h2188027.bit (t:=617919631396) rfl
  have h8752111 : Residue 12433 3360868729 8752111 2060573353 := h4376055.bit (t:=142311135) rfl
  have h17504222 : Residue 12433 3360868729 17504222 296369057 := h8752111.sq (t:=1263352688) rfl
  have h35008445 : Residue 12433 3360868729 35008445 753745522 := h17504222.bit (t:=324930216855) rfl
  have h70016890 : Residue 12433 3360868729 70016890 1365905345 := h35008445.sq (t:=169043291) rfl
  have h140033781 : Residue 12433 3360868729 140033781 2258987004 := h70016890.bit (t:=6901851213949) rfl
  have h280067563 : Residue 12433 3360868729 280067563 2153323033 := h140033781.bit (t:=18877820342255) rfl
  have h560135126 : Residue 12433 3360868729 560135126 3169184996 := h280067563.sq (t:=1379643317) rfl
  have h1120270252 : Residue 12433 3360868729 1120270252 3169184995 := h560135126.sq (t:=2988433749) rfl
  have f3 : Tests 12433 3360868729 3360810756 3 := Tests.leaf primeThree.arith (t:=1120270252) rfl
    (h1120270252.miss (by decide) (by decide) (by decide))
  have h5 : Residue 12433 3360868729 5 2308406352 := h2.bit (t:=88395085129) rfl
  have h10 : Residue 12433 3360868729 10 75413496 := h5.sq (t:=1585524552) rfl
  have h21 : Residue 12433 3360868729 21 433929080 := h10.bit (t:=21038875912) rfl
  have h42 : Residue 12433 3360868729 42 1388732488 := h21.sq (t:=56025528) rfl
  have h84 : Residue 12433 3360868729 84 119416504 := h42.sq (t:=573833160) rfl
  have h169 : Residue 12433 3360868729 169 1327004687 := h84.bit (t:=52753719929) rfl
  have h339 : Residue 12433 3360868729 339 2085918829 := h169.bit (t:=6514323135012) rfl
  have h679 : Residue 12433 3360868729 679 2499031525 := h339.bit (t:=16096045556532) rfl
  have h1358 : Residue 12433 3360868729 1358 548889951 := h679.sq (t:=1858197706) rfl
  have h2717 : Residue 12433 3360868729 2717 2225299681 := h1358.bit (t:=1114538162288) rfl
  have h5434 : Residue 12433 3360868729 5434 255012202 := h2717.sq (t:=1473416271) rfl
  have h10869 : Residue 12433 3360868729 10869 1849138839 := h5434.bit (t:=240572680117) rfl
  have h21739 : Residue 12433 3360868729 21739 1288966398 := h10869.bit (t:=12649210645755) rfl
  have h43479 : Residue 12433 3360868729 43479 2957496402 := h21739.bit (t:=6146212557570) rfl
  have h86959 : Residue 12433 3360868729 86959 1221420704 := h43479.bit (t:=32357341590532) rfl
  have h173919 : Residue 12433 3360868729 173919 2736942164 := h86959.bit (t:=5518930671116) rfl
  have h347838 : Residue 12433 3360868729 347838 1822672557 := h173919.sq (t:=2228844091) rfl
  have h695676 : Residue 12433 3360868729 695676 2125384067 := h347838.sq (t:=988475158) rfl
  have f4831 : Tests 12433 3360868729 3360810756 4831 := Tests.leaf prime_4831.arith (t:=695676) rfl
    (h695676.miss (by decide) (by decide) (by decide))
  have h7 : Residue 12433 3360868729 7 2253826858 := h3.bit (t:=29643201607466) rfl
  have h14 : Residue 12433 3360868729 14 1239298895 := h7.sq (t:=1511435261) rfl
  have h28 : Residue 12433 3360868729 28 1398863243 := h14.sq (t:=456983558) rfl
  have h56 : Residue 12433 3360868729 56 540074342 := h28.sq (t:=582235883) rfl
  have h113 : Residue 12433 3360868729 113 2266466950 := h56.bit (t:=1079024918478) rfl
  have h226 : Residue 12433 3360868729 226 1407856484 := h113.sq (t:=1528435904) rfl
  have h452 : Residue 12433 3360868729 452 1992601930 := h226.sq (t:=589746294) rfl
  have h905 : Residue 12433 3360868729 905 1326141339 := h452.bit (t:=14688095144209) rfl
  have h1811 : Residue 12433 3360868729 1811 2517762025 := h905.bit (t:=6505849467392) rfl
  have h3623 : Residue 12433 3360868729 3623 1669579287 := h1811.bit (t:=23450588261722) rfl
  have h7246 : Residue 12433 3360868729 7246 3170543813 := h3623.sq (t:=829397164) rfl
  have h14493 : Residue 12433 3360868729 14493 787443452 := h7246.bit (t:=37187064903125) rfl
  have h28986 : Residue 12433 3360868729 28986 180875759 := h14493.sq (t:=184496105) rfl
  have h57972 : Residue 12433 3360868729 57972 2999117210 := h28986.sq (t:=9734399) rfl
  have f57973 : Tests 12433 3360868729 3360810756 57973 := Tests.leaf prime_57973.arith (t:=57972) rfl
    (h57972.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3360810756 ((f2.pair f2).pair (f3.pair (f4831.pair f57973)))

theorem hit_41785680907657 : Preimage 720719999 41785680907657 :=
  ray_pin (a:=57972) (b:=12432) (k:=336) prime_57973 prime_12433 (by decide) rfl rfl
    ord_12433_3360868729_3360810756 ord_57973_12433_336 rfl rfl (by decide)

theorem ord_7151_100801_100800 : Order 7151 100801 100800 := by
  have h0 := Residue.one 7151 100801
  have h1 : Residue 7151 100801 1 7151 := h0.bit (t:=0) rfl
  have h3 : Residue 7151 100801 3 49017 := h1.bit (t:=3627734) rfl
  have h6 : Residue 7151 100801 6 74454 := h3.sq (t:=23835) rfl
  have h12 : Residue 7151 100801 12 48723 := h6.sq (t:=54993) rfl
  have h24 : Residue 7151 100801 24 67179 := h12.sq (t:=23550) rfl
  have h49 : Residue 7151 100801 49 8164 := h24.bit (t:=320161427) rfl
  have h98 : Residue 7151 100801 98 21435 := h49.sq (t:=661) rfl
  have h196 : Residue 7151 100801 196 8267 := h98.sq (t:=4558) rfl
  have h393 : Residue 7151 100801 393 97647 := h196.bit (t:=4848392) rfl
  have h787 : Residue 7151 100801 787 45008 := h393.bit (t:=676425151) rfl
  have h1575 : Residue 7151 100801 1575 58325 := h787.bit (t:=143708139) rfl
  have h3150 : Residue 7151 100801 3150 74278 := h1575.sq (t:=33747) rfl
  have h6300 : Residue 7151 100801 6300 80151 := h3150.sq (t:=54733) rfl
  have h12600 : Residue 7151 100801 12600 34270 := h6300.sq (t:=63731) rfl
  have h25200 : Residue 7151 100801 25200 449 := h12600.sq (t:=11651) rfl
  have h50400 : Residue 7151 100801 50400 100800 := h25200.sq (t:=1) rfl
  have h100800 : Residue 7151 100801 100800 1 := h50400.sq (t:=100799) rfl
  have f2 : Tests 7151 100801 100800 2 := Tests.leaf primeTwo.arith (t:=50400) rfl
    (h50400.miss (by decide) (by decide) (by decide))
  have h2 : Residue 7151 100801 2 30694 := h1.sq (t:=507) rfl
  have h4 : Residue 7151 100801 4 35490 := h2.sq (t:=9346) rfl
  have h8 : Residue 7151 100801 8 31605 := h4.sq (t:=12495) rfl
  have h16 : Residue 7151 100801 16 38916 := h8.sq (t:=9909) rfl
  have h32 : Residue 7151 100801 32 20832 := h16.sq (t:=15024) rfl
  have h65 : Residue 7151 100801 65 86273 := h32.bit (t:=30786751) rfl
  have h131 : Residue 7151 100801 131 64020 := h65.bit (t:=528021659) rfl
  have h262 : Residue 7151 100801 262 92541 := h131.sq (t:=40659) rfl
  have h525 : Residue 7151 100801 525 79415 := h262.bit (t:=607533616) rfl
  have h1050 : Residue 7151 100801 1050 26859 := h525.sq (t:=62566) rfl
  have h2100 : Residue 7151 100801 2100 73925 := h1050.sq (t:=7156) rfl
  have h4200 : Residue 7151 100801 4200 80211 := h2100.sq (t:=54214) rfl
  have h8400 : Residue 7151 100801 8400 79895 := h4200.sq (t:=63826) rfl
  have h16800 : Residue 7151 100801 16800 88501 := h8400.sq (t:=63324) rfl
  have h33600 : Residue 7151 100801 33600 88500 := h16800.sq (t:=77701) rfl
  have f3 : Tests 7151 100801 100800 3 := Tests.leaf primeThree.arith (t:=33600) rfl
    (h33600.miss (by decide) (by decide) (by decide))
  have h9 : Residue 7151 100801 9 11513 := h4.bit (t:=89353987) rfl
  have h19 : Residue 7151 100801 19 88249 := h9.bit (t:=9403270) rfl
  have h39 : Residue 7151 100801 39 57239 := h19.bit (t:=552486312) rfl
  have h78 : Residue 7151 100801 78 69019 := h39.sq (t:=32502) rfl
  have h157 : Residue 7151 100801 157 74174 := h78.bit (t:=337939737) rfl
  have h315 : Residue 7151 100801 315 71178 := h157.bit (t:=390306098) rfl
  have h630 : Residue 7151 100801 630 49424 := h315.sq (t:=50260) rfl
  have h1260 : Residue 7151 100801 1260 21143 := h630.sq (t:=24233) rfl
  have h2520 : Residue 7151 100801 2520 74815 := h1260.sq (t:=4434) rfl
  have h5040 : Residue 7151 100801 5040 6297 := h2520.sq (t:=55528) rfl
  have h10080 : Residue 7151 100801 10080 37416 := h5040.sq (t:=393) rfl
  have h20160 : Residue 7151 100801 20160 32768 := h10080.sq (t:=13888) rfl
  have f5 : Tests 7151 100801 100800 5 := Tests.leaf five_prime.arith (t:=20160) rfl
    (h20160.miss (by decide) (by decide) (by decide))
  have h7 : Residue 7151 100801 7 90473 := h3.bit (t:=170449366) rfl
  have h14 : Residue 7151 100801 14 20126 := h7.sq (t:=81203) rfl
  have h28 : Residue 7151 100801 28 37458 := h14.sq (t:=4018) rfl
  have h56 : Residue 7151 100801 56 52645 := h28.sq (t:=13919) rfl
  have h112 : Residue 7151 100801 112 73331 := h56.sq (t:=27494) rfl
  have h225 : Residue 7151 100801 225 32787 := h112.bit (t:=381484724) rfl
  have h450 : Residue 7151 100801 450 45505 := h225.sq (t:=10664) rfl
  have h900 : Residue 7151 100801 900 50883 := h450.sq (t:=20542) rfl
  have h1800 : Residue 7151 100801 1800 6004 := h900.sq (t:=25685) rfl
  have h3600 : Residue 7151 100801 3600 62059 := h1800.sq (t:=357) rfl
  have h7200 : Residue 7151 100801 7200 15674 := h3600.sq (t:=38207) rfl
  have h14400 : Residue 7151 100801 14400 22239 := h7200.sq (t:=2437) rfl
  have f7 : Tests 7151 100801 100800 7 := Tests.leaf prime_7.arith (t:=14400) rfl
    (h14400.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h100800 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f3)).pair (f5.pair (f5.pair f7))))

theorem prime_100801 : Prime 100801 := lucas (a:=7151) (k:=100800) (by decide) rfl ord_7151_100801_100800

theorem ord_2_13_12 : Order 2 13 12 := by
  have h0 := Residue.one 2 13
  have h1 : Residue 2 13 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 13 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 13 6 12 := h3.sq (t:=4) rfl
  have h12 : Residue 2 13 12 1 := h6.sq (t:=11) rfl
  have f2 : Tests 2 13 12 2 := Tests.leaf primeTwo.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 13 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 13 4 3 := h2.sq (t:=1) rfl
  have f3 : Tests 2 13 12 3 := Tests.leaf primeThree.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h12 (f2.pair (f2.pair f3))

theorem prime_13 : Prime 13 := lucas (a:=2) (k:=12) (by decide) rfl ord_2_13_12

theorem ord_100801_7151_7150 : Order 100801 7151 7150 := by
  have h0 := Residue.one 100801 7151
  have h1 : Residue 100801 7151 1 687 := h0.bit (t:=14) rfl
  have h3 : Residue 100801 7151 3 2061 := h1.bit (t:=6652908) rfl
  have h6 : Residue 100801 7151 6 27 := h3.sq (t:=594) rfl
  have h13 : Residue 100801 7151 13 253 := h6.bit (t:=10276) rfl
  have h27 : Residue 100801 7151 27 2684 := h13.bit (t:=902275) rfl
  have h55 : Residue 100801 7151 55 6445 := h27.bit (t:=101546061) rfl
  have h111 : Residue 100801 7151 111 7048 := h55.bit (t:=585522927) rfl
  have h223 : Residue 100801 7151 223 1514 := h111.bit (t:=700212490) rfl
  have h446 : Residue 100801 7151 446 3876 := h223.sq (t:=320) rfl
  have h893 : Residue 100801 7151 893 6710 := h446.bit (t:=211770566) rfl
  have h1787 : Residue 100801 7151 1787 6314 := h893.bit (t:=634662886) rfl
  have h3575 : Residue 100801 7151 3575 7150 := h1787.bit (t:=561962346) rfl
  have h7150 : Residue 100801 7151 7150 1 := h3575.sq (t:=7149) rfl
  have f2 : Tests 100801 7151 7150 2 := Tests.leaf primeTwo.arith (t:=3575) rfl
    (h3575.miss (by decide) (by decide) (by decide))
  have h2 : Residue 100801 7151 2 3 := h1.sq (t:=66) rfl
  have h5 : Residue 100801 7151 5 6183 := h2.bit (t:=126) rfl
  have h11 : Residue 100801 7151 11 2468 := h5.bit (t:=538885571) rfl
  have h22 : Residue 100801 7151 22 5523 := h11.sq (t:=851) rfl
  have h44 : Residue 100801 7151 44 4514 := h22.sq (t:=4265) rfl
  have h89 : Residue 100801 7151 89 6602 := h44.bit (t:=287224294) rfl
  have h178 : Residue 100801 7151 178 1059 := h89.sq (t:=6095) rfl
  have h357 : Residue 100801 7151 357 1556 := h178.bit (t:=15808475) rfl
  have h715 : Residue 100801 7151 715 4983 := h357.bit (t:=34128503) rfl
  have h1430 : Residue 100801 7151 1430 2017 := h715.sq (t:=3472) rfl
  have f5 : Tests 100801 7151 7150 5 := Tests.leaf five_prime.arith (t:=1430) rfl
    (h1430.miss (by decide) (by decide) (by decide))
  have h10 : Residue 100801 7151 10 243 := h5.sq (t:=5346) rfl
  have h20 : Residue 100801 7151 20 1841 := h10.sq (t:=8) rfl
  have h40 : Residue 100801 7151 40 6858 := h20.sq (t:=473) rfl
  have h81 : Residue 100801 7151 81 3966 := h40.bit (t:=662968698) rfl
  have h162 : Residue 100801 7151 162 4107 := h81.sq (t:=2199) rfl
  have h325 : Residue 100801 7151 325 6550 := h162.bit (t:=237764749) rfl
  have h650 : Residue 100801 7151 650 3651 := h325.sq (t:=5999) rfl
  have f11 : Tests 100801 7151 7150 11 := Tests.leaf prime_11.arith (t:=650) rfl
    (h650.miss (by decide) (by decide) (by decide))
  have h4 : Residue 100801 7151 4 9 := h2.sq (t:=0) rfl
  have h8 : Residue 100801 7151 8 81 := h4.sq (t:=0) rfl
  have h17 : Residue 100801 7151 17 2277 := h8.bit (t:=92484) rfl
  have h34 : Residue 100801 7151 34 254 := h17.sq (t:=725) rfl
  have h68 : Residue 100801 7151 68 157 := h34.sq (t:=9) rfl
  have h137 : Residue 100801 7151 137 295 := h68.bit (t:=347454) rfl
  have h275 : Residue 100801 7151 275 3815 := h137.bit (t:=1226710) rfl
  have h550 : Residue 100801 7151 550 1940 := h275.sq (t:=2035) rfl
  have f13 : Tests 100801 7151 7150 13 := Tests.leaf prime_13.arith (t:=550) rfl
    (h550.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h7150 ((f2.pair f5).pair (f5.pair (f11.pair f13)))

theorem prime_7151 : Prime 7151 := lucas (a:=100801) (k:=7150) (by decide) rfl ord_100801_7151_7150

theorem ord_7151_10160841601_10160740800 : Order 7151 10160841601 10160740800 := by
  have h0 := Residue.one 7151 10160841601
  have h1 : Residue 7151 10160841601 1 7151 := h0.bit (t:=0) rfl
  have h2 : Residue 7151 10160841601 2 51136801 := h1.sq (t:=0) rfl
  have h4 : Residue 7151 10160841601 4 8704605044 := h2.sq (t:=257357) rfl
  have h9 : Residue 7151 10160841601 9 8460037841 := h4.bit (t:=53325537054495) rfl
  have h18 : Residue 7151 10160841601 18 7204444926 := h9.sq (t:=7043928355) rfl
  have h37 : Residue 7151 10160841601 37 3481693816 := h18.bit (t:=36529030709060) rfl
  have h75 : Residue 7151 10160841601 75 4204360225 := h37.bit (t:=8531359622431) rfl
  have h151 : Residue 7151 10160841601 151 10059979269 := h75.bit (t:=12440474190506) rfl
  have h302 : Residue 7151 10160841601 302 2671249807 := h151.sq (t:=9960118154) rfl
  have h605 : Residue 7151 10160841601 605 8491363323 := h302.bit (t:=5021877382676) rfl
  have h1211 : Residue 7151 10160841601 1211 7143603855 := h605.bit (t:=50744846612424) rfl
  have h2422 : Residue 7151 10160841601 2422 2212203744 := h1211.sq (t:=5022327681) rfl
  have h4845 : Residue 7151 10160841601 4845 6926937819 := h2422.bit (t:=3444191914917) rfl
  have h9690 : Residue 7151 10160841601 9690 9201835318 := h4845.sq (t:=4722292643) rfl
  have h19380 : Residue 7151 10160841601 19380 9245769018 := h9690.sq (t:=8333342506) rfl
  have h38760 : Residue 7151 10160841601 38760 301708806 := h19380.sq (t:=8413106718) rfl
  have h77520 : Residue 7151 10160841601 77520 7785185310 := h38760.sq (t:=8958726) rfl
  have h155040 : Residue 7151 10160841601 155040 5778576994 := h77520.sq (t:=5964969506) rfl
  have h310081 : Residue 7151 10160841601 310081 7499067317 := h155040.bit (t:=23500597555719) rfl
  have h620162 : Residue 7151 10160841601 620162 1585460529 := h310081.sq (t:=5534581960) rfl
  have h1240324 : Residue 7151 10160841601 1240324 2682559184 := h620162.sq (t:=247389457) rfl
  have h2480649 : Residue 7151 10160841601 2480649 2168500961 := h1240324.bit (t:=5064490043295) rfl
  have h4961299 : Residue 7151 10160841601 4961299 511142506 := h2480649.bit (t:=3309453892165) rfl
  have h9922598 : Residue 7151 10160841601 9922598 6556019744 := h4961299.sq (t:=25713092) rfl
  have h19845196 : Residue 7151 10160841601 19845196 9449080484 := h9922598.sq (t:=4230101852) rfl
  have h39690393 : Residue 7151 10160841601 39690393 7917822681 := h19845196.bit (t:=62837108621975) rfl
  have h79380787 : Residue 7151 10160841601 79380787 5156732550 := h39690393.bit (t:=44121334528761) rfl
  have h158761575 : Residue 7151 10160841601 158761575 6059004833 := h79380787.bit (t:=18714848345467) rfl
  have h317523150 : Residue 7151 10160841601 317523150 1531039866 := h158761575.sq (t:=3613041223) rfl
  have h635046300 : Residue 7151 10160841601 635046300 9523557029 := h317523150.sq (t:=230697727) rfl
  have h1270092600 : Residue 7151 10160841601 1270092600 2846654510 := h635046300.sq (t:=8926242731) rfl
  have h2540185200 : Residue 7151 10160841601 2540185200 45260098 := h1270092600.sq (t:=797516802) rfl
  have h5080370400 : Residue 7151 10160841601 5080370400 10160841600 := h2540185200.sq (t:=201604) rfl
  have h10160740800 : Residue 7151 10160841601 10160740800 1 := h5080370400.sq (t:=10160841599) rfl
  have f2 : Tests 7151 10160841601 10160740800 2 := Tests.leaf primeTwo.arith (t:=5080370400) rfl
    (h5080370400.miss (by decide) (by decide) (by decide))
  have h3 : Residue 7151 10160841601 3 10049807916 := h1.bit (t:=35) rfl
  have h6 : Residue 7151 10160841601 6 4943254693 := h3.sq (t:=9939987563) rfl
  have h12 : Residue 7151 10160841601 12 2778325885 := h6.sq (t:=2404895964) rfl
  have h25 : Residue 7151 10160841601 25 3241336419 := h12.bit (t:=5432546685956) rfl
  have h50 : Residue 7151 10160841601 50 2433655528 := h25.sq (t:=1033995233) rfl
  have h100 : Residue 7151 10160841601 100 2382530199 := h50.sq (t:=582892585) rfl
  have h201 : Residue 7151 10160841601 201 6879520963 := h100.bit (t:=3994973704988) rfl
  have h403 : Residue 7151 10160841601 403 10061128747 := h201.bit (t:=33308378691772) rfl
  have h807 : Residue 7151 10160841601 807 919764174 := h403.bit (t:=71241082494185) rfl
  have h1615 : Residue 7151 10160841601 1615 1711616957 := h807.bit (t:=595374288319) rfl
  have h3230 : Residue 7151 10160841601 3230 7103482867 := h1615.sq (t:=288325782) rfl
  have h6460 : Residue 7151 10160841601 6460 4378003899 := h3230.sq (t:=4966071790) rfl
  have h12920 : Residue 7151 10160841601 12920 4805154766 := h6460.sq (t:=1886351435) rfl
  have h25840 : Residue 7151 10160841601 25840 10026375595 := h12920.sq (t:=2272401561) rfl
  have h51680 : Residue 7151 10160841601 51680 909870147 := h25840.sq (t:=9893689078) rfl
  have h103360 : Residue 7151 10160841601 103360 685410512 := h51680.sq (t:=81475897) rfl
  have h206720 : Residue 7151 10160841601 206720 1810340640 := h103360.sq (t:=46235104) rfl
  have h413441 : Residue 7151 10160841601 413441 3194081043 := h206720.bit (t:=2306522517357) rfl
  have h826883 : Residue 7151 10160841601 826883 5076196071 := h413441.bit (t:=7180074647328) rfl
  have h1653766 : Residue 7151 10160841601 1653766 3361286414 := h826883.sq (t:=2535987427) rfl
  have h3307532 : Residue 7151 10160841601 3307532 4873256982 := h1653766.sq (t:=1111940014) rfl
  have h6615065 : Residue 7151 10160841601 6615065 191237918 := h3307532.bit (t:=16713820137406) rfl
  have h13230131 : Residue 7151 10160841601 13230131 6871016059 := h6615065.bit (t:=25738611265) rfl
  have h26460262 : Residue 7151 10160841601 26460262 1304978006 := h13230131.sq (t:=4646353475) rfl
  have h52920525 : Residue 7151 10160841601 52920525 9424166507 := h26460262.bit (t:=1198515020529) rfl
  have h105841050 : Residue 7151 10160841601 105841050 10000796472 := h52920525.sq (t:=8740901377) rfl
  have h211682100 : Residue 7151 10160841601 211682100 8207190544 := h105841050.sq (t:=9843272240) rfl
  have h423364200 : Residue 7151 10160841601 423364200 9792191754 := h211682100.sq (t:=6629172982) rfl
  have h846728400 : Residue 7151 10160841601 846728400 279399466 := h423364200.sq (t:=9436917050) rfl
  have h1693456800 : Residue 7151 10160841601 1693456800 2280307922 := h846728400.sq (t:=7682834) rfl
  have h3386913600 : Residue 7151 10160841601 3386913600 2280307921 := h1693456800.sq (t:=511749363) rfl
  have f3 : Tests 7151 10160841601 10160740800 3 := Tests.leaf primeThree.arith (t:=3386913600) rfl
    (h3386913600.miss (by decide) (by decide) (by decide))
  have h7 : Residue 7151 10160841601 7 9807221365 := h3.bit (t:=71080851066491) rfl
  have h15 : Residue 7151 10160841601 15 2886010629 := h7.bit (t:=67690707477746) rfl
  have h30 : Residue 7151 10160841601 30 9393443234 := h15.sq (t:=819721207) rfl
  have h60 : Residue 7151 10160841601 60 4793313667 := h30.sq (t:=8684002689) rfl
  have h121 : Residue 7151 10160841601 121 5623134412 := h60.bit (t:=16169954425627) rfl
  have h242 : Residue 7151 10160841601 242 5203470967 := h121.sq (t:=3111911577) rfl
  have h484 : Residue 7151 10160841601 484 250271556 := h242.sq (t:=2664750733) rfl
  have h969 : Residue 7151 10160841601 969 2856379532 := h484.bit (t:=44081877604) rfl
  have h1938 : Residue 7151 10160841601 1938 719570203 := h969.sq (t:=802975221) rfl
  have h3876 : Residue 7151 10160841601 3876 9999219507 := h1938.sq (t:=50958502) rfl
  have h7752 : Residue 7151 10160841601 7752 6464262016 := h3876.sq (t:=9840168233) rfl
  have h15504 : Residue 7151 10160841601 15504 8173654376 := h7752.sq (t:=4112521880) rfl
  have h31008 : Residue 7151 10160841601 31008 613475472 := h15504.sq (t:=6575107504) rfl
  have h62016 : Residue 7151 10160841601 62016 7733997718 := h31008.sq (t:=37039466) rfl
  have h124032 : Residue 7151 10160841601 124032 697213095 := h62016.sq (t:=5886788029) rfl
  have h248064 : Residue 7151 10160841601 248064 6700837900 := h124032.sq (t:=47841125) rfl
  have h496129 : Residue 7151 10160841601 496129 1395342773 := h248064.bit (t:=31600599444027) rfl
  have h992259 : Residue 7151 10160841601 992259 9557981956 := h496129.bit (t:=1370247163123) rfl
  have h1984519 : Residue 7151 10160841601 1984519 9352523957 := h992259.bit (t:=64293861377979) rfl
  have h3969039 : Residue 7151 10160841601 3969039 1832172237 := h1984519.bit (t:=61559453486762) rfl
  have h7938078 : Residue 7151 10160841601 7938078 3551679611 := h3969039.sq (t:=330371758) rfl
  have h15876157 : Residue 7151 10160841601 15876157 5613835919 := h7938078.bit (t:=8877785777352) rfl
  have h31752315 : Residue 7151 10160841601 31752315 7677579343 := h15876157.bit (t:=22179743877568) rfl
  have h63504630 : Residue 7151 10160841601 63504630 3652674460 := h31752315.sq (t:=5801214789) rfl
  have h127009260 : Residue 7151 10160841601 127009260 1776840370 := h63504630.sq (t:=1313083230) rfl
  have h254018520 : Residue 7151 10160841601 254018520 5762061577 := h127009260.sq (t:=310718523) rfl
  have h508037040 : Residue 7151 10160841601 508037040 3944954233 := h254018520.sq (t:=3267579096) rfl
  have h1016074080 : Residue 7151 10160841601 1016074080 6359370904 := h508037040.sq (t:=1531631385) rfl
  have h2032148160 : Residue 7151 10160841601 2032148160 27148237 := h1016074080.sq (t:=3980142579) rfl
  have f5 : Tests 7151 10160841601 10160740800 5 := Tests.leaf five_prime.arith (t:=2032148160) rfl
    (h2032148160.miss (by decide) (by decide) (by decide))
  have h5 : Residue 7151 10160841601 5 1315021918 := h2.bit (t:=1840366033) rfl
  have h10 : Residue 7151 10160841601 10 79708637 := h5.sq (t:=170190887) rfl
  have h21 : Residue 7151 10160841601 21 3538105434 := h10.bit (t:=4471444685) rfl
  have h43 : Residue 7151 10160841601 43 8617447047 := h21.bit (t:=8810055372309) rfl
  have h86 : Residue 7151 10160841601 86 2730912547 := h43.sq (t:=7308488462) rfl
  have h173 : Residue 7151 10160841601 173 8741279066 := h86.bit (t:=5248711263693) rfl
  have h346 : Residue 7151 10160841601 346 9842583552 := h173.sq (t:=7520042404) rfl
  have h692 : Residue 7151 10160841601 692 8988025118 := h346.sq (t:=9534293986) rfl
  have h1384 : Residue 7151 10160841601 1384 3647641592 := h692.sq (t:=7950581132) rfl
  have h2768 : Residue 7151 10160841601 2768 6832168027 := h1384.sq (t:=1309467237) rfl
  have h5537 : Residue 7151 10160841601 5537 9187532936 := h2768.bit (t:=32851422083343) rfl
  have h11074 : Residue 7151 10160841601 11074 9006458431 := h5537.sq (t:=8307457665) rfl
  have h22148 : Residue 7151 10160841601 22148 220613497 := h11074.sq (t:=7983225864) rfl
  have h44297 : Residue 7151 10160841601 44297 5461714346 := h22148.bit (t:=34253208213) rfl
  have h88594 : Residue 7151 10160841601 88594 9308181032 := h44297.sq (t:=2935812284) rfl
  have h177189 : Residue 7151 10160841601 177189 3703387427 := h88594.bit (t:=60977096243997) rfl
  have h354378 : Residue 7151 10160841601 354378 6109348445 := h177189.sq (t:=1349797484) rfl
  have h708757 : Residue 7151 10160841601 708757 72932350 := h354378.bit (t:=26267992784425) rfl
  have h1417514 : Residue 7151 10160841601 1417514 8385131808 := h708757.sq (t:=523492) rfl
  have h2835028 : Residue 7151 10160841601 2835028 2528678811 := h1417514.sq (t:=6919745253) rfl
  have h5670056 : Residue 7151 10160841601 5670056 7061966629 := h2835028.sq (t:=629299892) rfl
  have h11340112 : Residue 7151 10160841601 11340112 2405945738 := h5670056.sq (t:=4908193103) rfl
  have h22680225 : Residue 7151 10160841601 22680225 2743332002 := h11340112.bit (t:=4073884890042) rfl
  have h45360450 : Residue 7151 10160841601 45360450 2638007675 := h22680225.sq (t:=740673929) rfl
  have h90720900 : Residue 7151 10160841601 90720900 2642448297 := h45360450.sq (t:=684892528) rfl
  have h181441800 : Residue 7151 10160841601 181441800 2131342348 := h90720900.sq (t:=687200261) rfl
  have h362883600 : Residue 7151 10160841601 362883600 8123715450 := h181441800.sq (t:=447071254) rfl
  have h725767200 : Residue 7151 10160841601 725767200 4668311586 := h362883600.sq (t:=6495008514) rfl
  have h1451534400 : Residue 7151 10160841601 1451534400 5545186050 := h725767200.sq (t:=2144815746) rfl
  have f7 : Tests 7151 10160841601 10160740800 7 := Tests.leaf prime_7.arith (t:=1451534400) rfl
    (h1451534400.miss (by decide) (by decide) (by decide))
  have h24 : Residue 7151 10160841601 24 8906641937 := h12.sq (t:=759690488) rfl
  have h49 : Residue 7151 10160841601 49 4048478727 := h24.bit (t:=55829672904392) rfl
  have h98 : Residue 7151 10160841601 98 7219389055 := h49.sq (t:=1613073074) rfl
  have h196 : Residue 7151 10160841601 196 5675003766 := h98.sq (t:=5129454859) rfl
  have h393 : Residue 7151 10160841601 393 5961670389 := h196.bit (t:=22665714030567) rfl
  have h787 : Residue 7151 10160841601 787 38853393 := h393.bit (t:=25013416738278) rfl
  have h1575 : Residue 7151 10160841601 1575 5353095430 := h787.bit (t:=1062416969) rfl
  have h3150 : Residue 7151 10160841601 3150 659514420 := h1575.sq (t:=2820202480) rfl
  have h6300 : Residue 7151 10160841601 6300 8633080995 := h3150.sq (t:=42807405) rfl
  have h12600 : Residue 7151 10160841601 12600 7421104691 := h6300.sq (t:=7335030934) rfl
  have h25200 : Residue 7151 10160841601 25200 9932225382 := h12600.sq (t:=5420101699) rfl
  have h50400 : Residue 7151 10160841601 50400 8080107358 := h25200.sq (t:=9708752966) rfl
  have h100800 : Residue 7151 10160841601 100800 4161468485 := h50400.sq (t:=6425465279) rfl
  have f100801 : Tests 7151 10160841601 10160740800 100801 := Tests.leaf prime_100801.arith (t:=100800) rfl
    (h100800.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h10160740800 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair (f5.pair (f7.pair f100801))))

theorem hit_72660178288751 : Preimage 720719999 72660178288751 :=
  ray_pin (a:=100800) (b:=7150) (k:=7150) prime_100801 prime_7151 (by decide) rfl rfl
    ord_7151_10160841601_10160740800 ord_100801_7151_7150 rfl rfl (by decide)

theorem ord_4001_180181_180180 : Order 4001 180181 180180 := by
  have h0 := Residue.one 4001 180181
  have h1 : Residue 4001 180181 1 4001 := h0.bit (t:=0) rfl
  have h2 : Residue 4001 180181 2 152073 := h1.sq (t:=88) rfl
  have h5 : Residue 4001 180181 5 98815 := h2.bit (t:=513527594) rfl
  have h10 : Residue 4001 180181 10 35473 := h5.sq (t:=54192) rfl
  have h21 : Residue 4001 180181 21 72164 := h10.bit (t:=27941865) rfl
  have h43 : Residue 4001 180181 43 100208 := h21.bit (t:=115638048) rfl
  have h87 : Residue 4001 180181 87 4607 := h43.bit (t:=222979197) rfl
  have h175 : Residue 4001 180181 175 75511 := h87.bit (t:=471298) rfl
  have h351 : Residue 4001 180181 351 72345 := h175.bit (t:=126613496) rfl
  have h703 : Residue 4001 180181 703 25908 := h351.bit (t:=116218857) rfl
  have h1407 : Residue 4001 180181 1407 104424 := h703.bit (t:=14904840) rfl
  have h2815 : Residue 4001 180181 2815 174706 := h1407.bit (t:=242136470) rfl
  have h5630 : Residue 4001 180181 5630 65579 := h2815.sq (t:=169397) rfl
  have h11261 : Residue 4001 180181 11261 35771 := h5630.bit (t:=95496870) rfl
  have h22522 : Residue 4001 180181 22522 99160 := h11261.sq (t:=7101) rfl
  have h45045 : Residue 4001 180181 45045 70398 := h22522.bit (t:=218339642) rfl
  have h90090 : Residue 4001 180181 90090 180180 := h45045.sq (t:=27504) rfl
  have h180180 : Residue 4001 180181 180180 1 := h90090.sq (t:=180179) rfl
  have f2 : Tests 4001 180181 180180 2 := Tests.leaf primeTwo.arith (t:=90090) rfl
    (h90090.miss (by decide) (by decide) (by decide))
  have h3 : Residue 4001 180181 3 153017 := h1.bit (t:=355464) rfl
  have h7 : Residue 4001 180181 7 178276 := h3.bit (t:=519922873) rfl
  have h14 : Residue 4001 180181 14 25405 := h7.sq (t:=176391) rfl
  have h29 : Residue 4001 180181 29 34877 := h14.bit (t:=14331708) rfl
  have h58 : Residue 4001 180181 58 3198 := h29.sq (t:=6751) rfl
  have h117 : Residue 4001 180181 117 118285 := h58.bit (t:=227099) rfl
  have h234 : Residue 4001 180181 234 106394 := h117.sq (t:=77651) rfl
  have h469 : Residue 4001 180181 469 71948 := h234.bit (t:=251358648) rfl
  have h938 : Residue 4001 180181 938 94755 := h469.sq (t:=28729) rfl
  have h1876 : Residue 4001 180181 1876 90795 := h938.sq (t:=49830) rfl
  have h3753 : Residue 4001 180181 3753 137655 := h1876.bit (t:=183055770) rfl
  have h7507 : Residue 4001 180181 7507 44415 := h3753.bit (t:=420768810) rfl
  have h15015 : Residue 4001 180181 15015 94829 := h7507.bit (t:=43804516) rfl
  have h30030 : Residue 4001 180181 30030 65893 := h15015.sq (t:=49908) rfl
  have h60060 : Residue 4001 180181 60060 65892 := h30030.sq (t:=24097) rfl
  have f3 : Tests 4001 180181 180180 3 := Tests.leaf primeThree.arith (t:=60060) rfl
    (h60060.miss (by decide) (by decide) (by decide))
  have h4 : Residue 4001 180181 4 146160 := h2.sq (t:=128349) rfl
  have h8 : Residue 4001 180181 8 125878 := h4.sq (t:=118562) rfl
  have h17 : Residue 4001 180181 17 171991 := h8.bit (t:=351851353) rfl
  have h35 : Residue 4001 180181 35 164926 := h17.bit (t:=656857255) rfl
  have h70 : Residue 4001 180181 70 101354 := h35.sq (t:=150962) rfl
  have h140 : Residue 4001 180181 140 154144 := h70.sq (t:=57012) rfl
  have h281 : Residue 4001 180181 281 33072 := h140.bit (t:=527609744) rfl
  have h563 : Residue 4001 180181 563 59395 := h281.bit (t:=24287369) rfl
  have h1126 : Residue 4001 180181 1126 2226 := h563.sq (t:=19579) rfl
  have h2252 : Residue 4001 180181 2252 90189 := h1126.sq (t:=27) rfl
  have h4504 : Residue 4001 180181 4504 144838 := h2252.sq (t:=45143) rfl
  have h9009 : Residue 4001 180181 9009 47009 := h4504.bit (t:=465826935) rfl
  have h18018 : Residue 4001 180181 18018 106297 := h9009.sq (t:=12264) rfl
  have h36036 : Residue 4001 180181 36036 81880 := h18018.sq (t:=62709) rfl
  have f5 : Tests 4001 180181 180180 5 := Tests.leaf five_prime.arith (t:=36036) rfl
    (h36036.miss (by decide) (by decide) (by decide))
  have h6 : Residue 4001 180181 6 41701 := h3.sq (t:=129948) rfl
  have h12 : Residue 4001 180181 12 46570 := h6.sq (t:=9651) rfl
  have h25 : Residue 4001 180181 25 54862 := h12.bit (t:=48158398) rfl
  have h50 : Residue 4001 180181 50 95620 := h25.sq (t:=16704) rfl
  have h100 : Residue 4001 180181 100 79736 := h50.sq (t:=50744) rfl
  have h201 : Residue 4001 180181 201 152074 := h100.bit (t:=141178462) rfl
  have h402 : Residue 4001 180181 402 89945 := h201.sq (t:=128351) rfl
  have h804 : Residue 4001 180181 804 156306 := h402.sq (t:=44899) rfl
  have h1608 : Residue 4001 180181 1608 103122 := h804.sq (t:=135594) rfl
  have h3217 : Residue 4001 180181 3217 165979 := h1608.bit (t:=236136005) rfl
  have h6435 : Residue 4001 180181 6435 15796 := h3217.bit (t:=611738545) rfl
  have h12870 : Residue 4001 180181 12870 143112 := h6435.sq (t:=1384) rfl
  have h25740 : Residue 4001 180181 25740 50455 := h12870.sq (t:=113669) rfl
  have f7 : Tests 4001 180181 180180 7 := Tests.leaf prime_7.arith (t:=25740) rfl
    (h25740.miss (by decide) (by decide) (by decide))
  have h15 : Residue 4001 180181 15 23321 := h7.bit (t:=705740955) rfl
  have h31 : Residue 4001 180181 31 42105 := h15.bit (t:=12076856) rfl
  have h63 : Residue 4001 180181 63 153077 := h31.bit (t:=39366508) rfl
  have h127 : Residue 4001 180181 127 48858 := h63.bit (t:=520330691) rfl
  have h255 : Residue 4001 180181 255 124025 := h127.bit (t:=53006719) rfl
  have h511 : Residue 4001 180181 511 171355 := h255.bit (t:=341568670) rfl
  have h1023 : Residue 4001 180181 1023 34630 := h511.bit (t:=652008295) rfl
  have h2047 : Residue 4001 180181 2047 140567 := h1023.bit (t:=26629593) rfl
  have h4095 : Residue 4001 180181 4095 108714 := h2047.bit (t:=438759275) rfl
  have h8190 : Residue 4001 180181 8190 121463 := h4095.sq (t:=65593) rfl
  have h16380 : Residue 4001 180181 16380 40089 := h8190.sq (t:=81880) rfl
  have f11 : Tests 4001 180181 180180 11 := Tests.leaf prime_11.arith (t:=16380) rfl
    (h16380.miss (by decide) (by decide) (by decide))
  have h13 : Residue 4001 180181 13 19416 := h6.bit (t:=38614685) rfl
  have h27 : Residue 4001 180181 27 108083 := h13.bit (t:=8371033) rfl
  have h54 : Residue 4001 180181 54 79935 := h27.sq (t:=64834) rfl
  have h108 : Residue 4001 180181 108 25603 := h54.sq (t:=35462) rfl
  have h216 : Residue 4001 180181 216 15131 := h108.sq (t:=3638) rfl
  have h433 : Residue 4001 180181 433 89967 := h216.bit (t:=5083874) rfl
  have h866 : Residue 4001 180181 866 150388 := h433.sq (t:=44921) rfl
  have h1732 : Residue 4001 180181 1732 51243 := h866.sq (t:=125521) rfl
  have h3465 : Residue 4001 180181 3465 40741 := h1732.bit (t:=58308068) rfl
  have h6930 : Residue 4001 180181 6930 1709 := h3465.sq (t:=9212) rfl
  have h13860 : Residue 4001 180181 13860 37785 := h6930.sq (t:=16) rfl
  have f13 : Tests 4001 180181 180180 13 := Tests.leaf prime_13.arith (t:=13860) rfl
    (h13860.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h180180 (((f2.pair f2).pair (f3.pair f3)).pair ((f5.pair f7).pair (f11.pair f13)))

theorem prime_180181 : Prime 180181 := lucas (a:=4001) (k:=180180) (by decide) rfl ord_4001_180181_180180

theorem ord_180181_4001_4000 : Order 180181 4001 4000 := by
  have h0 := Residue.one 180181 4001
  have h1 : Residue 180181 4001 1 136 := h0.bit (t:=45) rfl
  have h3 : Residue 180181 4001 3 2828 := h1.bit (t:=832948) rfl
  have h7 : Residue 180181 4001 7 3575 := h3.bit (t:=360163129) rfl
  have h15 : Residue 180181 4001 15 2568 := h7.bit (t:=575562557) rfl
  have h31 : Residue 180181 4001 31 703 := h15.bit (t:=296982241) rfl
  have h62 : Residue 180181 4001 62 2086 := h31.sq (t:=123) rfl
  have h125 : Residue 180181 4001 125 1946 := h62.bit (t:=195960730) rfl
  have h250 : Residue 180181 4001 250 1970 := h125.sq (t:=946) rfl
  have h500 : Residue 180181 4001 500 3931 := h250.sq (t:=969) rfl
  have h1000 : Residue 180181 4001 1000 899 := h500.sq (t:=3862) rfl
  have h2000 : Residue 180181 4001 2000 4000 := h1000.sq (t:=201) rfl
  have h4000 : Residue 180181 4001 4000 1 := h2000.sq (t:=3999) rfl
  have f2 : Tests 180181 4001 4000 2 := Tests.leaf primeTwo.arith (t:=2000) rfl
    (h2000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 180181 4001 6 3586 := h3.sq (t:=1998) rfl
  have h12 : Residue 180181 4001 12 182 := h6.sq (t:=3214) rfl
  have h25 : Residue 180181 4001 25 3739 := h12.bit (t:=1491705) rfl
  have h50 : Residue 180181 4001 50 627 := h25.sq (t:=3494) rfl
  have h100 : Residue 180181 4001 100 1031 := h50.sq (t:=98) rfl
  have h200 : Residue 180181 4001 200 2696 := h100.sq (t:=265) rfl
  have h400 : Residue 180181 4001 400 2600 := h200.sq (t:=1816) rfl
  have h800 : Residue 180181 4001 800 2311 := h400.sq (t:=1689) rfl
  have f5 : Tests 180181 4001 4000 5 := Tests.leaf five_prime.arith (t:=800) rfl
    (h800.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h4000 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f5).pair (f5.pair f5)))

theorem prime_4001 : Prime 4001 := lucas (a:=180181) (k:=4000) (by decide) rfl ord_180181_4001_4000

theorem ord_4001_32465192761_32465012580 : Order 4001 32465192761 32465012580 := by
  have h0 := Residue.one 4001 32465192761
  have h1 : Residue 4001 32465192761 1 4001 := h0.bit (t:=0) rfl
  have h3 : Residue 4001 32465192761 3 31582819240 := h1.bit (t:=1) rfl
  have h7 : Residue 4001 32465192761 7 6406333550 := h3.bit (t:=122928435646050) rfl
  have h15 : Residue 4001 32465192761 15 9597364286 := h7.bit (t:=5057893249974) rfl
  have h30 : Residue 4001 32465192761 30 9643369903 := h15.sq (t:=2837174013) rfl
  have h60 : Residue 4001 32465192761 60 1613541790 := h30.sq (t:=2864439579) rfl
  have h120 : Residue 4001 32465192761 120 30955530195 := h60.sq (t:=80194105) rfl
  have h241 : Residue 4001 32465192761 241 29874933760 := h120.bit (t:=118093789606865) rfl
  have h483 : Residue 4001 32465192761 483 3840280529 := h241.bit (t:=109992853164711) rfl
  have h967 : Residue 4001 32465192761 967 20107549290 := h483.bit (t:=1817508565391) rfl
  have h1935 : Residue 4001 32465192761 1935 4726990277 := h967.bit (t:=49827471509143) rfl
  have h3870 : Residue 4001 32465192761 3870 31067273630 := h1935.sq (t:=688258259) rfl
  have h7740 : Residue 4001 32465192761 7740 29509837985 := h3870.sq (t:=29729547515) rfl
  have h15480 : Residue 4001 32465192761 15480 5368641436 := h7740.sq (t:=26823513549) rfl
  have h30961 : Residue 4001 32465192761 30961 28042113609 := h15480.bit (t:=3552052397567) rfl
  have h61922 : Residue 4001 32465192761 61922 8600832860 := h30961.sq (t:=24221637661) rfl
  have h123844 : Residue 4001 32465192761 123844 891297282 := h61922.sq (t:=2278573438) rfl
  have h247688 : Residue 4001 32465192761 247688 12207744987 := h123844.sq (t:=24469617) rfl
  have h495376 : Residue 4001 32465192761 495376 25744556170 := h247688.sq (t:=4590425159) rfl
  have h990753 : Residue 4001 32465192761 990753 4664569917 := h495376.bit (t:=81681063508703) rfl
  have h1981507 : Residue 4001 32465192761 1981507 1171433199 := h990753.bit (t:=2681475169290) rfl
  have h3963014 : Residue 4001 32465192761 3963014 25266804359 := h1981507.sq (t:=42268522) rfl
  have h7926028 : Residue 4001 32465192761 7926028 24286445323 := h3963014.sq (t:=19664488278) rfl
  have h15852056 : Residue 4001 32465192761 15852056 9002454827 := h7926028.sq (t:=18168117182) rfl
  have h31704113 : Residue 4001 32465192761 31704113 5404954965 := h15852056.bit (t:=9987860482724) rfl
  have h63408227 : Residue 4001 32465192761 63408227 3235718262 := h31704113.bit (t:=3600267125883) rfl
  have h126816455 : Residue 4001 32465192761 126816455 26669310784 := h63408227.bit (t:=1290303768260) rfl
  have h253632910 : Residue 4001 32465192761 253632910 23926297490 := h126816455.sq (t:=21908144606) rfl
  have h507265821 : Residue 4001 32465192761 507265821 13513218303 := h253632910.bit (t:=70550738167277) rfl
  have h1014531643 : Residue 4001 32465192761 1014531643 22469937684 := h507265821.bit (t:=22504436923125) rfl
  have h2029063286 : Residue 4001 32465192761 2029063286 6249935549 := h1014531643.sq (t:=15551982187) rfl
  have h4058126572 : Residue 4001 32465192761 4058126572 22830635350 := h2029063286.sq (t:=1203186891) rfl
  have h8116253145 : Residue 4001 32465192761 8116253145 6483343140 := h4058126572.bit (t:=64237193821760) rfl
  have h16232506290 : Residue 4001 32465192761 16232506290 32465192760 := h8116253145.sq (t:=1294732440) rfl
  have h32465012580 : Residue 4001 32465192761 32465012580 1 := h16232506290.sq (t:=32465192759) rfl
  have f2 : Tests 4001 32465192761 32465012580 2 := Tests.leaf primeTwo.arith (t:=16232506290) rfl
    (h16232506290.miss (by decide) (by decide) (by decide))
  have h2 : Residue 4001 32465192761 2 16008001 := h1.sq (t:=0) rfl
  have h5 : Residue 4001 32465192761 5 17255492642 := h2.bit (t:=31580919) rfl
  have h10 : Residue 4001 32465192761 10 16933626034 := h5.sq (t:=9171423330) rfl
  have h20 : Residue 4001 32465192761 20 29781346391 := h10.sq (t:=8832465365) rfl
  have h40 : Residue 4001 32465192761 40 24858823267 := h20.sq (t:=27319369374) rfl
  have h80 : Residue 4001 32465192761 80 22654516260 := h40.sq (t:=19034573389) rfl
  have h161 : Residue 4001 32465192761 161 2991898905 := h80.bit (t:=63249944952495) rfl
  have h322 : Residue 4001 32465192761 322 17030484137 := h161.sq (t:=275724808) rfl
  have h645 : Residue 4001 32465192761 645 23672539474 := h322.bit (t:=35744115419095) rfl
  have h1290 : Residue 4001 32465192761 1290 27049758487 := h645.sq (t:=17261228949) rfl
  have h2580 : Residue 4001 32465192761 2580 30504280186 := h1290.sq (t:=22537658703) rfl
  have h5160 : Residue 4001 32465192761 5160 14411242644 := h2580.sq (t:=28661807632) rfl
  have h10320 : Residue 4001 32465192761 10320 25128461293 := h5160.sq (t:=6397125563) rfl
  have h20640 : Residue 4001 32465192761 20640 1795431901 := h10320.sq (t:=19449740268) rfl
  have h41281 : Residue 4001 32465192761 41281 17244801470 := h20640.bit (t:=397272442371) rfl
  have h82562 : Residue 4001 32465192761 82562 18632797925 := h41281.sq (t:=9160061975) rfl
  have h165125 : Residue 4001 32465192761 165125 13880174607 := h82562.bit (t:=42786495230138) rfl
  have h330251 : Residue 4001 32465192761 330251 24106170751 := h165125.bit (t:=23743264160018) rfl
  have h660502 : Residue 4001 32465192761 660502 21852623535 := h330251.sq (t:=17899399906) rfl
  have h1321004 : Residue 4001 32465192761 1321004 32046752372 := h660502.sq (t:=14709204373) rfl
  have h2642009 : Residue 4001 32465192761 2642009 19854409192 := h1321004.bit (t:=126566454570472) rfl
  have h5284018 : Residue 4001 32465192761 5284018 12843802562 := h2642009.sq (t:=12142159982) rfl
  have h10568037 : Residue 4001 32465192761 10568037 29836971937 := h5284018.bit (t:=20330020065787) rfl
  have h21136075 : Residue 4001 32465192761 21136075 3533019098 := h10568037.bit (t:=109713496808511) rfl
  have h42272151 : Residue 4001 32465192761 42272151 10669945702 := h21136075.bit (t:=1538305297582) rfl
  have h84544303 : Residue 4001 32465192761 84544303 14503404818 := h42272151.bit (t:=14030559320226) rfl
  have h169088607 : Residue 4001 32465192761 169088607 73662182 := h84544303.bit (t:=25923313014222) rfl
  have h338177214 : Residue 4001 32465192761 338177214 14599698628 := h169088607.sq (t:=167136) rfl
  have h676354428 : Residue 4001 32465192761 676354428 13499018372 := h338177214.sq (t:=6565530092) rfl
  have h1352708857 : Residue 4001 32465192761 1352708857 28803690245 := h676354428.bit (t:=22457165644899) rfl
  have h2705417715 : Residue 4001 32465192761 2705417715 15118541996 := h1352708857.bit (t:=102246118294389) rfl
  have h5410835430 : Residue 4001 32465192761 5410835430 17620686607 := h2705417715.sq (t:=7040472969) rfl
  have h10821670860 : Residue 4001 32465192761 10821670860 17620686606 := h5410835430.sq (t:=9563737963) rfl
  have f3 : Tests 4001 32465192761 32465012580 3 := Tests.leaf primeThree.arith (t:=10821670860) rfl
    (h10821670860.miss (by decide) (by decide) (by decide))
  have h6 : Residue 4001 32465192761 6 18226250756 := h3.sq (t:=30724427804) rfl
  have h12 : Residue 4001 32465192761 12 18771122969 := h6.sq (t:=10232380847) rfl
  have h24 : Residue 4001 32465192761 24 24664002388 := h12.sq (t:=10853317893) rfl
  have h48 : Residue 4001 32465192761 48 25384646488 := h24.sq (t:=18737391096) rfl
  have h96 : Residue 4001 32465192761 96 27295577313 := h48.sq (t:=19848342871) rfl
  have h193 : Residue 4001 32465192761 193 4847440202 := h96.bit (t:=91819544516047) rfl
  have h387 : Residue 4001 32465192761 387 2514489244 := h193.bit (t:=2895846157960) rfl
  have h774 : Residue 4001 32465192761 774 2171490252 := h387.sq (t:=194751844) rfl
  have h1548 : Residue 4001 32465192761 1548 2279326044 := h774.sq (t:=145243860) rfl
  have h3096 : Residue 4001 32465192761 3096 9124558726 := h1548.sq (t:=160027610) rfl
  have h6192 : Residue 4001 32465192761 6192 20934304334 := h3096.sq (t:=2564518022) rfl
  have h12384 : Residue 4001 32465192761 12384 2983214127 := h6192.sq (t:=13498921789) rfl
  have h24768 : Residue 4001 32465192761 24768 13257803446 := h12384.sq (t:=274126403) rfl
  have h49537 : Residue 4001 32465192761 49537 13829700244 := h24768.bit (t:=21661758899152) rfl
  have h99075 : Residue 4001 32465192761 99075 13317696758 := h49537.bit (t:=23570896424298) rfl
  have h198150 : Residue 4001 32465192761 198150 27893871551 := h99075.sq (t:=5463113933) rfl
  have h396301 : Residue 4001 32465192761 396301 17166143655 := h198150.bit (t:=95888860768586) rfl
  have h792602 : Residue 4001 32465192761 792602 2075511622 := h396301.sq (t:=9076689923) rfl
  have h1585205 : Residue 4001 32465192761 1585205 706781621 := h792602.bit (t:=530885550183) rfl
  have h3170411 : Residue 4001 32465192761 3170411 17206404171 := h1585205.bit (t:=61563182270) rfl
  have h6340822 : Residue 4001 32465192761 6340822 12003092466 := h3170411.sq (t:=9119315775) rfl
  have h12681645 : Residue 4001 32465192761 12681645 24626724417 := h6340822.bit (t:=17755661993499) rfl
  have h25363291 : Residue 4001 32465192761 25363291 12448841036 := h12681645.bit (t:=74741854005373) rfl
  have h50726582 : Residue 4001 32465192761 50726582 18361570813 := h25363291.sq (t:=4773532203) rfl
  have h101453164 : Residue 4001 32465192761 101453164 11114028816 := h50726582.sq (t:=10384884673) rfl
  have h202906328 : Residue 4001 32465192761 202906328 25253456671 := h101453164.sq (t:=3804740585) rfl
  have h405812657 : Residue 4001 32465192761 405812657 21381085509 := h202906328.bit (t:=78594513551612) rfl
  have h811625314 : Residue 4001 32465192761 811625314 20021928244 := h405812657.sq (t:=14081259917) rfl
  have h1623250629 : Residue 4001 32465192761 1623250629 27819092504 := h811625314.bit (t:=49404028857912) rfl
  have h3246501258 : Residue 4001 32465192761 3246501258 32369983309 := h1623250629.sq (t:=23837896587) rfl
  have h6493002516 : Residue 4001 32465192761 6493002516 6022992167 := h3246501258.sq (t:=32275053074) rfl
  have f5 : Tests 4001 32465192761 32465012580 5 := Tests.leaf five_prime.arith (t:=6493002516) rfl
    (h6493002516.miss (by decide) (by decide) (by decide))
  have h4 : Residue 4001 32465192761 4 8329553428 := h2.sq (t:=7893) rfl
  have h8 : Residue 4001 32465192761 8 16703445121 := h4.sq (t:=2137102983) rfl
  have h17 : Residue 4001 32465192761 17 7432277879 := h8.bit (t:=34384496926842) rfl
  have h34 : Residue 4001 32465192761 34 3694119630 := h17.sq (t:=1701476251) rfl
  have h69 : Residue 4001 32465192761 69 16395401423 := h34.bit (t:=1681792752157) rfl
  have h138 : Residue 4001 32465192761 138 13816843669 := h69.sq (t:=8279919660) rfl
  have h276 : Residue 4001 32465192761 276 13967280045 := h138.sq (t:=5880302956) rfl
  have h552 : Residue 4001 32465192761 552 31283147071 := h276.sq (t:=6009048314) rfl
  have h1105 : Residue 4001 32465192761 1105 15119902802 := h552.bit (t:=120606701052999) rfl
  have h2211 : Residue 4001 32465192761 2211 8949631767 := h1105.bit (t:=28174003498517) rfl
  have h4423 : Residue 4001 32465192761 4423 16538007389 := h2211.bit (t:=9870994246900) rfl
  have h8846 : Residue 4001 32465192761 8846 814288738 := h4423.sq (t:=8424582303) rfl
  have h17692 : Residue 4001 32465192761 17692 6215509895 := h8846.sq (t:=20423909) rfl
  have h35384 : Residue 4001 32465192761 35384 29786330325 := h17692.sq (t:=1189968700) rfl
  have h70768 : Residue 4001 32465192761 70768 30096499606 := h35384.sq (t:=27328513979) rfl
  have h141536 : Residue 4001 32465192761 141536 24951627668 := h70768.sq (t:=27900628688) rfl
  have h283072 : Residue 4001 32465192761 283072 21771082599 := h141536.sq (t:=19176960625) rfl
  have h566144 : Residue 4001 32465192761 566144 3019840312 := h283072.sq (t:=14599637249) rfl
  have h1132289 : Residue 4001 32465192761 1132289 5019194805 := h566144.bit (t:=1123876323299) rfl
  have h2264579 : Residue 4001 32465192761 2264579 32256937109 := h1132289.bit (t:=3104693048356) rfl
  have h4529159 : Residue 4001 32465192761 4529159 2957860238 := h2264579.bit (t:=128232119465763) rfl
  have h9058318 : Residue 4001 32465192761 9058318 12493529359 := h4529159.sq (t:=269486685) rfl
  have h18116636 : Residue 4001 32465192761 18116636 534328116 := h9058318.sq (t:=4807865365) rfl
  have h36233272 : Residue 4001 32465192761 36233272 1087576621 := h18116636.sq (t:=8794235) rfl
  have h72466545 : Residue 4001 32465192761 72466545 17376579180 := h36233272.bit (t:=145770717701) rfl
  have h144933091 : Residue 4001 32465192761 144933091 23697925426 := h72466545.bit (t:=37211667597134) rfl
  have h289866183 : Residue 4001 32465192761 289866183 31744919238 := h144933091.bit (t:=69210378210158) rfl
  have h579732367 : Residue 4001 32465192761 579732367 22798496313 := h289866183.bit (t:=124193543506371) rfl
  have h1159464735 : Residue 4001 32465192761 1159464735 6407792699 := h579732367.bit (t:=64056465744070) rfl
  have h2318929470 : Residue 4001 32465192761 2318929470 14260568357 := h1159464735.sq (t:=1264733204) rfl
  have h4637858940 : Residue 4001 32465192761 4637858940 10076492699 := h2318929470.sq (t:=6264056750) rfl
  have f7 : Tests 4001 32465192761 32465012580 7 := Tests.leaf prime_7.arith (t:=4637858940) rfl
    (h4637858940.miss (by decide) (by decide) (by decide))
  have h21 : Residue 4001 32465192761 21 7909477521 := h10.bit (t:=35338693929035) rfl
  have h43 : Residue 4001 32465192761 43 2055965418 := h21.bit (t:=7709854067343) rfl
  have h87 : Residue 4001 32465192761 87 18289457193 := h43.bit (t:=520933367571) rfl
  have h175 : Residue 4001 32465192761 175 13259595301 := h87.bit (t:=41224196380268) rfl
  have h351 : Residue 4001 32465192761 351 8806598901 := h175.bit (t:=21667614673700) rfl
  have h703 : Residue 4001 32465192761 703 24180135927 := h351.bit (t:=9557999402034) rfl
  have h1407 : Residue 4001 32465192761 1407 15341075126 := h703.bit (t:=72055650184723) rfl
  have h2814 : Residue 4001 32465192761 2814 17010345504 := h1407.sq (t:=7249258852) rfl
  have h5629 : Residue 4001 32465192761 5629 8222870776 := h2814.bit (t:=35659630208840) rfl
  have h11258 : Residue 4001 32465192761 11258 9805876413 := h5629.sq (t:=2082710683) rfl
  have h22517 : Residue 4001 32465192761 22517 23249065971 := h11258.bit (t:=11850137682918) rfl
  have h45034 : Residue 4001 32465192761 45034 8455589741 := h22517.sq (t:=16649187100) rfl
  have h90068 : Residue 4001 32465192761 90068 5322529485 := h45034.sq (t:=2202266236) rfl
  have h180137 : Residue 4001 32465192761 180137 32440310268 := h90068.bit (t:=3491296374837) rfl
  have h360274 : Residue 4001 32465192761 360274 27231942779 := h180137.sq (t:=32415446845) rfl
  have h720548 : Residue 4001 32465192761 720548 6925149088 := h360274.sq (t:=22842270273) rfl
  have h1441096 : Residue 4001 32465192761 1441096 9341920444 := h720548.sq (t:=1477203300) rfl
  have h2882192 : Residue 4001 32465192761 2882192 30910830911 := h1441096.sq (t:=2688155225) rfl
  have h5764384 : Residue 4001 32465192761 5764384 10203989402 := h2882192.sq (t:=29430888479) rfl
  have h11528768 : Residue 4001 32465192761 11528768 14302805335 := h5764384.sq (t:=3207170229) rfl
  have h23057537 : Residue 4001 32465192761 23057537 24938898298 := h11528768.bit (t:=25211171178607) rfl
  have h46115074 : Residue 4001 32465192761 46115074 2861584577 := h23057537.sq (t:=19157398907) rfl
  have h92230149 : Residue 4001 32465192761 92230149 4934013317 := h46115074.bit (t:=1009168621692) rfl
  have h184460298 : Residue 4001 32465192761 184460298 23965841000 := h92230149.sq (t:=749864249) rfl
  have h368920597 : Residue 4001 32465192761 368920597 16298852512 := h184460298.bit (t:=70784132341408) rfl
  have h737841195 : Residue 4001 32465192761 737841195 22331561673 := h368920597.bit (t:=32738940848111) rfl
  have h1475682390 : Residue 4001 32465192761 1475682390 743368088 := h737841195.sq (t:=15361025281) rfl
  have h2951364780 : Residue 4001 32465192761 2951364780 29745941198 := h1475682390.sq (t:=17021186) rfl
  have f11 : Tests 4001 32465192761 32465012580 11 := Tests.leaf prime_11.arith (t:=2951364780) rfl
    (h2951364780.miss (by decide) (by decide) (by decide))
  have h9 : Residue 4001 32465192761 9 17117226983 := h4.bit (t:=8550549037041) rfl
  have h18 : Residue 4001 32465192761 18 30892417564 := h9.sq (t:=9025033725) rfl
  have h37 : Residue 4001 32465192761 37 21423657841 := h18.bit (t:=117612737474455) rfl
  have h74 : Residue 4001 32465192761 74 3820697468 := h37.sq (t:=14137390733) rfl
  have h148 : Residue 4001 32465192761 148 4551378964 := h74.sq (t:=449642460) rfl
  have h297 : Residue 4001 32465192761 297 6339041690 := h148.bit (t:=2552916212646) rfl
  have h595 : Residue 4001 32465192761 595 22858241203 := h297.bit (t:=4952195504377) rfl
  have h1190 : Residue 4001 32465192761 1190 18445211139 := h595.sq (t:=16094134870) rfl
  have h2381 : Residue 4001 32465192761 2381 2857359920 := h1190.bit (t:=41929320786241) rfl
  have h4763 : Residue 4001 32465192761 4763 3767628945 := h2381.bit (t:=1006191079655) rfl
  have h9526 : Residue 4001 32465192761 9526 41951738 := h4763.sq (t:=437238367) rfl
  have h19052 : Residue 4001 32465192761 19052 10221646834 := h9526.sq (t:=54210) rfl
  have h38105 : Residue 4001 32465192761 38105 16532991947 := h19052.bit (t:=12876336239169) rfl
  have h76211 : Residue 4001 32465192761 76211 14769346784 := h38105.bit (t:=33686312561025) rfl
  have h152423 : Residue 4001 32465192761 152423 16776048363 := h76211.bit (t:=26882715828413) rfl
  have h304847 : Residue 4001 32465192761 304847 22079110666 := h152423.bit (t:=34684058055623) rfl
  have h609694 : Residue 4001 32465192761 609694 1785901585 := h304847.sq (t:=15015685611) rfl
  have h1219388 : Residue 4001 32465192761 1219388 10500325816 := h609694.sq (t:=98241969) rfl
  have h2438777 : Residue 4001 32465192761 2438777 15908643383 := h1219388.bit (t:=13588018067793) rfl
  have h4877555 : Residue 4001 32465192761 4877555 474084737 := h2438777.bit (t:=31190106571632) rfl
  have h9755111 : Residue 4001 32465192761 9755111 26654068706 := h4877555.bit (t:=27698899383) rfl
  have h19510223 : Residue 4001 32465192761 19510223 26778189349 := h9755111.bit (t:=87554322398167) rfl
  have h39020447 : Residue 4001 32465192761 39020447 17712345566 := h19510223.bit (t:=88371653659635) rfl
  have h78040895 : Residue 4001 32465192761 78040895 24459036255 := h39020447.bit (t:=38663638260941) rfl
  have h156081791 : Residue 4001 32465192761 156081791 15966498360 := h78040895.bit (t:=73727455745265) rfl
  have h312163582 : Residue 4001 32465192761 312163582 4656726702 := h156081791.sq (t:=7852381218) rfl
  have h624327165 : Residue 4001 32465192761 624327165 25454751154 := h312163582.bit (t:=2672465247650) rfl
  have h1248654330 : Residue 4001 32465192761 1248654330 31068971901 := h624327165.sq (t:=19958124415) rfl
  have h2497308660 : Residue 4001 32465192761 2497308660 97515706 := h1248654330.sq (t:=29732797895) rfl
  have f13 : Tests 4001 32465192761 32465012580 13 := Tests.leaf prime_13.arith (t:=2497308660) rfl
    (h2497308660.miss (by decide) (by decide) (by decide))
  have h2815 : Residue 4001 32465192761 2815 11348334448 := h1407.bit (t:=29004284668948) rfl
  have h5630 : Residue 4001 32465192761 5630 12465707883 := h2815.sq (t:=3966854461) rfl
  have h11261 : Residue 4001 32465192761 11261 22888428201 := h5630.bit (t:=19150691343408) rfl
  have h22522 : Residue 4001 32465192761 22522 3258312183 := h11261.sq (t:=16136671338) rfl
  have h45045 : Residue 4001 32465192761 45045 13069138871 := h22522.bit (t:=1308386185738) rfl
  have h90090 : Residue 4001 32465192761 90090 15325294954 := h45045.sq (t:=5261092767) rfl
  have h180180 : Residue 4001 32465192761 180180 1814602852 := h90090.sq (t:=7234353024) rfl
  have f180181 : Tests 4001 32465192761 32465012580 180181 := Tests.leaf prime_180181.arith (t:=180180) rfl
    (h180180.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h32465012580 (((f2.pair f2).pair (f3.pair f3)).pair ((f5.pair f7).pair (f11.pair (f13.pair f180181))))

theorem hit_129893236236761 : Preimage 720719999 129893236236761 :=
  ray_pin (a:=180180) (b:=4000) (k:=4000) prime_180181 prime_4001 (by decide) rfl rfl
    ord_4001_32465192761_32465012580 ord_180181_4001_4000 rfl rfl (by decide)

theorem ord_3301_218401_218400 : Order 3301 218401 218400 := by
  have h0 := Residue.one 3301 218401
  have h1 : Residue 3301 218401 1 3301 := h0.bit (t:=0) rfl
  have h3 : Residue 3301 218401 3 127206 := h1.bit (t:=164695) rfl
  have h6 : Residue 3301 218401 6 36346 := h3.sq (t:=74090) rfl
  have h13 : Residue 3301 218401 13 69515 := h6.bit (t:=19966601) rfl
  have h26 : Residue 3301 218401 26 213100 := h13.sq (t:=22125) rfl
  have h53 : Residue 3301 218401 53 155978 := h26.bit (t:=686369222) rfl
  have h106 : Residue 3301 218401 106 138688 := h53.sq (t:=111396) rfl
  have h213 : Residue 3301 218401 213 119120 := h106.bit (t:=290715824) rfl
  have h426 : Residue 3301 218401 426 61430 := h213.sq (t:=64970) rfl
  have h853 : Residue 3301 218401 853 41723 := h426.bit (t:=57036377) rfl
  have h1706 : Residue 3301 218401 1706 152759 := h853.sq (t:=7970) rfl
  have h3412 : Residue 3301 218401 3412 38835 := h1706.sq (t:=106846) rfl
  have h6825 : Residue 3301 218401 6825 10434 := h3412.bit (t:=22794891) rfl
  have h13650 : Residue 3301 218401 13650 104658 := h6825.sq (t:=498) rfl
  have h27300 : Residue 3301 218401 27300 50012 := h13650.sq (t:=50152) rfl
  have h54600 : Residue 3301 218401 54600 71892 := h27300.sq (t:=11452) rfl
  have h109200 : Residue 3301 218401 109200 218400 := h54600.sq (t:=23664) rfl
  have h218400 : Residue 3301 218401 218400 1 := h109200.sq (t:=218399) rfl
  have f2 : Tests 3301 218401 218400 2 := Tests.leaf primeTwo.arith (t:=109200) rfl
    (h109200.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3301 218401 2 194952 := h1.sq (t:=49) rfl
  have h4 : Residue 3301 218401 4 140284 := h2.sq (t:=174020) rfl
  have h8 : Residue 3301 218401 8 141749 := h4.sq (t:=90107) rfl
  have h17 : Residue 3301 218401 17 19209 := h8.bit (t:=303690292) rfl
  have h35 : Residue 3301 218401 35 11184 := h17.bit (t:=5576997) rfl
  have h71 : Residue 3301 218401 71 35319 := h35.bit (t:=1890537) rfl
  have h142 : Residue 3301 218401 142 143650 := h71.sq (t:=5711) rfl
  have h284 : Residue 3301 218401 284 140817 := h142.sq (t:=94483) rfl
  have h568 : Residue 3301 218401 568 145496 := h284.sq (t:=90793) rfl
  have h1137 : Residue 3301 218401 1137 102390 := h568.bit (t:=319958026) rfl
  have h2275 : Residue 3301 218401 2275 129486 := h1137.bit (t:=158455014) rfl
  have h4550 : Residue 3301 218401 4550 197827 := h2275.sq (t:=76769) rfl
  have h9100 : Residue 3301 218401 9100 28338 := h4550.sq (t:=179191) rfl
  have h18200 : Residue 3301 218401 18200 200168 := h9100.sq (t:=3676) rfl
  have h36400 : Residue 3301 218401 36400 35967 := h18200.sq (t:=183457) rfl
  have h72800 : Residue 3301 218401 72800 35966 := h36400.sq (t:=5923) rfl
  have f3 : Tests 3301 218401 218400 3 := Tests.leaf primeThree.arith (t:=72800) rfl
    (h72800.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3301 218401 5 67364 := h2.bit (t:=574442140) rfl
  have h10 : Residue 3301 218401 10 190919 := h5.sq (t:=20777) rfl
  have h21 : Residue 3301 218401 21 83818 := h10.bit (t:=550920843) rfl
  have h42 : Residue 3301 218401 42 152157 := h21.sq (t:=32167) rfl
  have h85 : Residue 3301 218401 85 76707 := h42.bit (t:=349924842) rfl
  have h170 : Residue 3301 218401 170 22508 := h85.sq (t:=26941) rfl
  have h341 : Residue 3301 218401 341 213758 := h170.bit (t:=7657106) rfl
  have h682 : Residue 3301 218401 682 154151 := h341.sq (t:=209213) rfl
  have h1365 : Residue 3301 218401 1365 96914 := h682.bit (t:=359156387) rfl
  have h2730 : Residue 3301 218401 2730 206792 := h1365.sq (t:=43004) rfl
  have h5460 : Residue 3301 218401 5460 15464 := h2730.sq (t:=195800) rfl
  have h10920 : Residue 3301 218401 10920 204602 := h5460.sq (t:=1094) rfl
  have h21840 : Residue 3301 218401 21840 185130 := h10920.sq (t:=191674) rfl
  have h43680 : Residue 3301 218401 43680 103173 := h21840.sq (t:=156927) rfl
  have f5 : Tests 3301 218401 218400 5 := Tests.leaf five_prime.arith (t:=43680) rfl
    (h43680.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3301 218401 7 75997 := h3.bit (t:=244571639) rfl
  have h15 : Residue 3301 218401 15 87829 := h7.bit (t:=87293880) rfl
  have h30 : Residue 3301 218401 30 9921 := h15.sq (t:=35320) rfl
  have h60 : Residue 3301 218401 60 145791 := h30.sq (t:=450) rfl
  have h121 : Residue 3301 218401 121 167780 := h60.bit (t:=321256801) rfl
  have h243 : Residue 3301 218401 243 21709 := h121.bit (t:=425472291) rfl
  have h487 : Residue 3301 218401 487 123257 := h243.bit (t:=7123124) rfl
  have h975 : Residue 3301 218401 975 68236 := h487.bit (t:=229622313) rfl
  have h1950 : Residue 3301 218401 1950 60777 := h975.sq (t:=21319) rfl
  have h3900 : Residue 3301 218401 3900 27616 := h1950.sq (t:=16913) rfl
  have h7800 : Residue 3301 218401 7800 205565 := h3900.sq (t:=3491) rfl
  have h15600 : Residue 3301 218401 15600 88542 := h7800.sq (t:=193483) rfl
  have h31200 : Residue 3301 218401 31200 181869 := h15600.sq (t:=35895) rfl
  have f7 : Tests 3301 218401 218400 7 := Tests.leaf prime_7.arith (t:=31200) rfl
    (h31200.miss (by decide) (by decide) (by decide))
  have h16 : Residue 3301 218401 16 105402 := h8.sq (t:=91999) rfl
  have h32 : Residue 3301 218401 32 177937 := h16.sq (t:=50867) rfl
  have h65 : Residue 3301 218401 65 8756 := h32.bit (t:=478545713) rfl
  have h131 : Residue 3301 218401 131 170353 := h65.bit (t:=1158783) rfl
  have h262 : Residue 3301 218401 262 111734 := h131.sq (t:=132875) rfl
  have h525 : Residue 3301 218401 525 81234 := h262.bit (t:=188695522) rfl
  have h1050 : Residue 3301 218401 1050 194942 := h525.sq (t:=30214) rfl
  have h2100 : Residue 3301 218401 2100 172562 := h1050.sq (t:=174002) rfl
  have h4200 : Residue 3301 218401 4200 196301 := h2100.sq (t:=136343) rfl
  have h8400 : Residue 3301 218401 8400 65364 := h4200.sq (t:=176437) rfl
  have h16800 : Residue 3301 218401 16800 92134 := h8400.sq (t:=19562) rfl
  have f13 : Tests 3301 218401 218400 13 := Tests.leaf prime_13.arith (t:=16800) rfl
    (h16800.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h218400 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair f5).pair (f5.pair (f7.pair f13))))

theorem prime_218401 : Prime 218401 := lucas (a:=3301) (k:=218400) (by decide) rfl ord_3301_218401_218400

theorem ord_218401_3301_3300 : Order 218401 3301 3300 := by
  have h0 := Residue.one 218401 3301
  have h1 : Residue 218401 3301 1 535 := h0.bit (t:=66) rfl
  have h3 : Residue 218401 3301 3 286 := h1.bit (t:=18937239) rfl
  have h6 : Residue 218401 3301 6 2572 := h3.sq (t:=24) rfl
  have h12 : Residue 218401 3301 12 3281 := h6.sq (t:=2003) rfl
  have h25 : Residue 218401 3301 25 2736 := h12.bit (t:=712232125) rfl
  have h51 : Residue 218401 3301 51 1538 := h25.bit (t:=495269158) rfl
  have h103 : Residue 218401 3301 103 1568 := h51.bit (t:=156502676) rfl
  have h206 : Residue 218401 3301 206 2680 := h103.sq (t:=744) rfl
  have h412 : Residue 218401 3301 412 2725 := h206.sq (t:=2175) rfl
  have h825 : Residue 218401 3301 825 2089 := h412.bit (t:=491294736) rfl
  have h1650 : Residue 218401 3301 1650 3300 := h825.sq (t:=1321) rfl
  have h3300 : Residue 218401 3301 3300 1 := h1650.sq (t:=3299) rfl
  have f2 : Tests 218401 3301 3300 2 := Tests.leaf primeTwo.arith (t:=1650) rfl
    (h1650.miss (by decide) (by decide) (by decide))
  have h2 : Residue 218401 3301 2 2339 := h1.sq (t:=86) rfl
  have h4 : Residue 218401 3301 4 1164 := h2.sq (t:=1657) rfl
  have h8 : Residue 218401 3301 8 1486 := h4.sq (t:=410) rfl
  have h17 : Residue 218401 3301 17 3174 := h8.bit (t:=146098822) rfl
  have h34 : Residue 218401 3301 34 2925 := h17.sq (t:=3051) rfl
  have h68 : Residue 218401 3301 68 2734 := h34.sq (t:=2591) rfl
  have h137 : Residue 218401 3301 137 1311 := h68.bit (t:=494545345) rfl
  have h275 : Residue 218401 3301 275 2379 := h137.bit (t:=113714142) rfl
  have h550 : Residue 218401 3301 550 1727 := h275.sq (t:=1714) rfl
  have h1100 : Residue 218401 3301 1100 1726 := h550.sq (t:=903) rfl
  have f3 : Tests 218401 3301 3300 3 := Tests.leaf primeThree.arith (t:=1100) rfl
    (h1100.miss (by decide) (by decide) (by decide))
  have h5 : Residue 218401 3301 5 2152 := h2.bit (t:=361967469) rfl
  have h10 : Residue 218401 3301 10 3102 := h5.sq (t:=1402) rfl
  have h20 : Residue 218401 3301 20 3290 := h10.sq (t:=2914) rfl
  have h41 : Residue 218401 3301 41 2016 := h20.bit (t:=716144884) rfl
  have h82 : Residue 218401 3301 82 725 := h41.sq (t:=1231) rfl
  have h165 : Residue 218401 3301 165 486 := h82.bit (t:=34776439) rfl
  have h330 : Residue 218401 3301 330 1825 := h165.sq (t:=71) rfl
  have h660 : Residue 218401 3301 660 3217 := h330.sq (t:=1008) rfl
  have f5 : Tests 218401 3301 3300 5 := Tests.leaf five_prime.arith (t:=660) rfl
    (h660.miss (by decide) (by decide) (by decide))
  have h9 : Residue 218401 3301 9 2770 := h4.bit (t:=89642726) rfl
  have h18 : Residue 218401 3301 18 1376 := h9.sq (t:=2324) rfl
  have h37 : Residue 218401 3301 37 1397 := h18.bit (t:=125269679) rfl
  have h75 : Residue 218401 3301 75 1214 := h37.bit (t:=129122495) rfl
  have h150 : Residue 218401 3301 150 1550 := h75.sq (t:=446) rfl
  have h300 : Residue 218401 3301 300 2673 := h150.sq (t:=727) rfl
  have f11 : Tests 218401 3301 3300 11 := Tests.leaf prime_11.arith (t:=300) rfl
    (h300.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3300 ((f2.pair (f2.pair f3)).pair (f5.pair (f5.pair f11)))

theorem prime_3301 : Prime 3301 := lucas (a:=218401) (k:=3300) (by decide) rfl ord_218401_3301_3300

theorem ord_3301_47698996801_47698778400 : Order 3301 47698996801 47698778400 := by
  have h0 := Residue.one 3301 47698996801
  have h1 : Residue 3301 47698996801 1 3301 := h0.bit (t:=0) rfl
  have h2 : Residue 3301 47698996801 2 10896601 := h1.sq (t:=0) rfl
  have h5 : Residue 3301 47698996801 5 14161406605 := h2.bit (t:=8217096) rfl
  have h11 : Residue 3301 47698996801 11 26173094173 := h5.bit (t:=13878708820752) rfl
  have h22 : Residue 3301 47698996801 22 12056141153 := h11.sq (t:=14361535976) rfl
  have h44 : Residue 3301 47698996801 44 25106593000 := h22.sq (t:=3047245209) rfl
  have h88 : Residue 3301 47698996801 88 24250462601 := h44.sq (t:=13214974199) rfl
  have h177 : Residue 3301 47698996801 177 36566903274 := h88.bit (t:=40698306151627) rfl
  have h355 : Residue 3301 47698996801 355 37968228297 := h177.bit (t:=92536409654379) rfl
  have h710 : Residue 3301 47698996801 710 18611002717 := h355.sq (t:=30222571892) rfl
  have h1421 : Residue 3301 47698996801 1421 38430350575 := h710.bit (t:=23970429970014) rfl
  have h2843 : Residue 3301 47698996801 2843 26624598701 := h1421.bit (t:=102208019211224) rfl
  have h5686 : Residue 3301 47698996801 5686 47344968156 := h2843.sq (t:=14861303245) rfl
  have h11372 : Residue 3301 47698996801 11372 12536388375 := h5686.sq (t:=46993567161) rfl
  have h22744 : Residue 3301 47698996801 22744 32230877954 := h11372.sq (t:=3294849871) rfl
  have h45489 : Residue 3301 47698996801 45489 22700282500 := h22744.bit (t:=71891997497616) rfl
  have h90978 : Residue 3301 47698996801 90978 4965681346 := h45489.sq (t:=10803221454) rfl
  have h181956 : Residue 3301 47698996801 181956 32926073025 := h90978.sq (t:=516949891) rfl
  have h363912 : Residue 3301 47698996801 363912 47148739056 := h181956.sq (t:=22728492369) rfl
  have h727825 : Residue 3301 47698996801 727825 47502478259 := h363912.bit (t:=153842540888077) rfl
  have h1455651 : Residue 3301 47698996801 1455651 39775921229 := h727825.bit (t:=156159645683552) rfl
  have h2911302 : Residue 3301 47698996801 2911302 1891873517 := h1455651.sq (t:=33168913724) rfl
  have h5822604 : Residue 3301 47698996801 5822604 26580027578 := h2911302.sq (t:=75036911) rfl
  have h11645209 : Residue 3301 47698996801 11645209 5435783701 := h5822604.bit (t:=48893050425183) rfl
  have h23290419 : Residue 3301 47698996801 23290419 46753802415 := h11645209.bit (t:=2044846033486) rfl
  have h46580838 : Residue 3301 47698996801 46580838 43236528002 := h23290419.sq (t:=45827337823) rfl
  have h93161676 : Residue 3301 47698996801 93161676 34736826748 := h46580838.sq (t:=39191544456) rfl
  have h186323353 : Residue 3301 47698996801 186323353 20214588879 := h93161676.bit (t:=83505785269825) rfl
  have h372646706 : Residue 3301 47698996801 372646706 5234927713 := h186323353.sq (t:=8566838528) rfl
  have h745293412 : Residue 3301 47698996801 745293412 17989433134 := h372646706.sq (t:=574529235) rfl
  have h1490586825 : Residue 3301 47698996801 1490586825 30279998678 := h745293412.bit (t:=22396040087678) rfl
  have h2981173650 : Residue 3301 47698996801 2981173650 14292921301 := h1490586825.sq (t:=19222171983) rfl
  have h5962347300 : Residue 3301 47698996801 5962347300 45082384432 := h2981173650.sq (t:=4282848969) rfl
  have h11924694600 : Residue 3301 47698996801 11924694600 45557646888 := h5962347300.sq (t:=42609310936) rfl
  have h23849389200 : Residue 3301 47698996801 23849389200 47698996800 := h11924694600.sq (t:=43512428544) rfl
  have h47698778400 : Residue 3301 47698996801 47698778400 1 := h23849389200.sq (t:=47698996799) rfl
  have f2 : Tests 3301 47698996801 47698778400 2 := Tests.leaf primeTwo.arith (t:=23849389200) rfl
    (h23849389200.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3301 47698996801 3 35969679901 := h1.bit (t:=0) rfl
  have h7 : Residue 3301 47698996801 7 29725544102 := h3.bit (t:=89538419725799) rfl
  have h14 : Residue 3301 47698996801 14 1898707858 := h7.sq (t:=18524665746) rfl
  have h29 : Residue 3301 47698996801 29 40476579013 := h14.bit (t:=249489673551) rfl
  have h59 : Residue 3301 47698996801 59 36695877651 := h29.bit (t:=113381938751818) rfl
  have h118 : Residue 3301 47698996801 118 9951960282 := h59.sq (t:=28230938319) rfl
  have h236 : Residue 3301 47698996801 236 23533277854 := h118.sq (t:=2076385670) rfl
  have h473 : Residue 3301 47698996801 473 44304394698 := h236.bit (t:=38326673251018) rfl
  have h947 : Residue 3301 47698996801 947 47360907446 := h473.bit (t:=135840694762558) rfl
  have h1895 : Residue 3301 47698996801 1895 12511058639 := h947.bit (t:=155230232933477) rfl
  have h3790 : Residue 3301 47698996801 3790 26924313068 := h1895.sq (t:=3281548853) rfl
  have h7581 : Residue 3301 47698996801 7581 40730879078 := h3790.bit (t:=50167856179946) rfl
  have h15163 : Residue 3301 47698996801 15163 43511560661 := h7581.bit (t:=114811091560223) rfl
  have h30326 : Residue 3301 47698996801 30326 33519032143 := h15163.sq (t:=39691734378) rfl
  have h60652 : Residue 3301 47698996801 60652 23504846223 := h30326.sq (t:=23554489426) rfl
  have h121304 : Residue 3301 47698996801 121304 13603231200 := h60652.sq (t:=11582587329) rfl
  have h242608 : Residue 3301 47698996801 242608 21522861127 := h121304.sq (t:=3879492473) rfl
  have h485217 : Residue 3301 47698996801 485217 32823257396 := h242608.bit (t:=32057989784033) rfl
  have h970434 : Residue 3301 47698996801 970434 39921984537 := h485217.sq (t:=22586769079) rfl
  have h1940868 : Residue 3301 47698996801 1940868 18753028654 := h970434.sq (t:=33412963715) rfl
  have h3881736 : Residue 3301 47698996801 3881736 17382957227 := h1940868.sq (t:=7372819289) rfl
  have h7763473 : Residue 3301 47698996801 7763473 39909876094 := h3881736.bit (t:=20911423731135) rfl
  have h15526946 : Residue 3301 47698996801 15526946 20683587327 := h7763473.sq (t:=33392698309) rfl
  have h31053892 : Residue 3301 47698996801 31053892 44447222346 := h15526946.sq (t:=8968968183) rfl
  have h62107784 : Residue 3301 47698996801 62107784 2642149236 := h31053892.sq (t:=41417130480) rfl
  have h124215568 : Residue 3301 47698996801 124215568 13267741411 := h62107784.sq (t:=146354285) rfl
  have h248431137 : Residue 3301 47698996801 248431137 32238724423 := h124215568.bit (t:=12182327659398) rfl
  have h496862275 : Residue 3301 47698996801 496862275 36668783782 := h248431137.bit (t:=71927005355247) rfl
  have h993724550 : Residue 3301 47698996801 993724550 16728840823 := h496862275.sq (t:=28189265901) rfl
  have h1987449100 : Residue 3301 47698996801 1987449100 33156357752 := h993724550.sq (t:=5867085977) rfl
  have h3974898200 : Residue 3301 47698996801 3974898200 19250937912 := h1987449100.sq (t:=23047529992) rfl
  have h7949796400 : Residue 3301 47698996801 7949796400 28800575837 := h3974898200.sq (t:=7769526307) rfl
  have h15899592800 : Residue 3301 47698996801 15899592800 28800575836 := h7949796400.sq (t:=17389740333) rfl
  have f3 : Tests 3301 47698996801 47698778400 3 := Tests.leaf primeThree.arith (t:=15899592800) rfl
    (h15899592800.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3301 47698996801 4 13110315512 := h2.sq (t:=2489) rfl
  have h8 : Residue 3301 47698996801 8 7184661045 := h4.sq (t:=3603437899) rfl
  have h17 : Residue 3301 47698996801 17 7812441380 := h8.bit (t:=3572307597145) rfl
  have h35 : Residue 3301 47698996801 35 22382182466 := h17.bit (t:=4223862990734) rfl
  have h71 : Residue 3301 47698996801 71 29725285023 := h35.bit (t:=34668986276533) rfl
  have h142 : Residue 3301 47698996801 142 23596842893 := h71.sq (t:=18524342836) rfl
  have h284 : Residue 3301 47698996801 284 37009500673 := h142.sq (t:=11673431976) rfl
  have h568 : Residue 3301 47698996801 568 24500151275 := h284.sq (t:=28715554454) rfl
  have h1137 : Residue 3301 47698996801 1137 24698197876 := h568.bit (t:=41540700047049) rfl
  have h2274 : Residue 3301 47698996801 2274 18749534747 := h1137.sq (t:=12788549429) rfl
  have h4548 : Residue 3301 47698996801 4548 28382516948 := h2274.sq (t:=7370072261) rfl
  have h9097 : Residue 3301 47698996801 9097 20154841602 := h4548.bit (t:=55749129562702) rfl
  have h18195 : Residue 3301 47698996801 18195 25020022246 := h9097.bit (t:=28112214502958) rfl
  have h36391 : Residue 3301 47698996801 36391 19440581056 := h18195.bit (t:=43322315638260) rfl
  have h72782 : Residue 3301 47698996801 72782 7868895493 := h36391.sq (t:=7923357243) rfl
  have h145565 : Residue 3301 47698996801 145565 30692731742 := h72782.bit (t:=4285128345407) rfl
  have h291130 : Residue 3301 47698996801 291130 35254457669 := h145565.sq (t:=19749760895) rfl
  have h582260 : Residue 3301 47698996801 582260 47189584456 := h291130.sq (t:=26056665105) rfl
  have h1164520 : Residue 3301 47698996801 1164520 30527190640 := h582260.sq (t:=46685612496) rfl
  have h2329041 : Residue 3301 47698996801 2329041 5561328549 := h1164520.bit (t:=64492610564251) rfl
  have h4658083 : Residue 3301 47698996801 4658083 10427992311 := h2329041.bit (t:=2140392324390) rfl
  have h9316167 : Residue 3301 47698996801 9316167 3163497339 := h4658083.bit (t:=7525540265082) rfl
  have h18632335 : Residue 3301 47698996801 18632335 24460824338 := h9316167.bit (t:=692582041483) rfl
  have h37264670 : Residue 3301 47698996801 37264670 39551516154 := h18632335.sq (t:=12543910090) rfl
  have h74529341 : Residue 3301 47698996801 74529341 23375381202 := h37264670.bit (t:=108258636198114) rfl
  have h149058682 : Residue 3301 47698996801 149058682 2781400985 := h74529341.sq (t:=11455344619) rfl
  have h298117365 : Residue 3301 47698996801 298117365 10413238193 := h149058682.bit (t:=535381656932) rfl
  have h596234730 : Residue 3301 47698996801 596234730 32389511894 := h298117365.sq (t:=2273329355) rfl
  have h1192469460 : Residue 3301 47698996801 1192469460 2561640793 := h596234730.sq (t:=21993764043) rfl
  have h2384938920 : Residue 3301 47698996801 2384938920 45852620948 := h1192469460.sq (t:=137571101) rfl
  have h4769877840 : Residue 3301 47698996801 4769877840 13561795225 := h2384938920.sq (t:=44077716279) rfl
  have h9539755680 : Residue 3301 47698996801 9539755680 34934653529 := h4769877840.sq (t:=3855894296) rfl
  have f5 : Tests 3301 47698996801 47698778400 5 := Tests.leaf five_prime.arith (t:=9539755680) rfl
    (h9539755680.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3301 47698996801 6 1786338125 := h3.sq (t:=27124634876) rfl
  have h12 : Residue 3301 47698996801 12 14500658462 := h6.sq (t:=66898763) rfl
  have h25 : Residue 3301 47698996801 25 40076853175 := h12.bit (t:=14551632778269) rfl
  have h50 : Residue 3301 47698996801 50 5246995863 := h25.sq (t:=33672703162) rfl
  have h101 : Residue 3301 47698996801 101 18081721786 := h50.bit (t:=1905275236283) rfl
  have h203 : Residue 3301 47698996801 203 21578731138 := h101.bit (t:=22626420011058) rfl
  have h406 : Residue 3301 47698996801 406 46402100141 := h203.sq (t:=9762084503) rfl
  have h812 : Residue 3301 47698996801 812 4478879642 := h406.sq (t:=45140465039) rfl
  have h1624 : Residue 3301 47698996801 1624 11923366639 := h812.sq (t:=420561525) rfl
  have h3249 : Residue 3301 47698996801 3249 23538350375 := h1624.bit (t:=9838617492446) rfl
  have h6498 : Residue 3301 47698996801 6498 2107704183 := h3249.sq (t:=11615630842) rfl
  have h12996 : Residue 3301 47698996801 12996 61607900 := h6498.sq (t:=93134389) rfl
  have h25993 : Residue 3301 47698996801 25993 45336059238 := h12996.bit (t:=262669162) rfl
  have h51987 : Residue 3301 47698996801 51987 8054823301 := h25993.bit (t:=142240677900143) rfl
  have h103975 : Residue 3301 47698996801 103975 39035777344 := h51987.bit (t:=4490020404957) rfl
  have h207950 : Residue 3301 47698996801 207950 17571667346 := h103975.sq (t:=31945994990) rfl
  have h415900 : Residue 3301 47698996801 415900 44187635167 := h207950.sq (t:=6473165349) rfl
  have h831800 : Residue 3301 47698996801 831800 26018093071 := h415900.sq (t:=40934762418) rfl
  have h1663601 : Residue 3301 47698996801 1663601 37379568711 := h831800.bit (t:=46847584693630) rfl
  have h3327202 : Residue 3301 47698996801 3327202 31530962691 := h1663601.sq (t:=29292694830) rfl
  have h6654405 : Residue 3301 47698996801 6654405 22786740923 := h3327202.bit (t:=68803533173458) rfl
  have h13308810 : Residue 3301 47698996801 13308810 12672789439 := h6654405.sq (t:=10885670490) rfl
  have h26617621 : Residue 3301 47698996801 26617621 21567875725 := h13308810.bit (t:=11114264225496) rfl
  have h53235243 : Residue 3301 47698996801 53235243 30395075689 := h26617621.bit (t:=32192227197636) rfl
  have h106470487 : Residue 3301 47698996801 106470487 8655108373 := h53235243.bit (t:=63935598889248) rfl
  have h212940975 : Residue 3301 47698996801 212940975 37586880336 := h106470487.bit (t:=5184194650093) rfl
  have h425881950 : Residue 3301 47698996801 425881950 1961083356 := h212940975.sq (t:=29618517540) rfl
  have h851763900 : Residue 3301 47698996801 851763900 21945396898 := h425881950.sq (t:=80627438) rfl
  have h1703527800 : Residue 3301 47698996801 1703527800 8191116669 := h851763900.sq (t:=10096657735) rfl
  have h3407055600 : Residue 3301 47698996801 3407055600 22365006145 := h1703527800.sq (t:=1406620616) rfl
  have h6814111200 : Residue 3301 47698996801 6814111200 29204108386 := h3407055600.sq (t:=10486457439) rfl
  have f7 : Tests 3301 47698996801 47698778400 7 := Tests.leaf prime_7.arith (t:=6814111200) rfl
    (h6814111200.miss (by decide) (by decide) (by decide))
  have h13 : Residue 3301 47698996801 13 24579791659 := h6.bit (t:=220832817666) rfl
  have h27 : Residue 3301 47698996801 27 38730551616 := h13.bit (t:=41811204035965) rfl
  have h54 : Residue 3301 47698996801 54 1471042956 := h27.sq (t:=31448368500) rfl
  have h109 : Residue 3301 47698996801 109 1879945558 := h54.bit (t:=149756950778) rfl
  have h218 : Residue 3301 47698996801 218 46371684062 := h109.sq (t:=74093702) rfl
  have h437 : Residue 3301 47698996801 437 18866874347 := h218.bit (t:=148813391941097) rfl
  have h874 : Residue 3301 47698996801 874 23352846928 := h437.sq (t:=7462608681) rfl
  have h1749 : Residue 3301 47698996801 1749 39905116879 := h874.bit (t:=37741220843505) rfl
  have h3499 : Residue 3301 47698996801 3499 16379079981 := h1749.bit (t:=110203009207960) rfl
  have h6998 : Residue 3301 47698996801 6998 34114862930 := h3499.sq (t:=5624316631) rfl
  have h13996 : Residue 3301 47698996801 13996 26645584420 := h6998.sq (t:=24399336480) rfl
  have h27993 : Residue 3301 47698996801 27993 44817599962 := h13996.bit (t:=49134526978038) rfl
  have h55986 : Residue 3301 47698996801 55986 46182470353 := h27993.sq (t:=42110262291) rfl
  have h111973 : Residue 3301 47698996801 111973 14808828185 := h55986.bit (t:=147601441682924) rfl
  have h223946 : Residue 3301 47698996801 223946 41862286468 := h111973.sq (t:=4597610157) rfl
  have h447892 : Residue 3301 47698996801 447892 3136595865 := h223946.sq (t:=36739787959) rfl
  have h895785 : Residue 3301 47698996801 895785 25984000923 := h447892.bit (t:=680853086202) rfl
  have h1791570 : Residue 3301 47698996801 1791570 11848405653 := h895785.sq (t:=14154769476) rfl
  have h3583141 : Residue 3301 47698996801 3583141 41683462772 := h1791570.bit (t:=9715297601737) rfl
  have h7166282 : Residue 3301 47698996801 7166282 8992293314 := h3583141.sq (t:=36426574670) rfl
  have h14332565 : Residue 3301 47698996801 14332565 17171330756 := h7166282.bit (t:=5595993586640) rfl
  have h28665131 : Residue 3301 47698996801 28665131 10178323604 := h14332565.bit (t:=20405356499132) rfl
  have h57330262 : Residue 3301 47698996801 57330262 3702658820 := h28665131.sq (t:=2171917196) rfl
  have h114660525 : Residue 3301 47698996801 114660525 29038022991 := h57330262.bit (t:=948775958209) rfl
  have h229321050 : Residue 3301 47698996801 229321050 25942739326 := h114660525.sq (t:=17677662755) rfl
  have h458642100 : Residue 3301 47698996801 458642100 1006345969 := h229321050.sq (t:=14109850707) rfl
  have h917284200 : Residue 3301 47698996801 917284200 35671850032 := h458642100.sq (t:=21231729) rfl
  have h1834568400 : Residue 3301 47698996801 1834568400 41778429456 := h917284200.sq (t:=26677309168) rfl
  have h3669136800 : Residue 3301 47698996801 3669136800 23420760171 := h1834568400.sq (t:=36592743765) rfl
  have f13 : Tests 3301 47698996801 47698778400 13 := Tests.leaf prime_13.arith (t:=3669136800) rfl
    (h3669136800.miss (by decide) (by decide) (by decide))
  have h26 : Residue 3301 47698996801 26 24374201502 := h13.sq (t:=12666223579) rfl
  have h53 : Residue 3301 47698996801 53 21993136678 := h26.bit (t:=41114695055726) rfl
  have h106 : Residue 3301 47698996801 106 33712517048 := h53.sq (t:=10140633836) rfl
  have h213 : Residue 3301 47698996801 213 37948384875 := h106.bit (t:=78653605825429) rfl
  have h426 : Residue 3301 47698996801 426 36567377662 := h213.sq (t:=30190989563) rfl
  have h853 : Residue 3301 47698996801 853 24531497246 := h426.bit (t:=92538810647798) rfl
  have h1706 : Residue 3301 47698996801 1706 3431669271 := h853.sq (t:=12616499245) rfl
  have h3412 : Residue 3301 47698996801 3412 37146336118 := h1706.sq (t:=246888923) rfl
  have h6825 : Residue 3301 47698996801 6825 32135315173 := h3412.bit (t:=95492276627151) rfl
  have h13650 : Residue 3301 47698996801 13650 47151133350 := h6825.sq (t:=21649899379) rfl
  have h27300 : Residue 3301 47698996801 27300 28547899925 := h13650.sq (t:=46609562575) rfl
  have h54600 : Residue 3301 47698996801 54600 19896402992 := h27300.sq (t:=17085948233) rfl
  have h109200 : Residue 3301 47698996801 109200 31906202089 := h54600.sq (t:=8299269975) rfl
  have h218400 : Residue 3301 47698996801 218400 31585589423 := h109200.sq (t:=21342288098) rfl
  have f218401 : Tests 3301 47698996801 47698778400 218401 := Tests.leaf prime_218401.arith (t:=218400) rfl
    (h218400.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h47698778400 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f5.pair f5)).pair (f7.pair (f13.pair f218401))))

theorem hit_157454388440101 : Preimage 720719999 157454388440101 :=
  ray_pin (a:=218400) (b:=3300) (k:=3300) prime_218401 prime_3301 (by decide) rfl rfl
    ord_3301_47698996801_47698778400 ord_218401_3301_3300 rfl rfl (by decide)

theorem ord_2861_252001_252000 : Order 2861 252001 252000 := by
  have h0 := Residue.one 2861 252001
  have h1 : Residue 2861 252001 1 2861 := h0.bit (t:=0) rfl
  have h3 : Residue 2861 252001 3 2452 := h1.bit (t:=92929) rfl
  have h7 : Residue 2861 252001 7 117486 := h3.bit (t:=68258) rfl
  have h15 : Residue 2861 252001 15 73961 := h7.bit (t:=156706795) rfl
  have h30 : Residue 2861 252001 30 43814 := h15.sq (t:=21707) rfl
  have h61 : Residue 2861 252001 61 140933 := h30.bit (t:=21794223) rfl
  have h123 : Residue 2861 252001 123 135916 := h61.bit (t:=225497113) rfl
  have h246 : Residue 2861 252001 246 225751 := h123.sq (t:=73305) rfl
  have h492 : Residue 2861 252001 492 91766 := h246.sq (t:=202235) rfl
  have h984 : Residue 2861 252001 984 133340 := h492.sq (t:=33416) rfl
  have h1968 : Residue 2861 252001 1968 129047 := h984.sq (t:=70553) rfl
  have h3937 : Residue 2861 252001 3937 248828 := h1968.bit (t:=189065121) rfl
  have h7875 : Residue 2861 252001 7875 126567 := h3937.bit (t:=702933257) rfl
  have h15750 : Residue 2861 252001 15750 5921 := h7875.sq (t:=63568) rfl
  have h31500 : Residue 2861 252001 31500 30102 := h15750.sq (t:=139) rfl
  have h63000 : Residue 2861 252001 63000 186809 := h31500.sq (t:=3595) rfl
  have h126000 : Residue 2861 252001 126000 252000 := h63000.sq (t:=138481) rfl
  have h252000 : Residue 2861 252001 252000 1 := h126000.sq (t:=251999) rfl
  have f2 : Tests 2861 252001 252000 2 := Tests.leaf primeTwo.arith (t:=126000) rfl
    (h126000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2861 252001 2 121289 := h1.sq (t:=32) rfl
  have h5 : Residue 2861 252001 5 39448 := h2.bit (t:=167016133) rfl
  have h10 : Residue 2861 252001 10 38529 := h5.sq (t:=6175) rfl
  have h20 : Residue 2861 252001 20 197951 := h10.sq (t:=5890) rfl
  have h41 : Residue 2861 252001 41 13439 := h20.bit (t:=444867822) rfl
  have h82 : Residue 2861 252001 82 174005 := h41.sq (t:=716) rfl
  have h164 : Residue 2861 252001 164 71876 := h82.sq (t:=120149) rfl
  have h328 : Residue 2861 252001 328 138876 := h164.sq (t:=20500) rfl
  have h656 : Residue 2861 252001 656 150843 := h328.sq (t:=76533) rfl
  have h1312 : Residue 2861 252001 1312 188358 := h656.sq (t:=90291) rfl
  have h2625 : Residue 2861 252001 2625 246517 := h1312.bit (t:=402794687) rfl
  have h5250 : Residue 2861 252001 5250 86137 := h2625.sq (t:=241152) rfl
  have h10500 : Residue 2861 252001 10500 169327 := h5250.sq (t:=29442) rfl
  have h21000 : Residue 2861 252001 21000 219154 := h10500.sq (t:=113775) rfl
  have h42000 : Residue 2861 252001 42000 109128 := h21000.sq (t:=190588) rfl
  have h84000 : Residue 2861 252001 84000 109127 := h42000.sq (t:=47257) rfl
  have f3 : Tests 2861 252001 252000 3 := Tests.leaf primeThree.arith (t:=84000) rfl
    (h84000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2861 252001 6 216281 := h3.sq (t:=23) rfl
  have h12 : Residue 2861 252001 12 37337 := h6.sq (t:=185624) rfl
  have h24 : Residue 2861 252001 24 234038 := h12.sq (t:=5531) rfl
  have h49 : Residue 2861 252001 49 37402 := h24.bit (t:=621853882) rfl
  have h98 : Residue 2861 252001 98 52053 := h49.sq (t:=5551) rfl
  have h196 : Residue 2861 252001 196 57 := h98.sq (t:=10752) rfl
  have h393 : Residue 2861 252001 393 223353 := h196.bit (t:=36) rfl
  have h787 : Residue 2861 252001 787 39741 := h393.bit (t:=566368608) rfl
  have h1575 : Residue 2861 252001 1575 4209 := h787.bit (t:=17930532) rfl
  have h3150 : Residue 2861 252001 3150 75611 := h1575.sq (t:=70) rfl
  have h6300 : Residue 2861 252001 6300 128635 := h3150.sq (t:=22686) rfl
  have h12600 : Residue 2861 252001 12600 73563 := h6300.sq (t:=65662) rfl
  have h25200 : Residue 2861 252001 25200 45495 := h12600.sq (t:=21474) rfl
  have h50400 : Residue 2861 252001 50400 110812 := h25200.sq (t:=8213) rfl
  have f5 : Tests 2861 252001 252000 5 := Tests.leaf five_prime.arith (t:=50400) rfl
    (h50400.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2861 252001 4 211145 := h2.sq (t:=58376) rfl
  have h8 : Residue 2861 252001 8 210113 := h4.sq (t:=176912) rfl
  have h17 : Residue 2861 252001 17 176132 := h8.bit (t:=501211977) rfl
  have h35 : Residue 2861 252001 35 151814 := h17.bit (t:=352202250) rfl
  have h70 : Residue 2861 252001 70 235139 := h35.sq (t:=91457) rfl
  have h140 : Residue 2861 252001 140 69916 := h70.sq (t:=219405) rfl
  have h281 : Residue 2861 252001 281 26314 := h140.bit (t:=55496902) rfl
  have h562 : Residue 2861 252001 562 179849 := h281.sq (t:=2747) rfl
  have h1125 : Residue 2861 252001 1125 49161 := h562.bit (t:=367224500) rfl
  have h2250 : Residue 2861 252001 2250 114331 := h1125.sq (t:=9590) rfl
  have h4500 : Residue 2861 252001 4500 33690 := h2250.sq (t:=51871) rfl
  have h9000 : Residue 2861 252001 9000 3596 := h4500.sq (t:=4504) rfl
  have h18000 : Residue 2861 252001 18000 79165 := h9000.sq (t:=51) rfl
  have h36000 : Residue 2861 252001 36000 84356 := h18000.sq (t:=24869) rfl
  have f7 : Tests 2861 252001 252000 7 := Tests.leaf prime_7.arith (t:=36000) rfl
    (h36000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h252000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair (f5.pair (f5.pair f7))))

theorem prime_252001 : Prime 252001 := lucas (a:=2861) (k:=252000) (by decide) rfl ord_2861_252001_252000

theorem ord_252001_2861_2860 : Order 252001 2861 2860 := by
  have h0 := Residue.one 252001 2861
  have h1 : Residue 252001 2861 1 233 := h0.bit (t:=88) rfl
  have h2 : Residue 252001 2861 2 2791 := h1.sq (t:=18) rfl
  have h5 : Residue 252001 2861 5 161 := h2.bit (t:=686126320) rfl
  have h11 : Residue 252001 2861 11 22 := h5.bit (t:=2283159) rfl
  have h22 : Residue 252001 2861 22 484 := h11.sq (t:=0) rfl
  have h44 : Residue 252001 2861 44 2515 := h22.sq (t:=81) rfl
  have h89 : Residue 252001 2861 89 1939 := h44.bit (t:=557134926) rfl
  have h178 : Residue 252001 2861 178 367 := h89.sq (t:=1314) rfl
  have h357 : Residue 252001 2861 357 228 := h178.bit (t:=11863601) rfl
  have h715 : Residue 252001 2861 715 1659 := h357.bit (t:=4578825) rfl
  have h1430 : Residue 252001 2861 1430 2860 := h715.sq (t:=961) rfl
  have h2860 : Residue 252001 2861 2860 1 := h1430.sq (t:=2859) rfl
  have f2 : Tests 252001 2861 2860 2 := Tests.leaf primeTwo.arith (t:=1430) rfl
    (h1430.miss (by decide) (by decide) (by decide))
  have h4 : Residue 252001 2861 4 2039 := h2.sq (t:=2722) rfl
  have h8 : Residue 252001 2861 8 488 := h4.sq (t:=1453) rfl
  have h17 : Residue 252001 2861 17 1318 := h8.bit (t:=20976066) rfl
  have h35 : Residue 252001 2861 35 1361 := h17.bit (t:=153008383) rfl
  have h71 : Residue 252001 2861 71 360 := h35.bit (t:=163155101) rfl
  have h143 : Residue 252001 2861 143 1806 := h71.bit (t:=11415354) rfl
  have h286 : Residue 252001 2861 286 96 := h143.sq (t:=1140) rfl
  have h572 : Residue 252001 2861 572 633 := h286.sq (t:=3) rfl
  have f5 : Tests 252001 2861 2860 5 := Tests.leaf five_prime.arith (t:=572) rfl
    (h572.miss (by decide) (by decide) (by decide))
  have h16 : Residue 252001 2861 16 681 := h8.sq (t:=83) rfl
  have h32 : Residue 252001 2861 32 279 := h16.sq (t:=162) rfl
  have h65 : Residue 252001 2861 65 1074 := h32.bit (t:=6856347) rfl
  have h130 : Residue 252001 2861 130 493 := h65.sq (t:=403) rfl
  have h260 : Residue 252001 2861 260 2725 := h130.sq (t:=84) rfl
  have f11 : Tests 252001 2861 2860 11 := Tests.leaf prime_11.arith (t:=260) rfl
    (h260.miss (by decide) (by decide) (by decide))
  have h3 : Residue 252001 2861 3 856 := h1.bit (t:=4781853) rfl
  have h6 : Residue 252001 2861 6 320 := h3.sq (t:=256) rfl
  have h13 : Residue 252001 2861 13 1321 := h6.bit (t:=9019539) rfl
  have h27 : Residue 252001 2861 27 677 := h13.bit (t:=153705724) rfl
  have h55 : Residue 252001 2861 55 971 := h27.bit (t:=40370278) rfl
  have h110 : Residue 252001 2861 110 1572 := h55.sq (t:=329) rfl
  have h220 : Residue 252001 2861 220 2141 := h110.sq (t:=863) rfl
  have f13 : Tests 252001 2861 2860 13 := Tests.leaf prime_13.arith (t:=220) rfl
    (h220.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2860 ((f2.pair f2).pair (f5.pair (f11.pair f13)))

theorem prime_2861 : Prime 2861 := lucas (a:=252001) (k:=2860) (by decide) rfl ord_252001_2861_2860

theorem ord_2861_63504504001_63504252000 : Order 2861 63504504001 63504252000 := by
  have h0 := Residue.one 2861 63504504001
  have h1 : Residue 2861 63504504001 1 2861 := h0.bit (t:=0) rfl
  have h3 : Residue 2861 63504504001 3 23418203381 := h1.bit (t:=0) rfl
  have h7 : Residue 2861 63504504001 7 50385953429 := h3.bit (t:=24707026230192) rfl
  have h14 : Residue 2861 63504504001 14 2756244360 := h7.sq (t:=39977389681) rfl
  have h29 : Residue 2861 63504504001 29 21025977824 := h14.bit (t:=342254183776) rfl
  have h59 : Residue 2861 63504504001 59 43146975157 := h29.bit (t:=19917083015179) rfl
  have h118 : Residue 2861 63504504001 118 54448470579 := h59.sq (t:=29315424070) rfl
  have h236 : Residue 2861 63504504001 236 32379558199 := h118.sq (t:=46683869042) rfl
  have h473 : Residue 2861 63504504001 473 58320677610 := h236.bit (t:=47234048040851) rfl
  have h946 : Residue 2861 63504504001 946 16627548910 := h473.sq (t:=53560003190) rfl
  have h1892 : Residue 2861 63504504001 1892 58994113865 := h946.sq (t:=4353634235) rfl
  have h3785 : Residue 2861 63504504001 3785 49551256085 := h1892.bit (t:=156794452745640) rfl
  have h7570 : Residue 2861 63504504001 7570 45821343010 := h3785.sq (t:=38663824215) rfl
  have h15140 : Residue 2861 63504504001 15140 53702301498 := h7570.sq (t:=33062150602) rfl
  have h30281 : Residue 2861 63504504001 30281 51956563096 := h15140.bit (t:=129926914940348) rfl
  have h60562 : Residue 2861 63504504001 60562 41299450190 := h30281.sq (t:=42508551026) rfl
  have h121124 : Residue 2861 63504504001 121124 56673996500 := h60562.sq (t:=26858639600) rfl
  have h242249 : Residue 2861 63504504001 242249 15831898535 := h121124.bit (t:=144704156991465) rfl
  have h484498 : Residue 2861 63504504001 484498 30733421656 := h242249.sq (t:=3946948569) rfl
  have h968997 : Residue 2861 63504504001 968997 3549776538 := h484498.bit (t:=42553487454758) rfl
  have h1937995 : Residue 2861 63504504001 1937995 22522456759 := h968997.bit (t:=567695378525) rfl
  have h3875991 : Residue 2861 63504504001 3875991 30220376009 := h1937995.bit (t:=22853085951732) rfl
  have h7751983 : Residue 2861 63504504001 7751983 6144554410 := h3875991.bit (t:=41144620101331) rfl
  have h15503967 : Residue 2861 63504504001 15503967 21922986860 := h7751983.bit (t:=1700960067240) rfl
  have h31007935 : Residue 2861 63504504001 31007935 24891454632 := h15503967.bit (t:=21652735788968) rfl
  have h62015871 : Residue 2861 63504504001 62015871 14198923119 := h31007935.bit (t:=27913473564945) rfl
  have h124031742 : Residue 2861 63504504001 124031742 52437345882 := h62015871.sq (t:=3174726279) rfl
  have h248063484 : Residue 2861 63504504001 248063484 51297744746 := h124031742.sq (t:=43298901178) rfl
  have h496126968 : Residue 2861 63504504001 496126968 30196554467 := h248063484.sq (t:=41437354049) rfl
  have h992253937 : Residue 2861 63504504001 992253937 15253875704 := h496126968.bit (t:=41079780272925) rfl
  have h1984507875 : Residue 2861 63504504001 1984507875 63331505881 := h992253937.bit (t:=10482713971495) rfl
  have h3969015750 : Residue 2861 63504504001 3969015750 10382447121 := h1984507875.sq (t:=63158979040) rfl
  have h7938031500 : Residue 2861 63504504001 7938031500 4184002705 := h3969015750.sq (t:=1697441936) rfl
  have h15876063000 : Residue 2861 63504504001 15876063000 33929853450 := h7938031500.sq (t:=275663575) rfl
  have h31752126000 : Residue 2861 63504504001 31752126000 63504504000 := h15876063000.sq (t:=18128398500) rfl
  have h63504252000 : Residue 2861 63504504001 63504252000 1 := h31752126000.sq (t:=63504503999) rfl
  have f2 : Tests 2861 63504504001 63504252000 2 := Tests.leaf primeTwo.arith (t:=31752126000) rfl
    (h31752126000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2861 63504504001 2 8185321 := h1.sq (t:=0) rfl
  have h4 : Residue 2861 63504504001 4 2228151986 := h2.sq (t:=1055) rfl
  have h9 : Residue 2861 63504504001 9 27815225285 := h4.bit (t:=223667535471) rfl
  have h19 : Residue 2861 63504504001 19 47046060065 := h9.bit (t:=34856075934660) rfl
  have h39 : Residue 2861 63504504001 39 13451297207 := h19.bit (t:=99714851518518) rfl
  have h78 : Residue 2861 63504504001 78 61102387122 := h39.sq (t:=2849205727) rfl
  have h157 : Residue 2861 63504504001 157 39376076299 := h78.bit (t:=168201430214825) rfl
  have h315 : Residue 2861 63504504001 315 46935551035 := h157.bit (t:=69851897049226) rfl
  have h630 : Residue 2861 63504504001 630 55775609510 := h315.sq (t:=34689601715) rfl
  have h1261 : Residue 2861 63504504001 1261 62941860849 := h630.bit (t:=140152864761251) rfl
  have h2523 : Residue 2861 63504504001 2523 17299046299 := h1261.bit (t:=178481203797362) rfl
  have h5046 : Residue 2861 63504504001 5046 42160878940 := h2523.sq (t:=4712374461) rfl
  have h10093 : Residue 2861 63504504001 10093 24661151532 := h5046.bit (t:=80081581596068) rfl
  have h20187 : Residue 2861 63504504001 20187 55931500348 := h10093.bit (t:=27399335671316) rfl
  have h40374 : Residue 2861 63504504001 40374 12368340806 := h20187.sq (t:=49261588298) rfl
  have h80749 : Residue 2861 63504504001 80749 47126874905 := h40374.bit (t:=6891856349691) rfl
  have h161499 : Residue 2861 63504504001 161499 11799747034 := h80749.bit (t:=100057722359491) rfl
  have h322999 : Residue 2861 63504504001 322999 58593339297 := h161499.bit (t:=6272760748019) rfl
  have h645998 : Residue 2861 63504504001 645998 26780335300 := h322999.sq (t:=54061982909) rfl
  have h1291997 : Residue 2861 63504504001 1291997 56498977206 := h645998.bit (t:=32310624336794) rfl
  have h2583994 : Residue 2861 63504504001 2583994 1201794310 := h1291997.sq (t:=50266268126) rfl
  have h5167989 : Residue 2861 63504504001 5167989 4039339410 := h2583994.bit (t:=65068922690) rfl
  have h10335978 : Residue 2861 63504504001 10335978 43112529303 := h5167989.sq (t:=256930797) rfl
  have h20671957 : Residue 2861 63504504001 20671957 55815112929 := h10335978.bit (t:=83737566286620) rfl
  have h41343914 : Residue 2861 63504504001 41343914 25560661538 := h20671957.sq (t:=49056785503) rfl
  have h82687828 : Residue 2861 63504504001 82687828 59143375458 := h41343914.sq (t:=10288205986) rfl
  have h165375656 : Residue 2861 63504504001 165375656 12890181318 := h82687828.sq (t:=55081744446) rfl
  have h330751312 : Residue 2861 63504504001 330751312 42575128591 := h165375656.sq (t:=2616456533) rfl
  have h661502625 : Residue 2861 63504504001 661502625 18215130798 := h330751312.bit (t:=81662987946143) rfl
  have h1323005250 : Residue 2861 63504504001 1323005250 1584920426 := h661502625.sq (t:=5224684378) rfl
  have h2646010500 : Residue 2861 63504504001 2646010500 27299185656 := h1323005250.sq (t:=39555820) rfl
  have h5292021000 : Residue 2861 63504504001 5292021000 27559552516 := h2646010500.sq (t:=11735317820) rfl
  have h10584042000 : Residue 2861 63504504001 10584042000 15087156997 := h5292021000.sq (t:=11960237259) rfl
  have h21168084000 : Residue 2861 63504504001 21168084000 15087156996 := h10584042000.sq (t:=3584349013) rfl
  have f3 : Tests 2861 63504504001 63504252000 3 := Tests.leaf primeThree.arith (t:=21168084000) rfl
    (h21168084000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2861 63504504001 5 24292431846 := h2.bit (t:=3018455) rfl
  have h11 : Residue 2861 63504504001 11 9387144282 := h5.bit (t:=26586141715194) rfl
  have h23 : Residue 2861 63504504001 23 11764436610 := h11.bit (t:=3969906841554) rfl
  have h47 : Residue 2861 63504504001 47 15941856086 := h23.bit (t:=6235274786014) rfl
  have h94 : Residue 2861 63504504001 94 38282970820 := h47.sq (t:=4001964576) rfl
  have h189 : Residue 2861 63504504001 189 21984803096 := h94.bit (t:=66027460517304) rfl
  have h378 : Residue 2861 63504504001 378 27297596314 := h189.sq (t:=7610980902) rfl
  have h757 : Residue 2861 63504504001 757 24660983513 := h378.bit (t:=33570834995643) rfl
  have h1514 : Residue 2861 63504504001 1514 5391584912 := h757.sq (t:=9576708257) rfl
  have h3028 : Residue 2861 63504504001 3028 13767225726 := h1514.sq (t:=457750018) rfl
  have h6056 : Residue 2861 63504504001 6056 27556547935 := h3028.sq (t:=2984615141) rfl
  have h12112 : Residue 2861 63504504001 12112 48970406668 := h6056.sq (t:=11957629557) rfl
  have h24224 : Residue 2861 63504504001 24224 21261318885 := h12112.sq (t:=37762687339) rfl
  have h48449 : Residue 2861 63504504001 48449 20266791587 := h24224.bit (t:=20365436923138) rfl
  have h96899 : Residue 2861 63504504001 96899 33279179832 := h48449.bit (t:=18504754698077) rfl
  have h193799 : Residue 2861 63504504001 193799 18350895085 := h96899.bit (t:=49895175957779) rfl
  have h387599 : Residue 2861 63504504001 387599 33369065158 := h193799.bit (t:=15171475987567) rfl
  have h775198 : Residue 2861 63504504001 775198 37232254037 := h387599.sq (t:=17534102927) rfl
  have h1550396 : Residue 2861 63504504001 1550396 53926158838 := h775198.sq (t:=21829014531) rfl
  have h3100793 : Residue 2861 63504504001 3100793 28683280545 := h1550396.bit (t:=131012369871539) rfl
  have h6201587 : Residue 2861 63504504001 6201587 32248837625 := h3100793.bit (t:=37065594550900) rfl
  have h12403174 : Residue 2861 63504504001 12403174 5890461854 := h6201587.sq (t:=16376594771) rfl
  have h24806348 : Residue 2861 63504504001 24806348 62416394105 := h12403174.sq (t:=546379211) rfl
  have h49612696 : Residue 2861 63504504001 49612696 29313662735 := h24806348.sq (t:=61346928290) rfl
  have h99225393 : Residue 2861 63504504001 99225393 4338408211 := h49612696.bit (t:=38712703659514) rfl
  have h198450787 : Residue 2861 63504504001 198450787 61673424994 := h99225393.bit (t:=847957637587) rfl
  have h396901575 : Residue 2861 63504504001 396901575 33359140586 := h198450787.bit (t:=171360004222410) rfl
  have h793803150 : Residue 2861 63504504001 793803150 311044845 := h396901575.sq (t:=17523674551) rfl
  have h1587606300 : Residue 2861 63504504001 1587606300 37773566529 := h793803150.sq (t:=1523496) rfl
  have h3175212600 : Residue 2861 63504504001 3175212600 21675687577 := h1587606300.sq (t:=22468364264) rfl
  have h6350425200 : Residue 2861 63504504001 6350425200 46121520516 := h3175212600.sq (t:=7398458413) rfl
  have h12700850400 : Residue 2861 63504504001 12700850400 26944057732 := h6350425200.sq (t:=33496752524) rfl
  have f5 : Tests 2861 63504504001 63504252000 5 := Tests.leaf five_prime.arith (t:=12700850400) rfl
    (h12700850400.miss (by decide) (by decide) (by decide))
  have h8 : Residue 2861 63504504001 8 62493182100 := h4.sq (t:=78178096) rfl
  have h16 : Residue 2861 63504504001 16 7740636298 := h8.sq (t:=61497965702) rfl
  have h33 : Residue 2861 63504504001 33 21821350094 := h16.bit (t:=2699396334150) rfl
  have h67 : Residue 2861 63504504001 67 61870878735 := h33.bit (t:=21452433457061) rfl
  have h135 : Residue 2861 63504504001 135 40296119459 := h67.bit (t:=172459013660266) rfl
  have h270 : Residue 2861 63504504001 270 58527771131 := h135.sq (t:=25569481550) rfl
  have h540 : Residue 2861 63504504001 540 10975283366 := h270.sq (t:=53941055795) rfl
  have h1081 : Residue 2861 63504504001 1081 35434722270 := h540.bit (t:=5426812457846) rfl
  have h2162 : Residue 2861 63504504001 2162 25671603221 := h1081.sq (t:=19772133679) rfl
  have h4325 : Residue 2861 63504504001 4325 5706050624 := h2162.bit (t:=29690623161477) rfl
  have h8651 : Residue 2861 63504504001 8651 43155358016 := h4325.bit (t:=1466846166720) rfl
  have h17303 : Residue 2861 63504504001 17303 53018348677 := h8651.bit (t:=83904021543739) rfl
  have h34607 : Residue 2861 63504504001 34607 28651387336 := h17303.bit (t:=126638489971933) rfl
  have h69214 : Residue 2861 63504504001 69214 37617047282 := h34607.sq (t:=12926673614) rfl
  have h138428 : Residue 2861 63504504001 138428 25038022145 := h69214.sq (t:=22282549379) rfl
  have h276856 : Residue 2861 63504504001 276856 33735316074 := h138428.sq (t:=9871780951) rfl
  have h553713 : Residue 2861 63504504001 553713 4509261530 := h276856.bit (t:=51272311429306) rfl
  have h1107426 : Residue 2861 63504504001 1107426 42154511965 := h553713.sq (t:=320188935) rfl
  have h2214852 : Residue 2861 63504504001 2214852 36143168680 := h1107426.sq (t:=27982312545) rfl
  have h4429705 : Residue 2861 63504504001 4429705 21994585970 := h2214852.bit (t:=58852616900430) rfl
  have h8859410 : Residue 2861 63504504001 8859410 56394364970 := h4429705.sq (t:=7617755930) rfl
  have h17718820 : Residue 2861 63504504001 17718820 54776620229 := h8859410.sq (t:=50080296671) rfl
  have h35437640 : Residue 2861 63504504001 35437640 42035379726 := h17718820.sq (t:=47248272715) rfl
  have h70875281 : Residue 2861 63504504001 70875281 29307624819 := h35437640.bit (t:=79605537559617) rfl
  have h141750562 : Residue 2861 63504504001 141750562 3287929199 := h70875281.sq (t:=13525605562) rfl
  have h283501125 : Residue 2861 63504504001 283501125 51960387352 := h141750562.bit (t:=487032837109) rfl
  have h567002250 : Residue 2861 63504504001 567002250 36450546975 := h283501125.sq (t:=42514808929) rfl
  have h1134004500 : Residue 2861 63504504001 1134004500 2759696641 := h567002250.sq (t:=20922017984) rfl
  have h2268009000 : Residue 2861 63504504001 2268009000 6036939552 := h1134004500.sq (t:=119927329) rfl
  have h4536018000 : Residue 2861 63504504001 4536018000 44080094085 := h2268009000.sq (t:=573890619) rfl
  have h9072036000 : Residue 2861 63504504001 9072036000 50039670925 := h4536018000.sq (t:=30597116300) rfl
  have f7 : Tests 2861 63504504001 63504252000 7 := Tests.leaf prime_7.arith (t:=9072036000) rfl
    (h9072036000.miss (by decide) (by decide) (by decide))
  have h15 : Residue 2861 63504504001 15 11056617836 := h7.bit (t:=114375311877465) rfl
  have h30 : Residue 2861 63504504001 30 16557265517 := h15.sq (t:=1925041379) rfl
  have h61 : Residue 2861 63504504001 61 52441045031 := h30.bit (t:=12350671086798) rfl
  have h123 : Residue 2861 63504504001 123 21981679144 := h61.bit (t:=123895634652277) rfl
  have h246 : Residue 2861 63504504001 246 39541450660 := h123.sq (t:=7608818076) rfl
  have h492 : Residue 2861 63504504001 492 35387080190 := h246.sq (t:=24620715410) rfl
  have h984 : Residue 2861 63504504001 984 47556250054 := h492.sq (t:=19719002046) rfl
  have h1968 : Residue 2861 63504504001 1968 52508821414 := h984.sq (t:=35613173502) rfl
  have h3937 : Residue 2861 63504504001 3937 60847150283 := h1968.bit (t:=124216094489673) rfl
  have h7875 : Residue 2861 63504504001 7875 41161213904 := h3937.bit (t:=166799143420725) rfl
  have h15750 : Residue 2861 63504504001 15750 39225221576 := h7875.sq (t:=26679139640) rfl
  have h31500 : Residue 2861 63504504001 31500 33096581437 := h15750.sq (t:=24228486339) rfl
  have h63000 : Residue 2861 63504504001 63000 28365167368 := h31500.sq (t:=17248913601) rfl
  have h126000 : Residue 2861 63504504001 126000 7071904062 := h63000.sq (t:=12669695362) rfl
  have h252000 : Residue 2861 63504504001 252000 49360695876 := h126000.sq (t:=787531968) rfl
  have f252001 : Tests 2861 63504504001 63504252000 252001 := Tests.leaf prime_252001.arith (t:=252000) rfl
    (h252000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h63504252000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f3))).pair ((f3.pair (f5.pair f5)).pair (f5.pair (f7.pair f252001))))

theorem hit_181686385946861 : Preimage 720719999 181686385946861 :=
  ray_pin (a:=252000) (b:=2860) (k:=2860) prime_252001 prime_2861 (by decide) rfl rfl
    ord_2861_63504504001_63504252000 ord_252001_2861_2860 rfl rfl (by decide)

theorem ord_2521_286001_286000 : Order 2521 286001 286000 := by
  have h0 := Residue.one 2521 286001
  have h1 : Residue 2521 286001 1 2521 := h0.bit (t:=0) rfl
  have h2 : Residue 2521 286001 2 63419 := h1.sq (t:=22) rfl
  have h4 : Residue 2521 286001 4 223499 := h2.sq (t:=14062) rfl
  have h8 : Residue 2521 286001 8 12345 := h4.sq (t:=174656) rfl
  have h17 : Residue 2521 286001 17 214681 := h8.bit (t:=1343344) rfl
  have h34 : Residue 2521 286001 34 14615 := h17.sq (t:=161146) rfl
  have h69 : Residue 2521 286001 69 158431 := h34.bit (t:=1882794) rfl
  have h139 : Residue 2521 286001 139 256289 := h69.bit (t:=221251192) rfl
  have h279 : Residue 2521 286001 279 268222 := h139.bit (t:=578982219) rfl
  have h558 : Residue 2521 286001 558 61736 := h279.sq (t:=251548) rfl
  have h1117 : Residue 2521 286001 1117 198027 := h558.bit (t:=33595589) rfl
  have h2234 : Residue 2521 286001 2234 237616 := h1117.sq (t:=137113) rfl
  have h4468 : Residue 2521 286001 4468 190040 := h2234.sq (t:=197416) rfl
  have h8937 : Residue 2521 286001 8937 26576 := h4468.bit (t:=318343024) rfl
  have h17875 : Residue 2521 286001 17875 131649 := h8937.bit (t:=6225647) rfl
  have h35750 : Residue 2521 286001 35750 84602 := h17875.sq (t:=60599) rfl
  have h71500 : Residue 2521 286001 71500 37378 := h35750.sq (t:=25026) rfl
  have h143000 : Residue 2521 286001 143000 286000 := h71500.sq (t:=4884) rfl
  have h286000 : Residue 2521 286001 286000 1 := h143000.sq (t:=285999) rfl
  have f2 : Tests 2521 286001 286000 2 := Tests.leaf primeTwo.arith (t:=143000) rfl
    (h143000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2521 286001 3 4740 := h1.bit (t:=56021) rfl
  have h6 : Residue 2521 286001 6 159522 := h3.sq (t:=78) rfl
  have h13 : Residue 2521 286001 13 145285 := h6.bit (t:=224308879) rfl
  have h27 : Residue 2521 286001 27 258868 := h13.bit (t:=186057357) rfl
  have h55 : Residue 2521 286001 55 256624 := h27.bit (t:=590693280) rfl
  have h111 : Residue 2521 286001 111 138091 := h55.bit (t:=580496805) rfl
  have h223 : Residue 2521 286001 223 12659 := h111.bit (t:=168087742) rfl
  have h446 : Residue 2521 286001 446 89721 := h223.sq (t:=560) rfl
  have h893 : Residue 2521 286001 893 170446 := h446.bit (t:=70956715) rfl
  have h1787 : Residue 2521 286001 1787 133314 := h893.bit (t:=256081922) rfl
  have h3575 : Residue 2521 286001 3575 182989 := h1787.bit (t:=156659527) rfl
  have h7150 : Residue 2521 286001 7150 263042 := h3575.sq (t:=117079) rfl
  have h14300 : Residue 2521 286001 14300 15838 := h7150.sq (t:=241926) rfl
  have h28600 : Residue 2521 286001 28600 19367 := h14300.sq (t:=877) rfl
  have h57200 : Residue 2521 286001 57200 133378 := h28600.sq (t:=1311) rfl
  have f5 : Tests 2521 286001 286000 5 := Tests.leaf five_prime.arith (t:=57200) rfl
    (h57200.miss (by decide) (by decide) (by decide))
  have h12 : Residue 2521 286001 12 43508 := h6.sq (t:=88976) rfl
  have h25 : Residue 2521 286001 25 151679 := h12.bit (t:=16685665) rfl
  have h50 : Residue 2521 286001 50 26599 := h25.sq (t:=80442) rfl
  have h101 : Residue 2521 286001 101 893 := h50.bit (t:=6236428) rfl
  have h203 : Residue 2521 286001 203 67900 := h101.bit (t:=7029) rfl
  have h406 : Residue 2521 286001 406 73880 := h203.sq (t:=16120) rfl
  have h812 : Residue 2521 286001 812 211316 := h406.sq (t:=19084) rfl
  have h1625 : Residue 2521 286001 1625 211412 := h812.bit (t:=393613564) rfl
  have h3250 : Residue 2521 286001 3250 227469 := h1625.sq (t:=156275) rfl
  have h6500 : Residue 2521 286001 6500 275046 := h3250.sq (t:=180915) rfl
  have h13000 : Residue 2521 286001 13000 177606 := h6500.sq (t:=264510) rfl
  have h26000 : Residue 2521 286001 26000 268944 := h13000.sq (t:=110292) rfl
  have f11 : Tests 2521 286001 286000 11 := Tests.leaf prime_11.arith (t:=26000) rfl
    (h26000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2521 286001 5 19009 := h2.bit (t:=35452272) rfl
  have h10 : Residue 2521 286001 10 122818 := h5.sq (t:=1263) rfl
  have h21 : Residue 2521 286001 21 31054 := h10.bit (t:=132962550) rfl
  have h42 : Residue 2521 286001 42 241545 := h21.sq (t:=3371) rfl
  have h85 : Residue 2521 286001 85 125938 := h42.bit (t:=514282087) rfl
  have h171 : Residue 2521 286001 171 134956 := h85.bit (t:=139803768) rfl
  have h343 : Residue 2521 286001 343 36279 := h171.bit (t:=160542377) rfl
  have h687 : Residue 2521 286001 687 41614 := h343.bit (t:=11601547) rfl
  have h1375 : Residue 2521 286001 1375 148359 := h687.bit (t:=15264557) rfl
  have h2750 : Residue 2521 286001 2750 41922 := h1375.sq (t:=76959) rfl
  have h5500 : Residue 2521 286001 5500 263940 := h2750.sq (t:=6144) rfl
  have h11000 : Residue 2521 286001 11000 200020 := h5500.sq (t:=243580) rfl
  have h22000 : Residue 2521 286001 22000 178513 := h11000.sq (t:=139887) rfl
  have f13 : Tests 2521 286001 286000 13 := Tests.leaf prime_13.arith (t:=22000) rfl
    (h22000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h286000 (((f2.pair f2).pair (f2.pair f2)).pair ((f5.pair f5).pair (f5.pair (f11.pair f13))))

theorem prime_286001 : Prime 286001 := lucas (a:=2521) (k:=286000) (by decide) rfl ord_2521_286001_286000

theorem ord_286001_2521_2520 : Order 286001 2521 2520 := by
  have h0 := Residue.one 286001 2521
  have h1 : Residue 286001 2521 1 1128 := h0.bit (t:=113) rfl
  have h2 : Residue 286001 2521 2 1800 := h1.sq (t:=504) rfl
  have h4 : Residue 286001 2521 4 515 := h2.sq (t:=1285) rfl
  have h9 : Residue 286001 2521 9 1688 := h4.bit (t:=30089097) rfl
  have h19 : Residue 286001 2521 19 1838 := h9.bit (t:=323250786) rfl
  have h39 : Residue 286001 2521 39 1346 := h19.bit (t:=383253138) rfl
  have h78 : Residue 286001 2521 78 1638 := h39.sq (t:=718) rfl
  have h157 : Residue 286001 2521 157 527 := h78.bit (t:=304384477) rfl
  have h315 : Residue 286001 2521 315 1205 := h157.bit (t:=31507644) rfl
  have h630 : Residue 286001 2521 630 2450 := h315.sq (t:=575) rfl
  have h1260 : Residue 286001 2521 1260 2520 := h630.sq (t:=2380) rfl
  have h2520 : Residue 286001 2521 2520 1 := h1260.sq (t:=2519) rfl
  have f2 : Tests 286001 2521 2520 2 := Tests.leaf primeTwo.arith (t:=1260) rfl
    (h1260.miss (by decide) (by decide) (by decide))
  have h3 : Residue 286001 2521 3 995 := h1.bit (t:=144348709) rfl
  have h6 : Residue 286001 2521 6 1793 := h3.sq (t:=392) rfl
  have h13 : Residue 286001 2521 13 2096 := h6.bit (t:=364716393) rfl
  have h26 : Residue 286001 2521 26 1634 := h13.sq (t:=1742) rfl
  have h52 : Residue 286001 2521 52 217 := h26.sq (t:=1059) rfl
  have h105 : Residue 286001 2521 105 1443 := h52.bit (t:=5342126) rfl
  have h210 : Residue 286001 2521 210 2424 := h105.sq (t:=825) rfl
  have h420 : Residue 286001 2521 420 1846 := h210.sq (t:=2330) rfl
  have h840 : Residue 286001 2521 840 1845 := h420.sq (t:=1351) rfl
  have f3 : Tests 286001 2521 2520 3 := Tests.leaf primeThree.arith (t:=840) rfl
    (h840.miss (by decide) (by decide) (by decide))
  have h7 : Residue 286001 2521 7 662 := h3.bit (t:=112315803) rfl
  have h15 : Residue 286001 2521 15 1384 := h7.bit (t:=49717660) rfl
  have h31 : Residue 286001 2521 31 1234 := h15.bit (t:=217303582) rfl
  have h63 : Residue 286001 2521 63 544 := h31.bit (t:=172752772) rfl
  have h126 : Residue 286001 2521 126 979 := h63.sq (t:=117) rfl
  have h252 : Residue 286001 2521 252 461 := h126.sq (t:=380) rfl
  have h504 : Residue 286001 2521 504 757 := h252.sq (t:=84) rfl
  have f5 : Tests 286001 2521 2520 5 := Tests.leaf five_prime.arith (t:=504) rfl
    (h504.miss (by decide) (by decide) (by decide))
  have h5 : Residue 286001 2521 5 1090 := h2.bit (t:=367569710) rfl
  have h11 : Residue 286001 2521 11 595 := h5.bit (t:=134786905) rfl
  have h22 : Residue 286001 2521 22 1085 := h11.sq (t:=140) rfl
  have h45 : Residue 286001 2521 45 781 := h22.bit (t:=133553164) rfl
  have h90 : Residue 286001 2521 90 2400 := h45.sq (t:=241) rfl
  have h180 : Residue 286001 2521 180 2036 := h90.sq (t:=2284) rfl
  have h360 : Residue 286001 2521 360 772 := h180.sq (t:=1644) rfl
  have f7 : Tests 286001 2521 2520 7 := Tests.leaf prime_7.arith (t:=360) rfl
    (h360.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2520 ((f2.pair (f2.pair f2)).pair ((f3.pair f3).pair (f5.pair f7)))

theorem prime_2521 : Prime 2521 := lucas (a:=286001) (k:=2520) (by decide) rfl ord_286001_2521_2520

theorem ord_2521_81796572001_81796286000 : Order 2521 81796572001 81796286000 := by
  have h0 := Residue.one 2521 81796572001
  have h1 : Residue 2521 81796572001 1 2521 := h0.bit (t:=0) rfl
  have h2 : Residue 2521 81796572001 2 6355441 := h1.sq (t:=0) rfl
  have h4 : Residue 2521 81796572001 4 65920307988 := h2.sq (t:=493) rfl
  have h9 : Residue 2521 81796572001 9 28173620145 := h4.bit (t:=133929484722879) rfl
  have h19 : Residue 2521 81796572001 19 29090654450 := h9.bit (t:=24463751249575) rfl
  have h38 : Residue 2521 81796572001 38 73842332653 := h19.sq (t:=10345985847) rfl
  have h76 : Residue 2521 81796572001 76 80626325741 := h38.sq (t:=66661596668) rfl
  have h152 : Residue 2521 81796572001 152 65197265135 := h76.sq (t:=79472821946) rfl
  have h304 : Residue 2521 81796572001 304 11285601948 := h152.sq (t:=51966522277) rfl
  have h609 : Residue 2521 81796572001 609 56611318401 := h304.bit (t:=3925429654383) rfl
  have h1218 : Residue 2521 81796572001 1218 44472100989 := h609.sq (t:=39180631812) rfl
  have h2437 : Residue 2521 81796572001 2437 4710674458 := h1218.bit (t:=60955519492583) rfl
  have h4875 : Residue 2521 81796572001 4875 39861999460 := h2437.bit (t:=683917831584) rfl
  have h9750 : Residue 2521 81796572001 9750 2441022353 := h4875.sq (t:=19425985247) rfl
  have h19501 : Residue 2521 81796572001 19501 17867143584 := h9750.bit (t:=183645907705) rfl
  have h39003 : Residue 2521 81796572001 39003 51569633019 := h19501.bit (t:=9838932869157) rfl
  have h78007 : Residue 2521 81796572001 78007 51099008250 := h39003.bit (t:=81964505703831) rfl
  have h156014 : Residue 2521 81796572001 156014 23238465172 := h78007.sq (t:=31921981328) rfl
  have h312028 : Residue 2521 81796572001 312028 16769932848 := h156014.sq (t:=6602064736) rfl
  have h624056 : Residue 2521 81796572001 624056 3505755542 := h312028.sq (t:=3438171562) rfl
  have h1248112 : Residue 2521 81796572001 1248112 79327899034 := h624056.sq (t:=150254730) rfl
  have h2496224 : Residue 2521 81796572001 2496224 27342572957 := h1248112.sq (t:=76933732199) rfl
  have h4992449 : Residue 2521 81796572001 4992449 9050107510 := h2496224.bit (t:=23041805247819) rfl
  have h9984898 : Residue 2521 81796572001 9984898 49827477293 := h4992449.sq (t:=1001318807) rfl
  have h19969796 : Residue 2521 81796572001 19969796 24740900743 := h9984898.sq (t:=30353075106) rfl
  have h39939592 : Residue 2521 81796572001 39939592 9197768586 := h19969796.sq (t:=7483347463) rfl
  have h79879185 : Residue 2521 81796572001 79879185 51704285181 := h39939592.bit (t:=2607370212135) rfl
  have h159758371 : Residue 2521 81796572001 159758371 69467270627 := h79879185.bit (t:=82393095401854) rfl
  have h319516742 : Residue 2521 81796572001 319516742 53538000593 := h159758371.sq (t:=58996380536) rfl
  have h639033484 : Residue 2521 81796572001 639033484 19160706814 := h319516742.sq (t:=35042024835) rfl
  have h1278066968 : Residue 2521 81796572001 1278066968 73829819862 := h639033484.sq (t:=4488362734) rfl
  have h2556133937 : Residue 2521 81796572001 2556133937 49670625097 := h1278066968.bit (t:=167996935620827) rfl
  have h5112267875 : Residue 2521 81796572001 5112267875 76956994728 := h2556133937.bit (t:=76039104483361) rfl
  have h10224535750 : Residue 2521 81796572001 10224535750 40446918024 := h5112267875.sq (t:=72403755960) rfl
  have h20449071500 : Residue 2521 81796572001 20449071500 17573654824 := h10224535750.sq (t:=20000265752) rfl
  have h40898143000 : Residue 2521 81796572001 40898143000 81796572000 := h20449071500.sq (t:=3775626976) rfl
  have h81796286000 : Residue 2521 81796572001 81796286000 1 := h40898143000.sq (t:=81796571999) rfl
  have f2 : Tests 2521 81796572001 81796286000 2 := Tests.leaf primeTwo.arith (t:=40898143000) rfl
    (h40898143000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2521 81796572001 3 16022066761 := h1.bit (t:=0) rfl
  have h7 : Residue 2521 81796572001 7 23865391001 := h3.bit (t:=7911791185040) rfl
  have h15 : Residue 2521 81796572001 15 11571621659 := h7.bit (t:=17553949738862) rfl
  have h30 : Residue 2521 81796572001 30 79123410684 := h15.sq (t:=1637017597) rfl
  have h60 : Residue 2521 81796572001 60 35294085965 := h30.sq (t:=76537609891) rfl
  have h121 : Residue 2521 81796572001 121 24965800430 := h60.bit (t:=38392078127795) rfl
  have h243 : Residue 2521 81796572001 243 36155634316 := h121.bit (t:=19210060450584) rfl
  have h487 : Residue 2521 81796572001 487 56773623526 := h243.bit (t:=40289299161450) rfl
  have h975 : Residue 2521 81796572001 975 56239217717 := h487.bit (t:=99341558610479) rfl
  have h1950 : Residue 2521 81796572001 1950 80604812511 := h975.sq (t:=38667263578) rfl
  have h3900 : Residue 2521 81796572001 3900 35530728406 := h1950.sq (t:=79430416715) rfl
  have h7800 : Residue 2521 81796572001 7800 40614119935 := h3900.sq (t:=15433808901) rfl
  have h15601 : Residue 2521 81796572001 15601 13288215576 := h7800.bit (t:=50838395607649) rfl
  have h31202 : Residue 2521 81796572001 31202 53223138274 := h15601.sq (t:=2158729502) rfl
  have h62405 : Residue 2521 81796572001 62405 36840852183 := h31202.bit (t:=87304916282413) rfl
  have h124811 : Residue 2521 81796572001 124811 56480030137 := h62405.bit (t:=41830887363632) rfl
  have h249622 : Residue 2521 81796572001 249622 64477349161 := h124811.sq (t:=38999113608) rfl
  have h499244 : Residue 2521 81796572001 499244 58539670518 := h249622.sq (t:=50825217403) rfl
  have h998489 : Residue 2521 81796572001 998489 32650791180 := h499244.bit (t:=105618085245624) rfl
  have h1996979 : Residue 2521 81796572001 1996979 9805269356 := h998489.bit (t:=32856792203044) rfl
  have h3993959 : Residue 2521 81796572001 3993959 27296307724 := h1996979.bit (t:=2963171577732) rfl
  have h7987918 : Residue 2521 81796572001 7987918 69798694109 := h3993959.sq (t:=9109042067) rfl
  have h15975837 : Residue 2521 81796572001 15975837 27516210035 := h7987918.bit (t:=150152420321966) rfl
  have h31951674 : Residue 2521 81796572001 31951674 17851264912 := h15975837.sq (t:=9256400313) rfl
  have h63903348 : Residue 2521 81796572001 63903348 19786559828 := h31951674.sq (t:=3895855916) rfl
  have h127806696 : Residue 2521 81796572001 127806696 20503692246 := h63903348.sq (t:=4786361338) rfl
  have h255613393 : Residue 2521 81796572001 255613393 1509826967 := h127806696.bit (t:=12956923409869) rfl
  have h511226787 : Residue 2521 81796572001 511226787 59691707398 := h255613393.bit (t:=70257403971) rfl
  have h1022453575 : Residue 2521 81796572001 1022453575 6606520088 := h511226787.bit (t:=109816031516396) rfl
  have h2044907150 : Residue 2521 81796572001 2044907150 64448586385 := h1022453575.sq (t:=533593359) rfl
  have h4089814300 : Residue 2521 81796572001 4089814300 49258254069 := h2044907150.sq (t:=50779882156) rfl
  have h8179628600 : Residue 2521 81796572001 8179628600 34594128325 := h4089814300.sq (t:=29663536436) rfl
  have h16359257200 : Residue 2521 81796572001 16359257200 58945511480 := h8179628600.sq (t:=14630854145) rfl
  have f5 : Tests 2521 81796572001 81796286000 5 := Tests.leaf five_prime.arith (t:=16359257200) rfl
    (h16359257200.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2521 81796572001 6 74732792824 := h3.sq (t:=3138354297) rfl
  have h13 : Residue 2521 81796572001 13 51850410579 := h6.bit (t:=172131426299917) rfl
  have h27 : Residue 2521 81796572001 27 37251889118 := h13.bit (t:=82859468237443) rfl
  have h55 : Residue 2521 81796572001 55 3427692608 := h27.bit (t:=42769516981796) rfl
  have h110 : Residue 2521 81796572001 110 73442339902 := h55.sq (t:=143637762) rfl
  have h221 : Residue 2521 81796572001 221 8724842599 := h110.bit (t:=166238171309085) rfl
  have h443 : Residue 2521 81796572001 443 13353823494 := h221.bit (t:=2346134705827) rfl
  have h886 : Residue 2521 81796572001 886 70935001317 := h443.sq (t:=2180098719) rfl
  have h1772 : Residue 2521 81796572001 1772 72338557927 := h886.sq (t:=61515712562) rfl
  have h3545 : Residue 2521 81796572001 3545 15664118766 := h1772.bit (t:=161278856691643) rfl
  have h7091 : Residue 2521 81796572001 7091 27775445020 := h3545.bit (t:=7562226430856) rfl
  have h14183 : Residue 2521 81796572001 14183 37846982143 := h7091.bit (t:=23777149822257) rfl
  have h28366 : Residue 2521 81796572001 28366 73668832791 := h14183.sq (t:=17511663658) rfl
  have h56732 : Residue 2521 81796572001 56732 34440909025 := h28366.sq (t:=66348708656) rfl
  have h113464 : Residue 2521 81796572001 113464 29804663191 := h56732.sq (t:=14501539434) rfl
  have h226929 : Residue 2521 81796572001 226929 33834323739 := h113464.bit (t:=27378281166862) rfl
  have h453859 : Residue 2521 81796572001 453859 9708639782 := h226929.bit (t:=35281963257259) rfl
  have h907718 : Residue 2521 81796572001 907718 23613952778 := h453859.sq (t:=1152342746) rfl
  have h1815436 : Residue 2521 81796572001 1815436 8992768270 := h907718.sq (t:=6817141014) rfl
  have h3630872 : Residue 2521 81796572001 3630872 25584530114 := h1815436.sq (t:=988670786) rfl
  have h7261744 : Residue 2521 81796572001 7261744 13955969635 := h3630872.sq (t:=8002391361) rfl
  have h14523488 : Residue 2521 81796572001 14523488 61936329238 := h7261744.sq (t:=2381139987) rfl
  have h29046976 : Residue 2521 81796572001 29046976 47148678709 := h14523488.sq (t:=46898161935) rfl
  have h58093953 : Residue 2521 81796572001 58093953 37708233561 := h29046976.bit (t:=68513601229240) rfl
  have h116187906 : Residue 2521 81796572001 116187906 1622058656 := h58093953.sq (t:=17383502065) rfl
  have h232375812 : Residue 2521 81796572001 232375812 22760320266 := h116187906.sq (t:=32166070) rfl
  have h464751625 : Residue 2521 81796572001 464751625 2027958502 := h232375812.bit (t:=15965939529374) rfl
  have h929503250 : Residue 2521 81796572001 929503250 33162901422 := h464751625.sq (t:=50278582) rfl
  have h1859006500 : Residue 2521 81796572001 1859006500 43582251430 := h929503250.sq (t:=13445282654) rfl
  have h3718013000 : Residue 2521 81796572001 3718013000 5932696349 := h1859006500.sq (t:=23221176551) rfl
  have h7436026000 : Residue 2521 81796572001 7436026000 8307167989 := h3718013000.sq (t:=430297812) rfl
  have f11 : Tests 2521 81796572001 81796286000 11 := Tests.leaf prime_11.arith (t:=7436026000) rfl
    (h7436026000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2521 81796572001 5 56258703717 := h2.bit (t:=1244884) rfl
  have h11 : Residue 2521 81796572001 11 58004605908 := h5.bit (t:=97547733862461) rfl
  have h23 : Residue 2521 81796572001 23 75270039921 := h11.bit (t:=103696166957823) rfl
  have h46 : Residue 2521 81796572001 46 9299983714 := h23.sq (t:=69264258527) rfl
  have h93 : Residue 2521 81796572001 93 24123615522 := h46.bit (t:=2665643816194) rfl
  have h187 : Residue 2521 81796572001 187 52697761252 := h93.bit (t:=17935873766912) rfl
  have h375 : Residue 2521 81796572001 375 56814315855 := h187.bit (t:=85589812213729) rfl
  have h750 : Residue 2521 81796572001 750 16509552793 := h375.sq (t:=39462124232) rfl
  have h1500 : Residue 2521 81796572001 1500 69104618665 := h750.sq (t:=3332234184) rfl
  have h3000 : Residue 2521 81796572001 3000 71082975782 := h1500.sq (t:=58382010443) rfl
  have h6000 : Residue 2521 81796572001 6000 74535116687 := h3000.sq (t:=61772630837) rfl
  have h12001 : Residue 2521 81796572001 12001 12130250958 := h6000.bit (t:=171222018994891) rfl
  have h24002 : Residue 2521 81796572001 24002 12006500340 := h12001.sq (t:=1798889424) rfl
  have h48004 : Residue 2521 81796572001 48004 58479022840 := h24002.sq (t:=1762372760) rfl
  have h96008 : Residue 2521 81796572001 96008 27191679087 := h48004.sq (t:=41808550513) rfl
  have h192017 : Residue 2521 81796572001 192017 62674629880 := h96008.bit (t:=22788188049569) rfl
  have h384034 : Residue 2521 81796572001 384034 24495198661 := h192017.sq (t:=48022907739) rfl
  have h768069 : Residue 2521 81796572001 768069 24774426541 := h384034.bit (t:=18492672327300) rfl
  have h1536138 : Residue 2521 81796572001 1536138 53600890470 := h768069.sq (t:=7503642211) rfl
  have h3072276 : Residue 2521 81796572001 3072276 61529373566 := h1536138.sq (t:=35124399334) rfl
  have h6144552 : Residue 2521 81796572001 6144552 51752059049 := h3072276.sq (t:=46283893307) rfl
  have h12289105 : Residue 2521 81796572001 12289105 4975579455 := h6144552.bit (t:=82545425343466) rfl
  have h24578210 : Residue 2521 81796572001 24578210 16307410976 := h12289105.sq (t:=302658049) rfl
  have h49156421 : Residue 2521 81796572001 49156421 7037879487 := h24578210.bit (t:=8196109936609) rfl
  have h98312843 : Residue 2521 81796572001 98312843 13845774691 := h49156421.bit (t:=1526586418358) rfl
  have h196625687 : Residue 2521 81796572001 196625687 26300610346 := h98312843.bit (t:=5908432287255) rfl
  have h393251375 : Residue 2521 81796572001 393251375 41263514636 := h196625687.bit (t:=21319126009400) rfl
  have h786502750 : Residue 2521 81796572001 786502750 49238546084 := h393251375.sq (t:=20816002412) rfl
  have h1573005500 : Residue 2521 81796572001 1573005500 114950341 := h786502750.sq (t:=29639804715) rfl
  have h3146011000 : Residue 2521 81796572001 3146011000 80858402740 := h1573005500.sq (t:=161541) rfl
  have h6292022000 : Residue 2521 81796572001 6292022000 19229741749 := h3146011000.sq (t:=79930993851) rfl
  have f13 : Tests 2521 81796572001 81796286000 13 := Tests.leaf prime_13.arith (t:=6292022000) rfl
    (h6292022000.miss (by decide) (by decide) (by decide))
  have h8 : Residue 2521 81796572001 8 44170292786 := h4.sq (t:=53125539358) rfl
  have h17 : Residue 2521 81796572001 17 33418001526 := h8.bit (t:=60130982286190) rfl
  have h34 : Residue 2521 81796572001 34 28205719236 := h17.sq (t:=13652929440) rfl
  have h69 : Residue 2521 81796572001 69 6373690716 := h34.bit (t:=24519527646900) rfl
  have h139 : Residue 2521 81796572001 139 2813362125 := h69.bit (t:=1252044351651) rfl
  have h279 : Residue 2521 81796572001 279 53358902790 := h139.bit (t:=243943367835) rfl
  have h558 : Residue 2521 81796572001 558 17102635535 := h279.sq (t:=34807968565) rfl
  have h1117 : Residue 2521 81796572001 1117 55810433167 := h558.bit (t:=9014960414058) rfl
  have h2234 : Residue 2521 81796572001 2234 18431000059 := h1117.sq (t:=38079889830) rfl
  have h4468 : Residue 2521 81796572001 4468 4035664150 := h2234.sq (t:=4153007331) rfl
  have h8937 : Residue 2521 81796572001 8937 43571420923 := h4468.bit (t:=501958457577) rfl
  have h17875 : Residue 2521 81796572001 17875 31221144813 := h8937.bit (t:=58511494176196) rfl
  have h35750 : Residue 2521 81796572001 35750 55762557575 := h17875.sq (t:=11916879394) rfl
  have h71500 : Residue 2521 81796572001 71500 6054106546 := h35750.sq (t:=38014586079) rfl
  have h143000 : Residue 2521 81796572001 143000 80755528360 := h71500.sq (t:=448089756) rfl
  have h286000 : Residue 2521 81796572001 286000 2082087281 := h143000.sq (t:=79727734319) rfl
  have f286001 : Tests 2521 81796572001 81796286000 286001 := Tests.leaf prime_286001.arith (t:=286000) rfl
    (h286000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h81796286000 (((f2.pair f2).pair (f2.pair (f2.pair f5))).pair ((f5.pair f5).pair (f11.pair (f13.pair f286001))))

theorem hit_206209158014521 : Preimage 720719999 206209158014521 :=
  ray_pin (a:=286000) (b:=2520) (k:=2520) prime_286001 prime_2521 (by decide) rfl rfl
    ord_2521_81796572001_81796286000 ord_286001_2521_2520 rfl rfl (by decide)

theorem ord_1601_450451_450450 : Order 1601 450451 450450 := by
  have h0 := Residue.one 1601 450451
  have h1 : Residue 1601 450451 1 1601 := h0.bit (t:=0) rfl
  have h3 : Residue 1601 450451 3 76191 := h1.bit (t:=9110) rfl
  have h6 : Residue 1601 450451 6 106444 := h3.sq (t:=12887) rfl
  have h13 : Residue 1601 450451 13 33767 := h6.bit (t:=40270419) rfl
  have h27 : Residue 1601 450451 27 121286 := h13.bit (t:=4052553) rfl
  have h54 : Residue 1601 450451 54 365940 := h27.sq (t:=32656) rfl
  have h109 : Residue 1601 450451 109 49925 := h54.bit (t:=475952425) rfl
  have h219 : Residue 1601 450451 219 240823 := h109.bit (t:=8858902) rfl
  have h439 : Residue 1601 450451 439 435743 := h219.bit (t:=206129286) rfl
  have h879 : Residue 1601 450451 879 289098 := h439.bit (t:=674845901) rfl
  have h1759 : Residue 1601 450451 1759 264749 := h879.bit (t:=297053005) rfl
  have h3519 : Residue 1601 450451 3519 271950 := h1759.bit (t:=249122201) rfl
  have h7038 : Residue 1601 450451 7038 405967 := h3519.sq (t:=164183) rfl
  have h14076 : Residue 1601 450451 14076 445464 := h7038.sq (t:=365875) rfl
  have h28153 : Residue 1601 450451 28153 425326 := h14076.bit (t:=705292070) rfl
  have h56306 : Residue 1601 450451 56306 183774 := h28153.sq (t:=401602) rfl
  have h112612 : Residue 1601 450451 112612 319351 := h56306.sq (t:=74975) rfl
  have h225225 : Residue 1601 450451 225225 450450 := h112612.bit (t:=362476901) rfl
  have h450450 : Residue 1601 450451 450450 1 := h225225.sq (t:=450449) rfl
  have f2 : Tests 1601 450451 450450 2 := Tests.leaf primeTwo.arith (t:=225225) rfl
    (h225225.miss (by decide) (by decide) (by decide))
  have h2 : Residue 1601 450451 2 310946 := h1.sq (t:=5) rfl
  have h4 : Residue 1601 450451 4 360021 := h2.sq (t:=214645) rfl
  have h9 : Residue 1601 450451 9 155000 := h4.bit (t:=460680091) rfl
  have h18 : Residue 1601 450451 18 195915 := h9.sq (t:=53335) rfl
  have h36 : Residue 1601 450451 36 207966 := h18.sq (t:=85209) rfl
  have h73 : Residue 1601 450451 73 343887 := h36.bit (t:=153719319) rfl
  have h146 : Residue 1601 450451 146 16386 := h73.sq (t:=262533) rfl
  have h293 : Residue 1601 450451 293 200786 := h146.bit (t:=954310) rfl
  have h586 : Residue 1601 450451 586 103747 := h293.sq (t:=89499) rfl
  have h1173 : Residue 1601 450451 1173 34672 := h586.bit (t:=38255587) rfl
  have h2346 : Residue 1601 450451 2346 344316 := h1173.sq (t:=2668) rfl
  have h4692 : Residue 1601 450451 4692 210068 := h2346.sq (t:=263188) rfl
  have h9384 : Residue 1601 450451 9384 132409 := h4692.sq (t:=97965) rfl
  have h18768 : Residue 1601 450451 18768 139910 := h9384.sq (t:=38921) rfl
  have h37537 : Residue 1601 450451 37537 254961 := h18768.bit (t:=69573089) rfl
  have h75075 : Residue 1601 450451 75075 269686 := h37537.bit (t:=231042185) rfl
  have h150150 : Residue 1601 450451 150150 269685 := h75075.sq (t:=161461) rfl
  have f3 : Tests 1601 450451 450450 3 := Tests.leaf primeThree.arith (t:=150150) rfl
    (h150150.miss (by decide) (by decide) (by decide))
  have h5 : Residue 1601 450451 5 266792 := h2.bit (t:=343647924) rfl
  have h10 : Residue 1601 450451 10 406950 := h5.sq (t:=158014) rfl
  have h21 : Residue 1601 450451 21 364978 := h10.bit (t:=588607622) rfl
  have h43 : Residue 1601 450451 43 375682 := h21.bit (t:=473453302) rfl
  have h87 : Residue 1601 450451 87 86912 := h43.bit (t:=501631212) rfl
  have h175 : Residue 1601 450451 175 330331 := h87.bit (t:=26847463) rfl
  have h351 : Residue 1601 450451 351 68182 := h175.bit (t:=387830929) rfl
  have h703 : Residue 1601 450451 703 407940 := h351.bit (t:=16522784) rfl
  have h1407 : Residue 1601 450451 1407 299346 := h703.bit (t:=591474954) rfl
  have h2815 : Residue 1601 450451 2815 322311 := h1407.bit (t:=318486255) rfl
  have h5630 : Residue 1601 450451 5630 19748 := h2815.sq (t:=230623) rfl
  have h11261 : Residue 1601 450451 11261 215569 := h5630.bit (t:=1386085) rfl
  have h22522 : Residue 1601 450451 22522 117248 := h11261.sq (t:=103163) rfl
  have h45045 : Residue 1601 450451 45045 29019 := h22522.bit (t:=48860135) rfl
  have h90090 : Residue 1601 450451 90090 209442 := h45045.sq (t:=1869) rfl
  have f5 : Tests 1601 450451 450450 5 := Tests.leaf five_prime.arith (t:=90090) rfl
    (h90090.miss (by decide) (by decide) (by decide))
  have h7 : Residue 1601 450451 7 146366 := h3.bit (t:=20632465) rfl
  have h15 : Residue 1601 450451 15 151223 := h7.bit (t:=76141983) rfl
  have h31 : Residue 1601 450451 31 138419 := h15.bit (t:=81279210) rfl
  have h62 : Residue 1601 450451 62 336727 := h31.sq (t:=42534) rfl
  have h125 : Residue 1601 450451 125 373929 := h62.bit (t:=402995000) rfl
  have h251 : Residue 1601 450451 251 373411 := h125.bit (t:=496960730) rfl
  have h502 : Residue 1601 450451 502 19224 := h251.sq (t:=309547) rfl
  have h1005 : Residue 1601 450451 1005 303923 := h502.bit (t:=1313503) rfl
  have h2010 : Residue 1601 450451 2010 158320 := h1005.sq (t:=205059) rfl
  have h4021 : Residue 1601 450451 4021 32494 := h2010.bit (t:=89087206) rfl
  have h8043 : Residue 1601 450451 8043 125582 := h4021.bit (t:=3752754) rfl
  have h16087 : Residue 1601 450451 16087 11262 := h8043.bit (t:=56052962) rfl
  have h32175 : Residue 1601 450451 32175 256754 := h16087.bit (t:=450790) rfl
  have h64350 : Residue 1601 450451 64350 13568 := h32175.sq (t:=146348) rfl
  have f7 : Tests 1601 450451 450450 7 := Tests.leaf prime_7.arith (t:=64350) rfl
    (h64350.miss (by decide) (by decide) (by decide))
  have h19 : Residue 1601 450451 19 146019 := h9.bit (t:=85390031) rfl
  have h39 : Residue 1601 450451 39 73130 := h19.bit (t:=75781381) rfl
  have h79 : Residue 1601 450451 79 158666 := h39.bit (t:=19007934) rfl
  have h159 : Residue 1601 450451 159 152234 := h79.bit (t:=89477022) rfl
  have h319 : Residue 1601 450451 319 449481 := h159.bit (t:=82369625) rfl
  have h639 : Residue 1601 450451 639 72756 := h319.bit (t:=718069455) rfl
  have h1279 : Residue 1601 450451 1279 224175 := h639.bit (t:=18814011) rfl
  have h2559 : Residue 1601 450451 2559 227741 := h1279.bit (t:=178615084) rfl
  have h5118 : Residue 1601 450451 5118 134039 := h2559.sq (t:=115142) rfl
  have h10237 : Residue 1601 450451 10237 237971 := h5118.bit (t:=63856650) rfl
  have h20475 : Residue 1601 450451 20475 297109 := h10237.bit (t:=201275932) rfl
  have h40950 : Residue 1601 450451 40950 226764 := h20475.sq (t:=195967) rfl
  have f11 : Tests 1601 450451 450450 11 := Tests.leaf prime_11.arith (t:=40950) rfl
    (h40950.miss (by decide) (by decide) (by decide))
  have h8 : Residue 1601 450451 8 97446 := h4.sq (t:=287745) rfl
  have h16 : Residue 1601 450451 16 215836 := h8.sq (t:=21080) rfl
  have h33 : Residue 1601 450451 33 241324 := h16.bit (t:=165573772) rfl
  have h67 : Residue 1601 450451 67 374599 := h33.bit (t:=206987827) rfl
  have h135 : Residue 1601 450451 135 401083 := h67.bit (t:=498743218) rfl
  have h270 : Residue 1601 450451 270 259514 := h135.sq (t:=357125) rfl
  have h541 : Residue 1601 450451 541 444000 := h270.bit (t:=239367596) rfl
  have h1082 : Residue 1601 450451 1082 173909 := h541.sq (t:=437641) rfl
  have h2165 : Residue 1601 450451 2165 436824 := h1082.bit (t:=107494907) rfl
  have h4331 : Residue 1601 450451 4331 241529 := h2165.bit (t:=678198397) rfl
  have h8662 : Residue 1601 450451 8662 150635 := h4331.sq (t:=129506) rfl
  have h17325 : Residue 1601 450451 17325 301512 := h8662.bit (t:=80648363) rfl
  have h34650 : Residue 1601 450451 34650 366226 := h17325.sq (t:=201818) rfl
  have f13 : Tests 1601 450451 450450 13 := Tests.leaf prime_13.arith (t:=34650) rfl
    (h34650.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h450450 (((f2.pair f3).pair (f3.pair f5)).pair ((f5.pair f7).pair (f11.pair f13)))

theorem prime_450451 : Prime 450451 := lucas (a:=1601) (k:=450450) (by decide) rfl ord_1601_450451_450450

theorem ord_450451_1601_1600 : Order 450451 1601 1600 := by
  have h0 := Residue.one 450451 1601
  have h1 : Residue 450451 1601 1 570 := h0.bit (t:=281) rfl
  have h3 : Residue 450451 1601 3 527 := h1.bit (t:=91412573) rfl
  have h6 : Residue 450451 1601 6 756 := h3.sq (t:=173) rfl
  have h12 : Residue 450451 1601 12 1580 := h6.sq (t:=356) rfl
  have h25 : Residue 450451 1601 25 13 := h12.bit (t:=702377187) rfl
  have h50 : Residue 450451 1601 50 169 := h25.sq (t:=0) rfl
  have h100 : Residue 450451 1601 100 1344 := h50.sq (t:=17) rfl
  have h200 : Residue 450451 1601 200 408 := h100.sq (t:=1128) rfl
  have h400 : Residue 450451 1601 400 1561 := h200.sq (t:=103) rfl
  have h800 : Residue 450451 1601 800 1600 := h400.sq (t:=1521) rfl
  have h1600 : Residue 450451 1601 1600 1 := h800.sq (t:=1599) rfl
  have f2 : Tests 450451 1601 1600 2 := Tests.leaf primeTwo.arith (t:=800) rfl
    (h800.miss (by decide) (by decide) (by decide))
  have h2 : Residue 450451 1601 2 1498 := h1.sq (t:=202) rfl
  have h5 : Residue 450451 1601 5 153 := h2.bit (t:=631364051) rfl
  have h10 : Residue 450451 1601 10 995 := h5.sq (t:=14) rfl
  have h20 : Residue 450451 1601 20 607 := h10.sq (t:=618) rfl
  have h40 : Residue 450451 1601 40 219 := h20.sq (t:=230) rfl
  have h80 : Residue 450451 1601 80 1532 := h40.sq (t:=29) rfl
  have h160 : Residue 450451 1601 160 1559 := h80.sq (t:=1465) rfl
  have h320 : Residue 450451 1601 320 163 := h160.sq (t:=1518) rfl
  have f5 : Tests 450451 1601 1600 5 := Tests.leaf five_prime.arith (t:=320) rfl
    (h320.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1600 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f2).pair (f5.pair f5)))

theorem prime_1601 : Prime 1601 := lucas (a:=450451) (k:=1600) (by decide) rfl ord_450451_1601_1600

theorem ord_1601_202906103401_202905652950 : Order 1601 202906103401 202905652950 := by
  have h0 := Residue.one 1601 202906103401
  have h1 : Residue 1601 202906103401 1 1601 := h0.bit (t:=0) rfl
  have h2 : Residue 1601 202906103401 2 2563201 := h1.sq (t:=0) rfl
  have h5 : Residue 1601 202906103401 5 119491403562 := h2.bit (t:=51839) rfl
  have h11 : Residue 1601 202906103401 11 16549294093 := h5.bit (t:=112659947890751) rfl
  have h23 : Residue 1601 202906103401 23 130254685859 := h11.bit (t:=2161001999190) rfl
  have h47 : Residue 1601 202906103401 47 40556897396 := h23.bit (t:=133869898091085) rfl
  have h94 : Residue 1601 202906103401 94 21002953878 := h47.sq (t:=8106517738) rfl
  have h188 : Residue 1601 202906103401 188 170946373715 := h94.sq (t:=2174030569) rfl
  have h377 : Residue 1601 202906103401 377 145584518570 := h188.bit (t:=230577011615655) rfl
  have h755 : Residue 1601 202906103401 755 50980265254 := h377.bit (t:=167234782783246) rfl
  have h1511 : Residue 1601 202906103401 1511 124595074898 := h755.bit (t:=20506918374018) rfl
  have h3023 : Residue 1601 202906103401 3023 37826226618 := h1511.bit (t:=122489249057786) rfl
  have h6047 : Residue 1601 202906103401 6047 44861625819 := h3023.bit (t:=11289696353505) rfl
  have h12094 : Residue 1601 202906103401 12094 47914332895 := h6047.sq (t:=9918703466) rfl
  have h24188 : Residue 1601 202906103401 24188 79596677433 := h12094.sq (t:=11314510792) rfl
  have h48376 : Residue 1601 202906103401 48376 78392093569 := h24188.sq (t:=31224447920) rfl
  have h96752 : Residue 1601 202906103401 96752 115593495926 := h48376.sq (t:=30286522835) rfl
  have h193505 : Residue 1601 202906103401 193505 46187608558 := h96752.bit (t:=105429711469318) rfl
  have h387011 : Residue 1601 202906103401 387011 77747586824 := h193505.bit (t:=16832443838940) rfl
  have h774023 : Residue 1601 202906103401 774023 190513384135 := h387011.bit (t:=47694692945041) rfl
  have h1548047 : Residue 1601 202906103401 1548047 60793063397 := h774023.bit (t:=286382980259628) rfl
  have h3096094 : Residue 1601 202906103401 3096094 100876309700 := h1548047.sq (t:=18214319309) rfl
  have h6192189 : Residue 1601 202906103401 6192189 85550677779 := h3096094.bit (t:=80292428520821) rfl
  have h12384378 : Residue 1601 202906103401 12384378 180737995274 := h6192189.sq (t:=36070469767) rfl
  have h24768756 : Residue 1601 202906103401 24768756 171966011781 := h12384378.sq (t:=160991820295) rfl
  have h49537512 : Residue 1601 202906103401 49537512 184910093277 := h24768756.sq (t:=145743813084) rfl
  have h99075025 : Residue 1601 202906103401 99075025 16084590096 := h49537512.bit (t:=269784787042833) rfl
  have h198150051 : Residue 1601 202906103401 198150051 144115976038 := h99075025.bit (t:=2041344093578) rfl
  have h396300103 : Residue 1601 202906103401 396300103 159851061873 := h198150051.bit (t:=163877932384571) rfl
  have h792600206 : Residue 1601 202906103401 792600206 115346656812 := h396300103.sq (t:=125931953517) rfl
  have h1585200413 : Residue 1601 202906103401 1585200413 167674047219 := h792600206.bit (t:=104979921621525) rfl
  have h3170400827 : Residue 1601 202906103401 3170400827 58209996678 := h1585200413.bit (t:=221833900552683) rfl
  have h6340801654 : Residue 1601 202906103401 6340801654 185030783371 := h3170400827.sq (t:=16699368113) rfl
  have h12681603309 : Residue 1601 202906103401 12681603309 12203419492 := h6340801654.bit (t:=270137076923149) rfl
  have h25363206618 : Residue 1601 202906103401 25363206618 165744397138 := h12681603309.sq (t:=733952526) rfl
  have h50726413237 : Residue 1601 202906103401 50726413237 183317021413 := h25363206618.bit (t:=216757400394631) rfl
  have h101452826475 : Residue 1601 202906103401 101452826475 202906103400 := h50726413237.bit (t:=265156211528969) rfl
  have h202905652950 : Residue 1601 202906103401 202905652950 1 := h101452826475.sq (t:=202906103399) rfl
  have f2 : Tests 1601 202906103401 202905652950 2 := Tests.leaf primeTwo.arith (t:=101452826475) rfl
    (h101452826475.miss (by decide) (by decide) (by decide))
  have h3 : Residue 1601 202906103401 3 4103684801 := h1.bit (t:=0) rfl
  have h7 : Residue 1601 202906103401 7 12106917893 := h3.bit (t:=132875286108) rfl
  have h15 : Residue 1601 202906103401 15 127847154043 := h7.bit (t:=1156547343406) rfl
  have h31 : Residue 1601 202906103401 31 35352433801 := h15.bit (t:=128966926727248) rfl
  have h62 : Residue 1601 202906103401 62 107823441244 := h31.sq (t:=6159472557) rfl
  have h125 : Residue 1601 202906103401 125 149005961121 := h62.bit (t:=91732366613015) rfl
  have h251 : Residue 1601 202906103401 251 137430721256 := h125.bit (t:=175187658231985) rfl
  have h503 : Residue 1601 202906103401 503 84447547279 := h251.bit (t:=149026627234057) rfl
  have h1007 : Residue 1601 202906103401 1007 79749118653 := h503.bit (t:=56269143131588) rfl
  have h2015 : Residue 1601 202906103401 2015 117332294748 := h1007.bit (t:=50182004546661) rfl
  have h4031 : Residue 1601 202906103401 4031 99467232211 := h2015.bit (t:=108625390381493) rfl
  have h8062 : Residue 1601 202906103401 8062 91989700166 := h4031.sq (t:=48760141355) rfl
  have h16125 : Residue 1601 202906103401 16125 24546883650 := h8062.bit (t:=66768962473106) rfl
  have h32250 : Residue 1601 202906103401 32250 168502165206 := h16125.sq (t:=2969597694) rfl
  have h64501 : Residue 1601 202906103401 64501 4699530753 := h32250.bit (t:=224030523007083) rfl
  have h129003 : Residue 1601 202906103401 129003 83361294516 := h64501.bit (t:=174263010693) rfl
  have h258007 : Residue 1601 202906103401 258007 98375221524 := h129003.bit (t:=54830868053532) rfl
  have h516015 : Residue 1601 202906103401 516015 68626439897 := h258007.bit (t:=76360307355679) rfl
  have h1032031 : Residue 1601 202906103401 1032031 15407051204 := h516015.bit (t:=37160295656805) rfl
  have h2064063 : Residue 1601 202906103401 2064063 9874236269 := h1032031.bit (t:=1872989199147) rfl
  have h4128126 : Residue 1601 202906103401 4128126 42547026663 := h2064063.sq (t:=480520498) rfl
  have h8256252 : Residue 1601 202906103401 8256252 192613630012 := h4128126.sq (t:=8921611757) rfl
  have h16512504 : Residue 1601 202906103401 16512504 164940965100 := h8256252.sq (t:=182843245444) rfl
  have h33025008 : Residue 1601 202906103401 33025008 167180478487 := h16512504.sq (t:=134079367313) rfl
  have h66050017 : Residue 1601 202906103401 66050017 155264323855 := h33025008.bit (t:=220529833168114) rfl
  have h132100034 : Residue 1601 202906103401 132100034 117294922743 := h66050017.sq (t:=118808699482) rfl
  have h264200068 : Residue 1601 202906103401 264200068 38688182869 := h132100034.sq (t:=67805249180) rfl
  have h528400137 : Residue 1601 202906103401 528400137 199964037352 := h264200068.bit (t:=11810081240809) rfl
  have h1056800275 : Residue 1601 202906103401 1056800275 20566912363 := h528400137.bit (t:=315500472966541) rfl
  have h2113600551 : Residue 1601 202906103401 2113600551 101024570178 := h1056800275.bit (t:=3337600994591) rfl
  have h4227201103 : Residue 1601 202906103401 4227201103 63658484539 := h2113600551.bit (t:=80528617608545) rfl
  have h8454402206 : Residue 1601 202906103401 8454402206 151375006214 := h4227201103.sq (t:=19971812507) rfl
  have h16908804412 : Residue 1601 202906103401 16908804412 29247978920 := h8454402206.sq (t:=112931016476) rfl
  have h33817608825 : Residue 1601 202906103401 33817608825 50728259502 := h16908804412.bit (t:=6749753973698) rfl
  have h67635217650 : Residue 1601 202906103401 67635217650 50728259501 := h33817608825.sq (t:=12682498303) rfl
  have f3 : Tests 1601 202906103401 202905652950 3 := Tests.leaf primeThree.arith (t:=67635217650) rfl
    (h67635217650.miss (by decide) (by decide) (by decide))
  have h4 : Residue 1601 202906103401 4 77004057569 := h2.sq (t:=32) rfl
  have h9 : Residue 1601 202906103401 9 4596106553 := h4.bit (t:=46786810633608) rfl
  have h18 : Residue 1601 202906103401 18 165254451579 := h9.sq (t:=104108230) rfl
  have h37 : Residue 1601 202906103401 37 87379005708 := h18.bit (t:=215477811300933) rfl
  have h75 : Residue 1601 202906103401 75 133310499466 := h37.bit (t:=60243530910998) rfl
  have h151 : Residue 1601 202906103401 151 63984789503 := h75.bit (t:=140224833265053) rfl
  have h302 : Residue 1601 202906103401 302 40814634618 := h151.sq (t:=20177082991) rfl
  have h604 : Residue 1601 202906103401 604 186812283105 := h302.sq (t:=8209878219) rfl
  have h1209 : Residue 1601 202906103401 1209 188798206076 := h604.bit (t:=275363946588349) rfl
  have h2418 : Residue 1601 202906103401 2418 25925381930 := h1209.sq (t:=175671219446) rfl
  have h4837 : Residue 1601 202906103401 4837 108347147736 := h2418.bit (t:=5303304299564) rfl
  have h9675 : Residue 1601 202906103401 9675 176265651374 := h4837.bit (t:=92625632573122) rfl
  have h19350 : Residue 1601 202906103401 19350 146905151943 := h9675.sq (t:=153122943733) rfl
  have h38701 : Residue 1601 202906103401 38701 125138537536 := h19350.bit (t:=170282600731913) rfl
  have h77402 : Residue 1601 202906103401 77402 107832127921 := h38701.sq (t:=77176848375) rfl
  have h154804 : Residue 1601 202906103401 154804 85940337384 := h77402.sq (t:=57306151057) rfl
  have h309609 : Residue 1601 202906103401 309609 142271065635 := h154804.bit (t:=58276079856021) rfl
  have h619218 : Residue 1601 202906103401 619218 76150264863 := h309609.sq (t:=99755777562) rfl
  have h1238437 : Residue 1601 202906103401 1238437 111161792713 := h619218.bit (t:=45755052456056) rfl
  have h2476875 : Residue 1601 202906103401 2476875 35839865324 := h1238437.bit (t:=97500603812445) rfl
  have h4953751 : Residue 1601 202906103401 4953751 25291002150 := h2476875.bit (t:=10135121496026) rfl
  have h9907502 : Residue 1601 202906103401 9907502 5423073694 := h4953751.sq (t:=3152368406) rfl
  have h19815005 : Residue 1601 202906103401 19815005 132776742290 := h9907502.bit (t:=232053024546) rfl
  have h39630010 : Residue 1601 202906103401 39630010 82109478728 := h19815005.sq (t:=86885820572) rfl
  have h79260020 : Residue 1601 202906103401 79260020 150352100775 := h39630010.sq (t:=33227026609) rfl
  have h158520041 : Residue 1601 202906103401 158520041 93821032811 := h79260020.bit (t:=178367293440214) rfl
  have h317040082 : Residue 1601 202906103401 317040082 152365918436 := h158520041.sq (t:=43381574285) rfl
  have h634080165 : Residue 1601 202906103401 634080165 138117097300 := h317040082.bit (t:=183177399355996) rfl
  have h1268160330 : Residue 1601 202906103401 1268160330 201986247178 := h634080165.sq (t:=94015568022) rfl
  have h2536320661 : Residue 1601 202906103401 2536320661 48820895037 := h1268160330.bit (t:=321913968223247) rfl
  have h5072641323 : Residue 1601 202906103401 5072641323 2664617505 := h2536320661.bit (t:=18806487746664) rfl
  have h10145282647 : Residue 1601 202906103401 10145282647 192854622539 := h5072641323.bit (t:=56022950086) rfl
  have h20290565295 : Residue 1601 202906103401 20290565295 82401931351 := h10145282647.bit (t:=293465009690770) rfl
  have h40581130590 : Residue 1601 202906103401 40581130590 148498588808 := h20290565295.sq (t:=33464140193) rfl
  have f5 : Tests 1601 202906103401 202905652950 5 := Tests.leaf five_prime.arith (t:=40581130590) rfl
    (h40581130590.miss (by decide) (by decide) (by decide))
  have h6 : Residue 1601 202906103401 6 168187699020 := h3.sq (t:=82995181) rfl
  have h13 : Residue 1601 202906103401 13 23003665435 := h6.bit (t:=223195111953965) rfl
  have h26 : Residue 1601 202906103401 26 79273638945 := h13.sq (t:=2607948280) rfl
  have h53 : Residue 1601 202906103401 53 200990605347 := h26.bit (t:=49585398722478) rfl
  have h107 : Residue 1601 202906103401 107 53072125696 := h53.bit (t:=318748197514913) rfl
  have h215 : Residue 1601 202906103401 215 182622585537 := h107.bit (t:=22224356075879) rfl
  have h431 : Residue 1601 202906103401 431 149578673784 := h215.bit (t:=263151103445985) rfl
  have h863 : Residue 1601 202906103401 863 29198386778 := h431.bit (t:=176536933196278) rfl
  have h1727 : Residue 1601 202906103401 1727 138251053869 := h863.bit (t:=6726883950815) rfl
  have h3455 : Residue 1601 202906103401 3455 36857445172 := h1727.bit (t:=150811035618989) rfl
  have h6910 : Residue 1601 202906103401 6910 101432926540 := h3455.sq (t:=6695073444) rfl
  have h13821 : Residue 1601 202906103401 13821 84064544545 := h6910.bit (t:=81180950700055) rfl
  have h27643 : Residue 1601 202906103401 27643 82679702164 := h13821.bit (t:=55759895327461) rfl
  have h55287 : Residue 1601 202906103401 55287 156875614549 := h27643.bit (t:=53937899302147) rfl
  have h110574 : Residue 1601 202906103401 110574 167566654567 := h55287.sq (t:=121287423234) rfl
  have h221149 : Residue 1601 202906103401 221149 128711779854 := h110574.bit (t:=221549829141035) rfl
  have h442299 : Residue 1601 202906103401 442299 5244745023 := h221149.bit (t:=130717222965693) rfl
  have h884598 : Residue 1601 202906103401 884598 144566864035 := h442299.sq (t:=135566894) rfl
  have h1769196 : Residue 1601 202906103401 1769196 192739757262 := h884598.sq (t:=103001229763) rfl
  have h3538393 : Residue 1601 202906103401 3538393 102789424696 := h1769196.bit (t:=293115535039148) rfl
  have h7076787 : Residue 1601 202906103401 7076787 98884998772 := h3538393.bit (t:=83366792369644) rfl
  have h14153575 : Residue 1601 202906103401 14153575 43030239265 := h7076787.bit (t:=77153751178519) rfl
  have h28307150 : Residue 1601 202906103401 28307150 46736251502 := h14153575.sq (t:=9125410523) rfl
  have h56614300 : Residue 1601 202906103401 56614300 186656866697 := h28307150.sq (t:=10764965507) rfl
  have h113228600 : Residue 1601 202906103401 113228600 68089547223 := h56614300.sq (t:=171708910186) rfl
  have h226457201 : Residue 1601 202906103401 226457201 83411940304 := h113228600.bit (t:=36581129732825) rfl
  have h452914403 : Residue 1601 202906103401 452914403 131974992908 := h226457201.bit (t:=54897512797908) rfl
  have h905828807 : Residue 1601 202906103401 905828807 179785234705 := h452914403.bit (t:=137429357403559) rfl
  have h1811657615 : Residue 1601 202906103401 1811657615 178988566780 := h905828807.bit (t:=255037629977245) rfl
  have h3623315231 : Residue 1601 202906103401 3623315231 172180641344 := h1811657615.bit (t:=252782382136656) rfl
  have h7246630462 : Residue 1601 202906103401 7246630462 170355601977 := h3623315231.sq (t:=146107843759) rfl
  have h14493260925 : Residue 1601 202906103401 14493260925 103708491386 := h7246630462.bit (t:=228986068197343) rfl
  have h28986521850 : Residue 1601 202906103401 28986521850 135267295711 := h14493260925.sq (t:=53007036285) rfl
  have f7 : Tests 1601 202906103401 202905652950 7 := Tests.leaf prime_7.arith (t:=28986521850) rfl
    (h28986521850.miss (by decide) (by decide) (by decide))
  have h8 : Residue 1601 202906103401 8 107095723598 := h4.sq (t:=29223491963) rfl
  have h17 : Residue 1601 202906103401 17 132163281821 := h8.bit (t:=90498312307983) rfl
  have h34 : Residue 1601 202906103401 34 41977851907 := h17.sq (t:=86084808534) rfl
  have h68 : Residue 1601 202906103401 68 158512087814 := h34.sq (t:=8684509835) rfl
  have h137 : Residue 1601 202906103401 137 64096612095 := h68.bit (t:=198253559556701) rfl
  have h274 : Residue 1601 202906103401 274 21504275918 := h137.sq (t:=20247669307) rfl
  have h549 : Residue 1601 202906103401 549 72800744717 := h274.bit (t:=3648764792607) rfl
  have h1099 : Residue 1601 202906103401 1099 93868489402 := h549.bit (t:=41818443587287) rfl
  have h2198 : Residue 1601 202906103401 2198 77836802050 := h1099.sq (t:=43425471954) rfl
  have h4397 : Residue 1601 202906103401 4397 18389650999 := h2198.bit (t:=47804214908101) rfl
  have h8795 : Residue 1601 202906103401 8795 170359339850 := h4397.bit (t:=2668352466351) rfl
  have h17591 : Residue 1601 202906103401 17591 18535527856 := h8795.bit (t:=228996116945044) rfl
  have h35182 : Residue 1601 202906103401 35182 52407756414 := h17591.sq (t:=1693225522) rfl
  have h70365 : Residue 1601 202906103401 70365 112534693789 := h35182.bit (t:=21671419395407) rfl
  have h140731 : Residue 1601 202906103401 140731 39405159921 := h70365.bit (t:=99923833770200) rfl
  have h281463 : Residue 1601 202906103401 281463 108349138126 := h140731.bit (t:=12251870842715) rfl
  have h562926 : Residue 1601 202906103401 562926 130643612943 := h281463.sq (t:=57856986733) rfl
  have h1125852 : Residue 1601 202906103401 1125852 127414032238 := h562926.sq (t:=84116511611) rfl
  have h2251705 : Residue 1601 202906103401 2251705 89005703819 := h1125852.bit (t:=128094576150225) rfl
  have h4503410 : Residue 1601 202906103401 4503410 164607419761 := h2251705.sq (t:=39042765000) rfl
  have h9006820 : Residue 1601 202906103401 9006820 156990106901 := h4503410.sq (t:=133537642220) rfl
  have h18013641 : Residue 1601 202906103401 18013641 103009268775 := h9006820.bit (t:=194464706068226) rfl
  have h36027282 : Residue 1601 202906103401 36027282 168927148674 := h18013641.sq (t:=52294678551) rfl
  have h72054564 : Residue 1601 202906103401 72054564 40158757358 := h36027282.sq (t:=140638359718) rfl
  have h144109128 : Residue 1601 202906103401 144109128 97048234962 := h72054564.sq (t:=7948138402) rfl
  have h288218257 : Residue 1601 202906103401 288218257 153907973586 := h144109128.bit (t:=74314148081058) rfl
  have h576436514 : Residue 1601 202906103401 576436514 166932632747 := h288218257.sq (t:=116742000049) rfl
  have h1152873028 : Residue 1601 202906103401 1152873028 74881086810 := h576436514.sq (t:=137336942599) rfl
  have h2305746056 : Residue 1601 202906103401 2305746056 122524745204 := h1152873028.sq (t:=27634344496) rfl
  have h4611492112 : Residue 1601 202906103401 4611492112 27433128831 := h2305746056.sq (t:=73986503785) rfl
  have h9222984225 : Residue 1601 202906103401 9222984225 97683299165 := h4611492112.bit (t:=5938091798596) rfl
  have h18445968450 : Residue 1601 202906103401 18445968450 143201752821 := h9222984225.sq (t:=47026810804) rfl
  have f11 : Tests 1601 202906103401 202905652950 11 := Tests.leaf prime_11.arith (t:=18445968450) rfl
    (h18445968450.miss (by decide) (by decide) (by decide))
  have h14 : Residue 1601 202906103401 14 102863645854 := h7.sq (t:=722390595) rfl
  have h29 : Residue 1601 202906103401 29 192916288606 := h14.bit (t:=83487229152310) rfl
  have h58 : Residue 1601 202906103401 58 182381281650 := h29.sq (t:=183418309186) rfl
  have h116 : Residue 1601 202906103401 116 170117881539 := h58.sq (t:=163932633561) rfl
  have h232 : Residue 1601 202906103401 232 180159107141 := h116.sq (t:=142628009380) rfl
  have h465 : Residue 1601 202906103401 465 148911314298 := h232.bit (t:=256099460046983) rfl
  have h930 : Residue 1601 202906103401 930 68100629724 := h465.sq (t:=109284931080) rfl
  have h1860 : Residue 1601 202906103401 1860 84810458319 := h930.sq (t:=22856364057) rfl
  have h3721 : Residue 1601 202906103401 3721 137043564930 := h1860.bit (t:=56753812553031) rfl
  have h7442 : Residue 1601 202906103401 7442 115547336713 := h3721.sq (t:=92559752387) rfl
  have h14885 : Residue 1601 202906103401 14885 96206529136 := h7442.bit (t:=105345527133433) rfl
  have h29770 : Residue 1601 202906103401 29770 63213345208 := h14885.sq (t:=45615662088) rfl
  have h59540 : Residue 1601 202906103401 59540 147082225629 := h29770.sq (t:=19693478635) rfl
  have h119080 : Residue 1601 202906103401 119080 101070404873 := h59540.sq (t:=106616709568) rfl
  have h238161 : Residue 1601 202906103401 238161 162843376274 := h119080.bit (t:=80601705609255) rfl
  have h476322 : Residue 1601 202906103401 476322 146963926489 := h238161.sq (t:=130690820787) rfl
  have h952644 : Residue 1601 202906103401 952644 72639697734 := h476322.sq (t:=106445273587) rfl
  have h1905288 : Residue 1601 202906103401 1905288 118944142813 := h952644.sq (t:=26004765743) rfl
  have h3810577 : Residue 1601 202906103401 3810577 198108675682 := h1905288.bit (t:=111630364511887) rfl
  have h7621155 : Residue 1601 202906103401 7621155 177937714669 := h3810577.bit (t:=309672906841855) rfl
  have h15242311 : Residue 1601 202906103401 15242311 92071962083 := h7621155.bit (t:=249822895729878) rfl
  have h30484623 : Residue 1601 202906103401 30484623 187021707156 := h15242311.bit (t:=66888432341933) rfl
  have h60969246 : Residue 1601 202906103401 60969246 129871498525 := h30484623.sq (t:=172380812411) rfl
  have h121938493 : Residue 1601 202906103401 121938493 153046949221 := h60969246.bit (t:=133083411292804) rfl
  have h243876986 : Residue 1601 202906103401 243876986 76182294381 := h121938493.sq (t:=115439448460) rfl
  have h487753973 : Residue 1601 202906103401 487753973 149852832009 := h243876986.bit (t:=45793550561952) rfl
  have h975507946 : Residue 1601 202906103401 975507946 58269221196 := h487753973.sq (t:=110671245885) rfl
  have h1951015893 : Residue 1601 202906103401 1951015893 32141481799 := h975507946.bit (t:=26790119336417) rfl
  have h3902031787 : Residue 1601 202906103401 3902031787 39688636524 := h1951015893.bit (t:=8151321279677) rfl
  have h7804063575 : Residue 1601 202906103401 7804063575 103167994944 := h3902031787.bit (t:=12428782260432) rfl
  have h15608127150 : Residue 1601 202906103401 15608127150 51522050704 := h7804063575.sq (t:=52455963632) rfl
  have f13 : Tests 1601 202906103401 202905652950 13 := Tests.leaf prime_13.arith (t:=15608127150) rfl
    (h15608127150.miss (by decide) (by decide) (by decide))
  have h27 : Residue 1601 202906103401 27 100781325320 := h13.bit (t:=4175325196905) rfl
  have h54 : Residue 1601 202906103401 54 179785269962 := h27.sq (t:=50057023238) rfl
  have h109 : Residue 1601 202906103401 109 186752980466 := h54.bit (t:=255037730006178) rfl
  have h219 : Residue 1601 202906103401 219 85667912905 := h109.bit (t:=275189148480451) rfl
  have h439 : Residue 1601 202906103401 439 117850129069 := h219.bit (t:=57907203759556) rfl
  have h879 : Residue 1601 202906103401 879 95494549745 := h439.bit (t:=109586320740216) rfl
  have h1759 : Residue 1601 202906103401 1759 144603143867 := h879.bit (t:=71953743203958) rfl
  have h3519 : Residue 1601 202906103401 3519 126536462360 := h1759.bit (t:=164987746815129) rfl
  have h7038 : Residue 1601 202906103401 7038 198332629914 := h3519.sq (t:=78910767286) rfl
  have h14076 : Residue 1601 202906103401 14076 64073046155 := h7038.sq (t:=193862241841) rfl
  have h28153 : Residue 1601 202906103401 28153 56612206104 := h14076.bit (t:=32392686246521) rfl
  have h56306 : Residue 1601 202906103401 56306 182487793796 := h28153.sq (t:=15795197020) rfl
  have h112612 : Residue 1601 202906103401 112612 145414911171 := h56306.sq (t:=164124165445) rfl
  have h225225 : Residue 1601 202906103401 225225 72797386109 := h112612.bit (t:=166845349421932) rfl
  have h450450 : Residue 1601 202906103401 450450 57311331182 := h225225.sq (t:=26117792099) rfl
  have f450451 : Tests 1601 202906103401 202905652950 450451 := Tests.leaf prime_450451.arith (t:=450450) rfl
    (h450450.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h202905652950 (((f2.pair f3).pair (f3.pair f5)).pair ((f5.pair f7).pair (f11.pair (f13.pair f450451))))

theorem hit_324852671545001 : Preimage 720719999 324852671545001 :=
  ray_pin (a:=450450) (b:=1600) (k:=1600) prime_450451 prime_1601 (by decide) rfl rfl
    ord_1601_202906103401_202905652950 ord_450451_1601_1600 rfl rfl (by decide)

theorem ord_1093_660001_660000 : Order 1093 660001 660000 := by
  have h0 := Residue.one 1093 660001
  have h1 : Residue 1093 660001 1 1093 := h0.bit (t:=0) rfl
  have h2 : Residue 1093 660001 2 534648 := h1.sq (t:=1) rfl
  have h5 : Residue 1093 660001 5 165376 := h2.bit (t:=473381696) rfl
  have h10 : Residue 1093 660001 10 99938 := h5.sq (t:=41438) rfl
  have h20 : Residue 1093 660001 20 468712 := h10.sq (t:=15132) rfl
  have h40 : Residue 1093 660001 40 366080 := h20.sq (t:=332864) rfl
  have h80 : Residue 1093 660001 80 43348 := h40.sq (t:=203052) rfl
  have h161 : Residue 1093 660001 161 318858 := h80.bit (t:=3111814) rfl
  have h322 : Residue 1093 660001 322 570119 := h161.sq (t:=154045) rfl
  have h644 : Residue 1093 660001 644 361684 := h322.sq (t:=492477) rfl
  have h1289 : Residue 1093 660001 1289 12845 := h644.bit (t:=216637763) rfl
  have h2578 : Residue 1093 660001 2578 653776 := h1289.sq (t:=249) rfl
  have h5156 : Residue 1093 660001 5156 470567 := h2578.sq (t:=647609) rfl
  have h10312 : Residue 1093 660001 10312 325985 := h5156.sq (t:=335504) rfl
  have h20625 : Residue 1093 660001 20625 282891 := h10312.bit (t:=175983034) rfl
  have h41250 : Residue 1093 660001 41250 216628 := h20625.sq (t:=121253) rfl
  have h82500 : Residue 1093 660001 82500 299282 := h41250.sq (t:=71102) rfl
  have h165000 : Residue 1093 660001 165000 319813 := h82500.sq (t:=135711) rfl
  have h330000 : Residue 1093 660001 330000 660000 := h165000.sq (t:=154969) rfl
  have h660000 : Residue 1093 660001 660000 1 := h330000.sq (t:=659999) rfl
  have f2 : Tests 1093 660001 660000 2 := Tests.leaf primeTwo.arith (t:=330000) rfl
    (h330000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 1093 660001 3 269379 := h1.bit (t:=1978) rfl
  have h6 : Residue 1093 660001 6 575695 := h3.sq (t:=109946) rfl
  have h13 : Residue 1093 660001 13 417713 := h6.bit (t:=548858612) rfl
  have h26 : Residue 1093 660001 26 346000 := h13.sq (t:=264369) rfl
  have h53 : Residue 1093 660001 53 83349 := h26.bit (t:=198256651) rfl
  have h107 : Residue 1093 660001 107 5765 := h53.bit (t:=11504728) rfl
  have h214 : Residue 1093 660001 214 235175 := h107.sq (t:=50) rfl
  have h429 : Residue 1093 660001 429 591056 := h214.bit (t:=91592069) rfl
  have h859 : Residue 1093 660001 859 84397 := h429.bit (t:=578539251) rfl
  have h1718 : Residue 1093 660001 1718 122817 := h859.sq (t:=10792) rfl
  have h3437 : Residue 1093 660001 3437 649472 := h1718.bit (t:=24980005) rfl
  have h6875 : Residue 1093 660001 6875 222623 := h3437.bit (t:=698548289) rfl
  have h13750 : Residue 1093 660001 13750 205037 := h6875.sq (t:=75092) rfl
  have h27500 : Residue 1093 660001 27500 87672 := h13750.sq (t:=63697) rfl
  have h55000 : Residue 1093 660001 55000 7938 := h27500.sq (t:=11646) rfl
  have h110000 : Residue 1093 660001 110000 311749 := h55000.sq (t:=95) rfl
  have h220000 : Residue 1093 660001 220000 311748 := h110000.sq (t:=147253) rfl
  have f3 : Tests 1093 660001 660000 3 := Tests.leaf primeThree.arith (t:=220000) rfl
    (h220000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 1093 660001 4 70801 := h2.sq (t:=433103) rfl
  have h8 : Residue 1093 660001 8 74006 := h4.sq (t:=7595) rfl
  have h16 : Residue 1093 660001 16 199738 := h8.sq (t:=8298) rfl
  have h32 : Residue 1093 660001 32 188197 := h16.sq (t:=60447) rfl
  have h64 : Residue 1093 660001 64 477146 := h32.sq (t:=53663) rfl
  have h128 : Residue 1093 660001 128 300365 := h64.sq (t:=344951) rfl
  have h257 : Residue 1093 660001 257 46799 := h128.bit (t:=149408126) rfl
  have h515 : Residue 1093 660001 515 449284 := h257.bit (t:=3627009) rfl
  have h1031 : Residue 1093 660001 1031 507559 := h515.bit (t:=334285449) rfl
  have h2062 : Residue 1093 660001 2062 588155 := h1031.sq (t:=390326) rfl
  have h4125 : Residue 1093 660001 4125 465269 := h2062.bit (t:=572874056) rfl
  have h8250 : Residue 1093 660001 8250 194369 := h4125.sq (t:=327992) rfl
  have h16500 : Residue 1093 660001 16500 190920 := h8250.sq (t:=57241) rfl
  have h33000 : Residue 1093 660001 33000 571173 := h16500.sq (t:=55227) rfl
  have h66000 : Residue 1093 660001 66000 101629 := h33000.sq (t:=494300) rfl
  have h132000 : Residue 1093 660001 132000 97992 := h66000.sq (t:=15649) rfl
  have f5 : Tests 1093 660001 660000 5 := Tests.leaf five_prime.arith (t:=132000) rfl
    (h132000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 1093 660001 7 253682 := h3.bit (t:=120171931) rfl
  have h14 : Residue 1093 660001 14 499618 := h7.sq (t:=97506) rfl
  have h29 : Residue 1093 660001 29 452781 := h14.bit (t:=413382151) rfl
  have h58 : Residue 1093 660001 58 463340 := h29.sq (t:=310621) rfl
  have h117 : Residue 1093 660001 117 621698 := h58.bit (t:=355529102) rfl
  have h234 : Residue 1093 660001 234 597587 := h117.sq (t:=585617) rfl
  have h468 : Residue 1093 660001 468 181494 := h234.sq (t:=541075) rfl
  have h937 : Residue 1093 660001 937 4675 := h468.bit (t:=54550673) rfl
  have h1875 : Residue 1093 660001 1875 121931 := h937.bit (t:=36194) rfl
  have h3750 : Residue 1093 660001 3750 646236 := h1875.sq (t:=22525) rfl
  have h7500 : Residue 1093 660001 7500 54938 := h3750.sq (t:=632758) rfl
  have h15000 : Residue 1093 660001 15000 659272 := h7500.sq (t:=4572) rfl
  have h30000 : Residue 1093 660001 30000 531441 := h15000.sq (t:=658543) rfl
  have h60000 : Residue 1093 660001 60000 588559 := h30000.sq (t:=427922) rfl
  have f11 : Tests 1093 660001 660000 11 := Tests.leaf prime_11.arith (t:=60000) rfl
    (h60000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h660000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f5.pair f5)).pair (f5.pair (f5.pair f11))))

theorem prime_660001 : Prime 660001 := lucas (a:=1093) (k:=660000) (by decide) rfl ord_1093_660001_660000

theorem ord_660001_1093_1092 : Order 660001 1093 1092 := by
  have h0 := Residue.one 660001 1093
  have h1 : Residue 660001 1093 1 922 := h0.bit (t:=603) rfl
  have h2 : Residue 660001 1093 2 823 := h1.sq (t:=777) rfl
  have h4 : Residue 660001 1093 4 762 := h2.sq (t:=619) rfl
  have h8 : Residue 660001 1093 8 261 := h4.sq (t:=531) rfl
  have h17 : Residue 660001 1093 17 503 := h8.bit (t:=41134426) rfl
  have h34 : Residue 660001 1093 34 526 := h17.sq (t:=231) rfl
  have h68 : Residue 660001 1093 68 147 := h34.sq (t:=253) rfl
  have h136 : Residue 660001 1093 136 842 := h68.sq (t:=19) rfl
  have h273 : Residue 660001 1093 273 530 := h136.bit (t:=428103338) rfl
  have h546 : Residue 660001 1093 546 1092 := h273.sq (t:=256) rfl
  have h1092 : Residue 660001 1093 1092 1 := h546.sq (t:=1091) rfl
  have f2 : Tests 660001 1093 1092 2 := Tests.leaf primeTwo.arith (t:=546) rfl
    (h546.miss (by decide) (by decide) (by decide))
  have h5 : Residue 660001 1093 5 858 := h2.bit (t:=409000747) rfl
  have h11 : Residue 660001 1093 11 45 := h5.bit (t:=444527883) rfl
  have h22 : Residue 660001 1093 22 932 := h11.sq (t:=1) rfl
  have h45 : Residue 660001 1093 45 717 := h22.bit (t:=524512999) rfl
  have h91 : Residue 660001 1093 91 771 := h45.bit (t:=310429326) rfl
  have h182 : Residue 660001 1093 182 942 := h91.sq (t:=543) rfl
  have h364 : Residue 660001 1093 364 941 := h182.sq (t:=811) rfl
  have f3 : Tests 660001 1093 1092 3 := Tests.leaf primeThree.arith (t:=364) rfl
    (h364.miss (by decide) (by decide) (by decide))
  have h9 : Residue 660001 1093 9 182 := h4.bit (t:=350618134) rfl
  have h19 : Residue 660001 1093 19 815 := h9.bit (t:=20001713) rfl
  have h39 : Residue 660001 1093 39 992 := h19.bit (t:=401087981) rfl
  have h78 : Residue 660001 1093 78 364 := h39.sq (t:=900) rfl
  have h156 : Residue 660001 1093 156 243 := h78.sq (t:=121) rfl
  have f7 : Tests 660001 1093 1092 7 := Tests.leaf prime_7.arith (t:=156) rfl
    (h156.miss (by decide) (by decide) (by decide))
  have h10 : Residue 660001 1093 10 575 := h5.sq (t:=673) rfl
  have h21 : Residue 660001 1093 21 736 := h10.bit (t:=199645773) rfl
  have h42 : Residue 660001 1093 42 661 := h21.sq (t:=495) rfl
  have h84 : Residue 660001 1093 84 814 := h42.sq (t:=399) rfl
  have f13 : Tests 660001 1093 1092 13 := Tests.leaf prime_13.arith (t:=84) rfl
    (h84.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1092 ((f2.pair f2).pair (f3.pair (f7.pair f13)))

theorem prime_1093 : Prime 1093 := lucas (a:=660001) (k:=1092) (by decide) rfl ord_660001_1093_1092

theorem ord_1093_435601320001_435600660000 : Order 1093 435601320001 435600660000 := by
  have h0 := Residue.one 1093 435601320001
  have h1 : Residue 1093 435601320001 1 1093 := h0.bit (t:=0) rfl
  have h3 : Residue 1093 435601320001 3 1305751357 := h1.bit (t:=0) rfl
  have h6 : Residue 1093 435601320001 6 350894067351 := h3.sq (t:=3914098) rfl
  have h12 : Residue 1093 435601320001 12 156096127376 := h6.sq (t:=282659029825) rfl
  have h25 : Residue 1093 435601320001 25 426536764534 := h12.bit (t:=61138563751434) rfl
  have h50 : Residue 1093 435601320001 50 418105481100 := h25.sq (t:=417660836056) rfl
  have h101 : Residue 1093 435601320001 101 52261911015 := h50.bit (t:=438634408418985) rfl
  have h202 : Residue 1093 435601320001 202 284071810349 := h101.sq (t:=6270199876) rfl
  have h405 : Residue 1093 435601320001 405 368775437641 := h202.bit (t:=202482387390852) rfl
  have h811 : Residue 1093 435601320001 811 344698572153 := h405.bit (t:=341236083682780) rfl
  have h1622 : Residue 1093 435601320001 1622 343560260090 := h811.sq (t:=272765715319) rfl
  have h3245 : Residue 1093 435601320001 3245 380589105219 := h1622.bit (t:=296167105228081) rfl
  have h6490 : Residue 1093 435601320001 6490 348630119250 := h3245.sq (t:=332524398711) rfl
  have h12981 : Residue 1093 435601320001 12981 101244561699 := h6490.bit (t:=304972572930801) rfl
  have h25963 : Residue 1093 435601320001 25963 196312526481 := h12981.bit (t:=25720202528412) rfl
  have h51927 : Residue 1093 435601320001 51927 66291249955 := h25963.bit (t:=96700116983618) rfl
  have h103855 : Residue 1093 435601320001 103855 9311806747 := h51927.bit (t:=11026644946578) rfl
  have h207710 : Residue 1093 435601320001 207710 289270064429 := h103855.sq (t:=199057580) rfl
  have h415421 : Residue 1093 435601320001 415421 370897339816 := h207710.bit (t:=209960674592997) rfl
  have h830842 : Residue 1093 435601320001 830842 372931980642 := h415421.sq (t:=315804453214) rfl
  have h1661684 : Residue 1093 435601320001 1661684 115950222593 := h830842.sq (t:=319278789571) rfl
  have h3323369 : Residue 1093 435601320001 3323369 332504236781 := h1661684.bit (t:=33734489951576) rfl
  have h6646738 : Residue 1093 435601320001 6646738 433535116226 := h3323369.sq (t:=253807925735) rfl
  have h13293477 : Residue 1093 435601320001 13293477 393857207567 := h6646738.bit (t:=471606233474501) rfl
  have h26586954 : Residue 1093 435601320001 26586954 269287184094 := h13293477.sq (t:=356113475395) rfl
  have h53173908 : Residue 1093 435601320001 53173908 405867663028 := h26586954.sq (t:=166472377808) rfl
  have h106347817 : Residue 1093 435601320001 106347817 25061883816 := h53173908.bit (t:=413332806157096) rfl
  have h212695634 : Residue 1093 435601320001 212695634 422475171579 := h106347817.sq (t:=1441910277) rfl
  have h425391269 : Residue 1093 435601320001 425391269 361437834214 := h212695634.bit (t:=447850802578199) rfl
  have h850782539 : Residue 1093 435601320001 850782539 306361926628 := h425391269.bit (t:=327791884664400) rfl
  have h1701565078 : Residue 1093 435601320001 1701565078 39986312958 := h850782539.sq (t:=215466817426) rfl
  have h3403130156 : Residue 1093 435601320001 3403130156 134385459565 := h1701565078.sq (t:=3670570199) rfl
  have h6806260312 : Residue 1093 435601320001 6806260312 412086478388 := h3403130156.sq (t:=41458670837) rfl
  have h13612520625 : Residue 1093 435601320001 13612520625 119519203980 := h6806260312.bit (t:=426096241804612) rfl
  have h27225041250 : Residue 1093 435601320001 27225041250 292125899242 := h13612520625.sq (t:=32793381158) rfl
  have h54450082500 : Residue 1093 435601320001 54450082500 416945371016 := h27225041250.sq (t:=195907443548) rfl
  have h108900165000 : Residue 1093 435601320001 108900165000 206421572572 := h54450082500.sq (t:=399088419684) rfl
  have h217800330000 : Residue 1093 435601320001 217800330000 435601320000 := h108900165000.sq (t:=97818495184) rfl
  have h435600660000 : Residue 1093 435601320001 435600660000 1 := h217800330000.sq (t:=435601319999) rfl
  have f2 : Tests 1093 435601320001 435600660000 2 := Tests.leaf primeTwo.arith (t:=217800330000) rfl
    (h217800330000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 1093 435601320001 2 1194649 := h1.sq (t:=0) rfl
  have h4 : Residue 1093 435601320001 4 120382273198 := h2.sq (t:=3) rfl
  have h8 : Residue 1093 435601320001 8 414782322463 := h4.sq (t:=33268704741) rfl
  have h16 : Residue 1093 435601320001 16 412398524583 := h8.sq (t:=394958341786) rfl
  have h33 : Residue 1093 435601320001 33 87528451628 := h16.bit (t:=426741795879049) rfl
  have h67 : Residue 1093 435601320001 67 435089056812 := h33.bit (t:=19223367412900) rfl
  have h135 : Residue 1093 435601320001 135 188071983437 := h67.bit (t:=474993093871555) rfl
  have h270 : Residue 1093 435601320001 270 377708653353 := h135.sq (t:=81200559616) rfl
  have h540 : Residue 1093 435601320001 540 101729294216 := h270.sq (t:=327510088393) rfl
  have h1081 : Residue 1093 435601320001 1081 334270097207 := h540.bit (t:=25967075321801) rfl
  have h2163 : Residue 1093 435601320001 2163 265160874386 := h1081.bit (t:=280366441933571) rfl
  have h4327 : Residue 1093 435601320001 4327 209332205941 := h2163.bit (t:=176420829510687) rfl
  have h8654 : Residue 1093 435601320001 8654 384141465710 := h4327.sq (t:=100596509771) rfl
  have h17309 : Residue 1093 435601320001 17309 276229429463 := h8654.bit (t:=370265589611837) rfl
  have h34618 : Residue 1093 435601320001 34618 343928108219 := h17309.sq (t:=175166360150) rfl
  have h69236 : Residue 1093 435601320001 69236 74034395754 := h34618.sq (t:=271547716207) rfl
  have h138473 : Residue 1093 435601320001 138473 377407276115 := h69236.bit (t:=13753019131873) rfl
  have h276947 : Residue 1093 435601320001 276947 186665312706 := h138473.bit (t:=357397501702219) rfl
  have h553894 : Residue 1093 435601320001 553894 25695367679 := h276947.sq (t:=79990434757) rfl
  have h1107789 : Residue 1093 435601320001 1107789 422213836309 := h553894.bit (t:=1656687699504) rfl
  have h2215579 : Residue 1093 435601320001 2215579 94369124724 := h1107789.bit (t:=447296909620009) rfl
  have h4431159 : Residue 1093 435601320001 4431159 184615730631 := h2215579.bit (t:=22345538689737) rfl
  have h8862318 : Residue 1093 435601320001 8862318 47881247080 := h4431159.sq (t:=78243491081) rfl
  have h17724636 : Residue 1093 435601320001 17724636 193586505219 := h8862318.sq (t:=5263101181) rfl
  have h35449272 : Residue 1093 435601320001 35449272 357470009164 := h17724636.sq (t:=86032188797) rfl
  have h70898544 : Residue 1093 435601320001 70898544 73855475384 := h35449272.sq (t:=293352663512) rfl
  have h141797089 : Residue 1093 435601320001 141797089 394247692393 := h70898544.bit (t:=13686625077015) rfl
  have h283594179 : Residue 1093 435601320001 283594179 99507606556 := h141797089.bit (t:=390004209702201) rfl
  have h567188359 : Residue 1093 435601320001 567188359 291192737036 := h283594179.bit (t:=24845259404612) rfl
  have h1134376718 : Residue 1093 435601320001 1134376718 160697869773 := h567188359.sq (t:=194657835523) rfl
  have h2268753437 : Residue 1093 435601320001 2268753437 152423281473 := h1134376718.bit (t:=64796450219724) rfl
  have h4537506875 : Residue 1093 435601320001 4537506875 30197248376 := h2268753437.bit (t:=58295306385421) rfl
  have h9075013750 : Residue 1093 435601320001 9075013750 319747589502 := h4537506875.sq (t:=2093367874) rfl
  have h18150027500 : Residue 1093 435601320001 18150027500 213245090770 := h9075013750.sq (t:=234706637234) rfl
  have h36300055000 : Residue 1093 435601320001 36300055000 93403349458 := h18150027500.sq (t:=104392403442) rfl
  have h72600110000 : Residue 1093 435601320001 72600110000 84619699960 := h36300055000.sq (t:=20027913804) rfl
  have h145200220000 : Residue 1093 435601320001 145200220000 84619699959 := h72600110000.sq (t:=16438181641) rfl
  have f3 : Tests 1093 435601320001 435600660000 3 := Tests.leaf primeThree.arith (t:=145200220000) rfl
    (h145200220000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 1093 435601320001 5 26225965112 := h2.bit (t:=3581) rfl
  have h10 : Residue 1093 435601320001 10 133978322935 := h5.sq (t:=1578969609) rfl
  have h20 : Residue 1093 435601320001 20 14538970740 := h10.sq (t:=41207843485) rfl
  have h40 : Residue 1093 435601320001 40 301917163529 := h20.sq (t:=485264071) rfl
  have h81 : Residue 1093 435601320001 81 134646663302 := h40.bit (t:=228721283904911) rfl
  have h162 : Residue 1093 435601320001 162 342425710092 := h81.sq (t:=41619993112) rfl
  have h324 : Residue 1093 435601320001 324 145039941032 := h162.sq (t:=269180467432) rfl
  have h649 : Residue 1093 435601320001 649 431639936556 := h324.bit (t:=52784474694676) rfl
  have h1298 : Residue 1093 435601320001 1298 336420682977 := h649.sq (t:=427714578159) rfl
  have h2596 : Residue 1093 435601320001 2596 19093662361 := h1298.sq (t:=259822160168) rfl
  have h5192 : Residue 1093 435601320001 5192 233839124024 := h2596.sq (t:=836930297) rfl
  have h10385 : Residue 1093 435601320001 10385 137903816232 := h5192.bit (t:=137203542829336) rfl
  have h20771 : Residue 1093 435601320001 20771 421734827329 := h10385.bit (t:=47718144074303) rfl
  have h41542 : Residue 1093 435601320001 41542 86042007655 := h20771.sq (t:=408309746586) rfl
  have h83084 : Residue 1093 435601320001 83084 252607179725 := h41542.sq (t:=16995419300) rfl
  have h166168 : Residue 1093 435601320001 166168 336872387223 := h83084.sq (t:=146488048402) rfl
  have h332336 : Residue 1093 435601320001 332336 238848548786 := h166168.sq (t:=260520342943) rfl
  have h664673 : Residue 1093 435601320001 664673 18227401530 := h332336.bit (t:=143145001897498) rfl
  have h1329347 : Residue 1093 435601320001 1329347 121325098032 := h664673.bit (t:=833643745668) rfl
  have h2658695 : Residue 1093 435601320001 2658695 327053111845 := h1329347.bit (t:=36934504463387) rfl
  have h5317390 : Residue 1093 435601320001 5317390 206247854118 := h2658695.sq (t:=245554209907) rfl
  have h10634781 : Residue 1093 435601320001 10634781 153011780403 := h5317390.bit (t:=106735736750529) rfl
  have h21269563 : Residue 1093 435601320001 21269563 425690676184 := h10634781.bit (t:=58746326116853) rfl
  have h42539126 : Residue 1093 435601320001 42539126 287545326103 := h21269563.sq (t:=416005515753) rfl
  have h85078253 : Residue 1093 435601320001 85078253 69597710769 := h42539126.bit (t:=207464407632868) rfl
  have h170156507 : Residue 1093 435601320001 170156507 7996768834 := h85078253.bit (t:=12154046248739) rfl
  have h340313015 : Residue 1093 435601320001 340313015 311088880989 := h170156507.bit (t:=160457513719) rfl
  have h680626031 : Residue 1093 435601320001 680626031 277090220355 := h340313015.bit (t:=242828665025898) rfl
  have h1361252062 : Residue 1093 435601320001 1361252062 211320512028 := h680626031.sq (t:=176259773997) rfl
  have h2722504125 : Residue 1093 435601320001 2722504125 47423517122 := h1361252062.bit (t:=112050625035790) rfl
  have h5445008250 : Residue 1093 435601320001 5445008250 140976407969 := h2722504125.sq (t:=5162954915) rfl
  have h10890016500 : Residue 1093 435601320001 10890016500 282633739152 := h5445008250.sq (t:=45625085809) rfl
  have h21780033000 : Residue 1093 435601320001 21780033000 167875785529 := h10890016500.sq (t:=183382893575) rfl
  have h43560066000 : Residue 1093 435601320001 43560066000 167132154859 := h21780033000.sq (t:=64697414982) rfl
  have h87120132000 : Residue 1093 435601320001 87120132000 132662278995 := h43560066000.sq (t:=64125510886) rfl
  have f5 : Tests 1093 435601320001 435600660000 5 := Tests.leaf five_prime.arith (t:=87120132000) rfl
    (h87120132000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 1093 435601320001 9 331705651019 := h4.bit (t:=36362694282953) rfl
  have h18 : Residue 1093 435601320001 18 293654945353 := h9.sq (t:=252590233008) rfl
  have h36 : Residue 1093 435601320001 36 402429445349 := h18.sq (t:=197963649260) rfl
  have h73 : Residue 1093 435601320001 73 177273525892 := h36.bit (t:=406359554012601) rfl
  have h147 : Residue 1093 435601320001 147 317650329290 := h73.bit (t:=78853094291462) rfl
  have h295 : Residue 1093 435601320001 295 246127699158 := h147.bit (t:=253180116042142) rfl
  have h590 : Residue 1093 435601320001 590 179130519908 := h295.sq (t:=139069469056) rfl
  have h1180 : Residue 1093 435601320001 1180 132433309458 := h590.sq (t:=73663099006) rfl
  have h2360 : Residue 1093 435601320001 2360 324254852950 := h1180.sq (t:=40262920814) rfl
  have h4720 : Residue 1093 435601320001 4720 94788189193 := h2360.sq (t:=241370273307) rfl
  have h9441 : Residue 1093 435601320001 9441 254340787523 := h4720.bit (t:=22544438767634) rfl
  have h18882 : Residue 1093 435601320001 18882 60871673669 := h9441.sq (t:=148505601860) rfl
  have h37765 : Residue 1093 435601320001 37765 291480451598 := h18882.bit (t:=9297398814575) rfl
  have h75531 : Residue 1093 435601320001 75531 53401567035 := h37765.bit (t:=213181661282137) rfl
  have h151062 : Residue 1093 435601320001 151062 92372885862 := h75531.sq (t:=6546645363) rfl
  have h302124 : Residue 1093 435601320001 302124 62934523683 := h151062.sq (t:=19588439361) rfl
  have h604248 : Residue 1093 435601320001 604248 409696671384 := h302124.sq (t:=9092613105) rfl
  have h1208497 : Residue 1093 435601320001 1208497 389657478704 := h604248.bit (t:=421168464914704) rfl
  have h2416995 : Residue 1093 435601320001 2416995 14317225746 := h1208497.bit (t:=380975464274542) rfl
  have h4833991 : Residue 1093 435601320001 4833991 31961763499 := h2416995.bit (t:=514338128489) rfl
  have h9667983 : Residue 1093 435601320001 9667983 340152968485 := h4833991.bit (t:=2563258711608) rfl
  have h19335966 : Residue 1093 435601320001 19335966 269664749074 := h9667983.sq (t:=265619126151) rfl
  have h38671933 : Residue 1093 435601320001 38671933 112554074372 := h19335966.bit (t:=182464899426896) rfl
  have h77343867 : Residue 1093 435601320001 77343867 332665123519 := h38671933.bit (t:=31787283578193) rfl
  have h154687734 : Residue 1093 435601320001 154687734 180362061307 := h77343867.sq (t:=254053602054) rfl
  have h309375468 : Residue 1093 435601320001 309375468 380675684104 := h154687734.sq (t:=74679464145) rfl
  have h618750937 : Residue 1093 435601320001 618750937 225006876244 := h309375468.bit (t:=363614546161644) rfl
  have h1237501875 : Residue 1093 435601320001 1237501875 190465190514 := h618750937.bit (t:=127034755386334) rfl
  have h2475003750 : Residue 1093 435601320001 2475003750 345474209680 := h1237501875.sq (t:=83280254516) rfl
  have h4950007500 : Residue 1093 435601320001 4950007500 14038936209 := h2475003750.sq (t:=273994646191) rfl
  have h9900015000 : Residue 1093 435601320001 9900015000 74862592699 := h4950007500.sq (t:=452458982) rfl
  have h19800030000 : Residue 1093 435601320001 19800030000 186270633668 := h9900015000.sq (t:=12865910933) rfl
  have h39600060000 : Residue 1093 435601320001 39600060000 7676400189 := h19800030000.sq (t:=79652534035) rfl
  have f11 : Tests 1093 435601320001 435600660000 11 := Tests.leaf prime_11.arith (t:=39600060000) rfl
    (h39600060000.miss (by decide) (by decide) (by decide))
  have h80 : Residue 1093 435601320001 80 419384478778 := h40.sq (t:=209260095063) rfl
  have h161 : Residue 1093 435601320001 161 207154172727 := h80.bit (t:=441322105626685) rfl
  have h322 : Residue 1093 435601320001 322 180826324097 := h161.sq (t:=98514052432) rfl
  have h644 : Residue 1093 435601320001 644 241500007592 := h322.sq (t:=75064417817) rfl
  have h1289 : Residue 1093 435601320001 1289 193515606050 := h644.bit (t:=146340748595102) rfl
  have h2578 : Residue 1093 435601320001 2578 333490579063 := h1289.sq (t:=85969183437) rfl
  have h5156 : Residue 1093 435601320001 5156 194034164557 := h2578.sq (t:=255315953412) rfl
  have h10312 : Residue 1093 435601320001 10312 13824706931 := h5156.sq (t:=86430539318) rfl
  have h20625 : Residue 1093 435601320001 20625 425059406919 := h10312.bit (t:=479559878854) rfl
  have h41250 : Residue 1093 435601320001 41250 184180095688 := h20625.sq (t:=414772616873) rfl
  have h82500 : Residue 1093 435601320001 82500 150001366556 := h41250.sq (t:=77874666788) rfl
  have h165000 : Residue 1093 435601320001 165000 55525543942 := h82500.sq (t:=51653677194) rfl
  have h330000 : Residue 1093 435601320001 330000 32466769191 := h165000.sq (t:=7077770173) rfl
  have h660000 : Residue 1093 435601320001 660000 370667781618 := h330000.sq (t:=2419852863) rfl
  have f660001 : Tests 1093 435601320001 435600660000 660001 := Tests.leaf prime_660001.arith (t:=660000) rfl
    (h660000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h435600660000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f3))).pair ((f5.pair (f5.pair f5)).pair (f5.pair (f11.pair f660001))))

theorem hit_476112242761093 : Preimage 720719999 476112242761093 :=
  ray_pin (a:=660000) (b:=1092) (k:=1092) prime_660001 prime_1093 (by decide) rfl rfl
    ord_1093_435601320001_435600660000 ord_660001_1093_1092 rfl rfl (by decide)

theorem ord_751_960961_960960 : Order 751 960961 960960 := by
  have h0 := Residue.one 751 960961
  have h1 : Residue 751 960961 1 751 := h0.bit (t:=0) rfl
  have h3 : Residue 751 960961 3 741911 := h1.bit (t:=440) rfl
  have h7 : Residue 751 960961 7 595854 := h3.bit (t:=430167697) rfl
  have h14 : Residue 751 960961 14 533451 := h7.sq (t:=369465) rfl
  have h29 : Residue 751 960961 29 860622 := h14.bit (t:=222394089) rfl
  have h58 : Residue 751 960961 58 887485 := h29.sq (t:=770759) rfl
  have h117 : Residue 751 960961 117 129504 := h58.bit (t:=615539911) rfl
  have h234 : Residue 751 960961 234 594644 := h117.sq (t:=17452) rfl
  have h469 : Residue 751 960961 469 645471 := h234.bit (t:=276342865) rfl
  have h938 : Residue 751 960961 938 482603 := h469.sq (t:=433558) rfl
  have h1876 : Residue 751 960961 1876 420922 := h938.sq (t:=242367) rfl
  have h3753 : Residue 751 960961 3753 820909 := h1876.bit (t:=138464175) rfl
  have h7507 : Residue 751 960961 7507 16300 := h3753.bit (t:=526652571) rfl
  have h15015 : Residue 751 960961 15015 208921 := h7507.bit (t:=207639) rfl
  have h30030 : Residue 751 960961 30030 174660 := h15015.sq (t:=45421) rfl
  have h60060 : Residue 751 960961 60060 408655 := h30030.sq (t:=31745) rfl
  have h120120 : Residue 751 960961 120120 223562 := h60060.sq (t:=173783) rfl
  have h240240 : Residue 751 960961 240240 386234 := h120120.sq (t:=52010) rfl
  have h480480 : Residue 751 960961 480480 960960 := h240240.sq (t:=155236) rfl
  have h960960 : Residue 751 960961 960960 1 := h480480.sq (t:=960959) rfl
  have f2 : Tests 751 960961 960960 2 := Tests.leaf primeTwo.arith (t:=480480) rfl
    (h480480.miss (by decide) (by decide) (by decide))
  have h2 : Residue 751 960961 2 564001 := h1.sq (t:=0) rfl
  have h4 : Residue 751 960961 4 778742 := h2.sq (t:=331019) rfl
  have h9 : Residue 751 960961 9 736700 := h4.bit (t:=473937824) rfl
  have h19 : Residue 751 960961 19 354265 := h9.bit (t:=424146135) rfl
  have h39 : Residue 751 960961 39 502909 := h19.bit (t:=98082306) rfl
  have h78 : Residue 751 960961 78 214769 := h39.sq (t:=263192) rfl
  have h156 : Residue 751 960961 156 556322 := h78.sq (t:=47999) rfl
  have h312 : Residue 751 960961 312 341297 := h156.sq (t:=322067) rfl
  have h625 : Residue 751 960961 625 694065 := h312.bit (t:=91033054) rfl
  have h1251 : Residue 751 960961 1251 116230 := h625.bit (t:=376473545) rfl
  have h2502 : Residue 751 960961 2502 223162 := h1251.sq (t:=14058) rfl
  have h5005 : Residue 751 960961 5005 243640 := h2502.bit (t:=38920164) rfl
  have h10010 : Residue 751 960961 10010 927669 := h5005.sq (t:=61771) rfl
  have h20020 : Residue 751 960961 20020 369231 := h10010.sq (t:=895530) rfl
  have h40040 : Residue 751 960961 40040 955252 := h20020.sq (t:=141869) rfl
  have h80080 : Residue 751 960961 80080 880968 := h40040.sq (t:=949576) rfl
  have h160160 : Residue 751 960961 160160 801711 := h80080.sq (t:=807633) rfl
  have h320320 : Residue 751 960961 320320 801710 := h160160.sq (t:=668851) rfl
  have f3 : Tests 751 960961 960960 3 := Tests.leaf primeThree.arith (t:=320320) rfl
    (h320320.miss (by decide) (by decide) (by decide))
  have h5 : Residue 751 960961 5 570954 := h2.bit (t:=248595877) rfl
  have h11 : Residue 751 960961 11 180481 := h5.bit (t:=254763035) rfl
  have h23 : Residue 751 960961 23 663062 := h11.bit (t:=25456409) rfl
  have h46 : Residue 751 960961 46 26812 := h23.sq (t:=457512) rfl
  have h93 : Residue 751 960961 93 48090 := h46.bit (t:=561814) rfl
  have h187 : Residue 751 960961 187 93984 := h93.bit (t:=1807356) rfl
  have h375 : Residue 751 960961 375 938791 := h187.bit (t:=6903065) rfl
  have h750 : Residue 751 960961 750 457829 := h375.sq (t:=917132) rfl
  have h1501 : Residue 751 960961 1501 223295 := h750.bit (t:=163810136) rfl
  have h3003 : Residue 751 960961 3003 312966 := h1501.bit (t:=38966569) rfl
  have h6006 : Residue 751 960961 6006 806270 := h3003.sq (t:=101926) rfl
  have h12012 : Residue 751 960961 12012 415620 := h6006.sq (t:=676480) rfl
  have h24024 : Residue 751 960961 24024 517923 := h12012.sq (t:=179757) rfl
  have h48048 : Residue 751 960961 48048 619428 := h24024.sq (t:=279141) rfl
  have h96096 : Residue 751 960961 96096 461026 := h48048.sq (t:=399278) rfl
  have h192192 : Residue 751 960961 192192 579657 := h96096.sq (t:=221179) rfl
  have f5 : Tests 751 960961 960960 5 := Tests.leaf five_prime.arith (t:=192192) rfl
    (h192192.miss (by decide) (by decide) (by decide))
  have h8 : Residue 751 960961 8 639489 := h4.sq (t:=631075) rfl
  have h16 : Residue 751 960961 16 578922 := h8.sq (t:=425559) rfl
  have h33 : Residue 751 960961 33 428255 := h16.bit (t:=261923389) rfl
  have h67 : Residue 751 960961 67 202969 := h33.bit (t:=143330646) rfl
  have h134 : Residue 751 960961 134 16891 := h67.sq (t:=42870) rfl
  have h268 : Residue 751 960961 268 861425 := h134.sq (t:=296) rfl
  have h536 : Residue 751 960961 536 868347 := h268.sq (t:=772198) rfl
  have h1072 : Residue 751 960961 1072 776071 := h536.sq (t:=784658) rfl
  have h2145 : Residue 751 960961 2145 287101 := h1072.bit (t:=470692290) rfl
  have h4290 : Residue 751 960961 4290 554426 := h2145.sq (t:=85775) rfl
  have h8580 : Residue 751 960961 8580 789601 := h4290.sq (t:=319875) rfl
  have h17160 : Residue 751 960961 17160 164323 := h8580.sq (t:=648798) rfl
  have h34320 : Residue 751 960961 34320 5190 := h17160.sq (t:=28099) rfl
  have h68640 : Residue 751 960961 68640 29192 := h34320.sq (t:=28) rfl
  have h137280 : Residue 751 960961 137280 761418 := h68640.sq (t:=886) rfl
  have f7 : Tests 751 960961 960960 7 := Tests.leaf prime_7.arith (t:=137280) rfl
    (h137280.miss (by decide) (by decide) (by decide))
  have h10 : Residue 751 960961 10 709125 := h5.sq (t:=339231) rfl
  have h21 : Residue 751 960961 21 881223 := h10.bit (t:=392988432) rfl
  have h42 : Residue 751 960961 42 430668 := h21.sq (t:=808101) rfl
  have h85 : Residue 751 960961 85 752317 := h42.bit (t:=144950387) rfl
  have h170 : Residue 751 960961 170 785436 := h85.sq (t:=588973) rfl
  have h341 : Residue 751 960961 341 367474 := h170.bit (t:=482120702) rfl
  have h682 : Residue 751 960961 682 18073 := h341.sq (t:=140523) rfl
  have h1365 : Residue 751 960961 1365 959453 := h682.bit (t:=255266) rfl
  have h2730 : Residue 751 960961 2730 352142 := h1365.sq (t:=957947) rfl
  have h5460 : Residue 751 960961 5460 619763 := h2730.sq (t:=129041) rfl
  have h10920 : Residue 751 960961 10920 454859 := h5460.sq (t:=399710) rfl
  have h21840 : Residue 751 960961 21840 845620 := h10920.sq (t:=215301) rfl
  have h43680 : Residue 751 960961 43680 2197 := h21840.sq (t:=744123) rfl
  have h87360 : Residue 751 960961 87360 22004 := h43680.sq (t:=5) rfl
  have f11 : Tests 751 960961 960960 11 := Tests.leaf prime_11.arith (t:=87360) rfl
    (h87360.miss (by decide) (by decide) (by decide))
  have h18 : Residue 751 960961 18 141225 := h9.sq (t:=564775) rfl
  have h36 : Residue 751 960961 36 716031 := h18.sq (t:=20754) rfl
  have h72 : Residue 751 960961 72 792553 := h36.sq (t:=533528) rfl
  have h144 : Residue 751 960961 144 412471 := h72.sq (t:=653658) rfl
  have h288 : Residue 751 960961 288 907518 := h144.sq (t:=177043) rfl
  have h577 : Residue 751 960961 577 222328 := h288.bit (t:=643642436) rfl
  have h1155 : Residue 751 960961 1155 306901 := h577.bit (t:=38629803) rfl
  have h2310 : Residue 751 960961 2310 592347 := h1155.sq (t:=98014) rfl
  have h4620 : Residue 751 960961 4620 239440 := h2310.sq (t:=365129) rfl
  have h9240 : Residue 751 960961 9240 580340 := h4620.sq (t:=59660) rfl
  have h18480 : Residue 751 960961 18480 748164 := h9240.sq (t:=350476) rfl
  have h36960 : Residue 751 960961 36960 158967 := h18480.sq (t:=582489) rfl
  have h73920 : Residue 751 960961 73920 115672 := h36960.sq (t:=26297) rfl
  have f13 : Tests 751 960961 960960 13 := Tests.leaf prime_13.arith (t:=73920) rfl
    (h73920.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h960960 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f2.pair (f3.pair f5)).pair (f7.pair (f11.pair f13))))

theorem prime_960961 : Prime 960961 := lucas (a:=751) (k:=960960) (by decide) rfl ord_751_960961_960960

theorem ord_960961_751_750 : Order 960961 751 750 := by
  have h0 := Residue.one 960961 751
  have h1 : Residue 960961 751 1 432 := h0.bit (t:=1279) rfl
  have h2 : Residue 960961 751 2 376 := h1.sq (t:=248) rfl
  have h5 : Residue 960961 751 5 108 := h2.bit (t:=180901228) rfl
  have h11 : Residue 960961 751 11 389 := h5.bit (t:=14924965) rfl
  have h23 : Residue 960961 751 23 628 := h11.bit (t:=193626603) rfl
  have h46 : Residue 960961 751 46 109 := h23.sq (t:=525) rfl
  have h93 : Residue 960961 751 93 258 := h46.bit (t:=15202633) rfl
  have h187 : Residue 960961 751 187 609 := h93.bit (t:=85173645) rfl
  have h375 : Residue 960961 751 375 750 := h187.bit (t:=474570141) rfl
  have h750 : Residue 960961 751 750 1 := h375.sq (t:=749) rfl
  have f2 : Tests 960961 751 750 2 := Tests.leaf primeTwo.arith (t:=375) rfl
    (h375.miss (by decide) (by decide) (by decide))
  have h3 : Residue 960961 751 3 216 := h1.bit (t:=238799448) rfl
  have h7 : Residue 960961 751 7 54 := h3.bit (t:=59699862) rfl
  have h15 : Residue 960961 751 15 285 := h7.bit (t:=3731241) rfl
  have h31 : Residue 960961 751 31 227 := h15.bit (t:=103933498) rfl
  have h62 : Residue 960961 751 62 461 := h31.sq (t:=68) rfl
  have h125 : Residue 960961 751 125 73 := h62.bit (t:=271936608) rfl
  have h250 : Residue 960961 751 250 72 := h125.sq (t:=7) rfl
  have f3 : Tests 960961 751 750 3 := Tests.leaf primeThree.arith (t:=250) rfl
    (h250.miss (by decide) (by decide) (by decide))
  have h4 : Residue 960961 751 4 188 := h2.sq (t:=188) rfl
  have h9 : Residue 960961 751 9 27 := h4.bit (t:=45225307) rfl
  have h18 : Residue 960961 751 18 729 := h9.sq (t:=0) rfl
  have h37 : Residue 960961 751 37 310 := h18.bit (t:=680018741) rfl
  have h75 : Residue 960961 751 75 671 := h37.bit (t:=122967179) rfl
  have h150 : Residue 960961 751 150 392 := h75.sq (t:=599) rfl
  have f5 : Tests 960961 751 750 5 := Tests.leaf five_prime.arith (t:=150) rfl
    (h150.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h750 ((f2.pair f3).pair (f5.pair (f5.pair f5)))

theorem prime_751 : Prime 751 := lucas (a:=960961) (k:=750) (by decide) rfl ord_960961_751_750

theorem ord_751_923446043521_923445082560 : Order 751 923446043521 923445082560 := by
  have h0 := Residue.one 751 923446043521
  have h1 : Residue 751 923446043521 1 751 := h0.bit (t:=0) rfl
  have h3 : Residue 751 923446043521 3 423564751 := h1.bit (t:=0) rfl
  have h6 : Residue 751 923446043521 6 954432121 := h3.sq (t:=194280) rfl
  have h13 : Residue 751 923446043521 13 253281200365 := h6.bit (t:=740829906) rfl
  have h26 : Residue 751 923446043521 26 423888304033 := h13.sq (t:=69469534152) rfl
  have h53 : Residue 751 923446043521 53 41821083543 := h26.bit (t:=146127272906776) rfl
  have h107 : Residue 751 923446043521 107 905499940580 := h53.bit (t:=1422390927739) rfl
  have h215 : Residue 751 923446043521 215 528086217010 := h107.bit (t:=666814852102590) rfl
  have h430 : Residue 751 923446043521 430 646327735166 := h215.sq (t:=301993878854) rfl
  have h860 : Residue 751 923446043521 860 395719006158 := h430.sq (t:=452370275638) rfl
  have h1720 : Residue 751 923446043521 1720 124011925149 := h860.sq (t:=169575183015) rfl
  have h3440 : Residue 751 923446043521 3440 693826242065 := h1720.sq (t:=16653877816) rfl
  have h6880 : Residue 751 923446043521 6880 392084572387 := h3440.sq (t:=521302633278) rfl
  have h13760 : Residue 751 923446043521 13760 527410353284 := h6880.sq (t:=166474601285) rfl
  have h27520 : Residue 751 923446043521 27520 86993193028 := h13760.sq (t:=301221368268) rfl
  have h55041 : Residue 751 923446043521 55041 370925144746 := h27520.bit (t:=6154587569478) rfl
  have h110083 : Residue 751 923446043521 110083 624316581672 := h55041.bit (t:=111892495984564) rfl
  have h220166 : Residue 751 923446043521 220166 735997521879 := h110083.sq (t:=422083344105) rfl
  have h440332 : Residue 751 923446043521 440332 763618241054 := h220166.sq (t:=586598812147) rfl
  have h880665 : Residue 751 923446043521 880665 887243737682 := h440332.bit (t:=474221238418154) rfl
  have h1761331 : Residue 751 923446043521 1761331 602125221849 := h880665.bit (t:=640197977066275) rfl
  have h3522663 : Residue 751 923446043521 3522663 630665443167 := h1761331.bit (t:=294850623686304) rfl
  have h7045326 : Residue 751 923446043521 7045326 339230742683 := h3522663.sq (t:=430711576486) rfl
  have h14090653 : Residue 751 923446043521 14090653 45394830194 := h7045326.bit (t:=93587709524645) rfl
  have h28181307 : Residue 751 923446043521 28181307 191653630628 := h14090653.bit (t:=1675873385048) rfl
  have h56362614 : Residue 751 923446043521 56362614 730645312574 := h28181307.sq (t:=39776134610) rfl
  have h112725229 : Residue 751 923446043521 112725229 856946717398 := h56362614.bit (t:=434151811007718) rfl
  have h225450459 : Residue 751 923446043521 225450459 779521590198 := h112725229.bit (t:=597222348712486) rfl
  have h450900919 : Residue 751 923446043521 450900919 8484370537 := h225450459.bit (t:=494179480544627) rfl
  have h901801838 : Residue 751 923446043521 901801838 778543064126 := h450900919.sq (t:=77952083) rfl
  have h1803603676 : Residue 751 923446043521 1803603676 560533425 := h901801838.sq (t:=656377605331) rfl
  have h3607207353 : Residue 751 923446043521 3607207353 742907767046 := h1803603676.bit (t:=255523849) rfl
  have h7214414707 : Residue 751 923446043521 7214414707 663952923586 := h3607207353.bit (t:=448846879155930) rfl
  have h14428829415 : Residue 751 923446043521 14428829415 145472407023 := h7214414707.bit (t:=358511414241613) rfl
  have h28857658830 : Residue 751 923446043521 28857658830 448924637342 := h14428829415.sq (t:=22916575747) rfl
  have h57715317660 : Residue 751 923446043521 57715317660 563591542662 := h28857658830.sq (t:=218240504062) rfl
  have h115430635320 : Residue 751 923446043521 115430635320 98535242580 := h57715317660.sq (t:=343967499984) rfl
  have h230861270640 : Residue 751 923446043521 230861270640 734533028687 := h115430635320.sq (t:=10514089153) rfl
  have h461722541280 : Residue 751 923446043521 461722541280 923446043520 := h230861270640.sq (t:=584266697569) rfl
  have h923445082560 : Residue 751 923446043521 923445082560 1 := h461722541280.sq (t:=923446043519) rfl
  have f2 : Tests 751 923446043521 923445082560 2 := Tests.leaf primeTwo.arith (t:=461722541280) rfl
    (h461722541280.miss (by decide) (by decide) (by decide))
  have h2 : Residue 751 923446043521 2 564001 := h1.sq (t:=0) rfl
  have h4 : Residue 751 923446043521 4 318097128001 := h2.sq (t:=0) rfl
  have h8 : Residue 751 923446043521 8 855073346899 := h4.sq (t:=109574114862) rfl
  have h17 : Residue 751 923446043521 17 760295461952 := h8.bit (t:=594614028306119) rfl
  have h35 : Residue 751 923446043521 35 519039682952 := h17.bit (t:=470103201301112) rfl
  have h71 : Residue 751 923446043521 71 56467688078 := h35.bit (t:=219093522541106) rfl
  have h143 : Residue 751 923446043521 143 223860785466 := h71.bit (t:=2593154699458) rfl
  have h286 : Residue 751 923446043521 286 50817505510 := h143.sq (t:=54268088126) rfl
  have h573 : Residue 751 923446043521 573 731488834949 := h286.bit (t:=2100173131031) rfl
  have h1146 : Residue 751 923446043521 1146 808202172164 := h573.sq (t:=579433870997) rfl
  have h2293 : Residue 751 923446043521 2293 266564174047 := h1146.bit (t:=531212686989969) rfl
  have h4586 : Residue 751 923446043521 4586 402647932258 := h2293.sq (t:=76947060831) rfl
  have h9173 : Residue 751 923446043521 9173 584963850898 := h4586.bit (t:=131849764504746) rfl
  have h18347 : Residue 751 923446043521 18347 557242298204 := h9173.bit (t:=278282867367200) rfl
  have h36694 : Residue 751 923446043521 36694 354128425702 := h18347.sq (t:=336261096234) rfl
  have h73388 : Residue 751 923446043521 73388 875250033479 := h36694.sq (t:=135803215325) rfl
  have h146777 : Residue 751 923446043521 146777 495347939491 := h73388.bit (t:=623006652620700) rfl
  have h293555 : Residue 751 923446043521 293555 40042630407 := h146777.bit (t:=199548806064544) rfl
  have h587110 : Residue 751 923446043521 587110 632478902839 := h293555.sq (t:=1736335610) rfl
  have h1174221 : Residue 751 923446043521 1174221 181745208880 := h587110.bit (t:=325327292885871) rfl
  have h2348442 : Residue 751 923446043521 2348442 218390428866 := h1174221.sq (t:=35769627454) rfl
  have h4696884 : Residue 751 923446043521 4696884 380605631888 := h2348442.sq (t:=51648257908) rfl
  have h9393769 : Residue 751 923446043521 9393769 346901046303 := h4696884.bit (t:=117809098516321) rfl
  have h18787538 : Residue 751 923446043521 18787538 103478218735 := h9393769.sq (t:=130316586194) rfl
  have h37575076 : Residue 751 923446043521 37575076 406707143761 := h18787538.sq (t:=11595416784) rfl
  have h75150153 : Residue 751 923446043521 75150153 173568282273 := h37575076.bit (t:=134521596753838) rfl
  have h150300306 : Residue 751 923446043521 150300306 337735912301 := h75150153.sq (t:=32623398868) rfl
  have h300600612 : Residue 751 923446043521 300600612 796132317742 := h150300306.sq (t:=123521614779) rfl
  have h601201225 : Residue 751 923446043521 601201225 846755403095 := h300600612.bit (t:=515464688513189) rfl
  have h1202402451 : Residue 751 923446043521 1202402451 366351690579 := h601201225.bit (t:=583101777297676) rfl
  have h2404804902 : Residue 751 923446043521 2404804902 50480980090 := h1202402451.sq (t:=145339906031) rfl
  have h4809609805 : Residue 751 923446043521 4809609805 878292651693 := h2404804902.bit (t:=2072449555567) rfl
  have h9619219610 : Residue 751 923446043521 9619219610 544748577427 := h4809609805.sq (t:=835347108182) rfl
  have h19238439220 : Residue 751 923446043521 19238439220 496755704727 := h9619219610.sq (t:=321351761362) rfl
  have h38476878440 : Residue 751 923446043521 38476878440 751334078868 := h19238439220.sq (t:=267223225341) rfl
  have h76953756880 : Residue 751 923446043521 76953756880 81199202585 := h38476878440.sq (t:=611300359159) rfl
  have h153907513760 : Residue 751 923446043521 153907513760 296916609569 := h76953756880.sq (t:=7139897936) rfl
  have h307815027520 : Residue 751 923446043521 307815027520 296916609568 := h153907513760.sq (t:=95467920033) rfl
  have f3 : Tests 751 923446043521 923445082560 3 := Tests.leaf primeThree.arith (t:=307815027520) rfl
    (h307815027520.miss (by decide) (by decide) (by decide))
  have h5 : Residue 751 923446043521 5 641863900333 := h2.bit (t:=258) rfl
  have h10 : Residue 751 923446043521 10 837509932338 := h5.sq (t:=446143301431) rfl
  have h21 : Residue 751 923446043521 21 430087625422 := h10.bit (t:=570437863323182) rfl
  have h43 : Residue 751 923446043521 43 370199242490 := h21.bit (t:=150432719373314) rfl
  have h86 : Residue 751 923446043521 86 784667844744 := h43.sq (t:=148408756636) rfl
  have h172 : Residue 751 923446043521 172 389851311902 := h86.sq (t:=666745643554) rfl
  have h344 : Residue 751 923446043521 344 33045245333 := h172.sq (t:=164583568751) rfl
  have h688 : Residue 751 923446043521 688 572225339615 := h344.sq (t:=1182514394) rfl
  have h1376 : Residue 751 923446043521 1376 46143211913 := h688.sq (t:=354586866872) rfl
  have h2752 : Residue 751 923446043521 2752 826242859611 := h1376.sq (t:=2305706998) rfl
  have h5504 : Residue 751 923446043521 5504 633992866151 := h2752.sq (t:=739271414770) rfl
  have h11008 : Residue 751 923446043521 11008 287255235032 := h5504.sq (t:=435268478489) rfl
  have h22016 : Residue 751 923446043521 22016 152956629081 := h11008.sq (t:=89356135783) rfl
  have h44033 : Residue 751 923446043521 44033 612069446379 := h22016.bit (t:=19026767875092) rfl
  have h88066 : Residue 751 923446043521 88066 261270057097 := h44033.sq (t:=405685865264) rfl
  have h176133 : Residue 751 923446043521 176133 172698457617 := h88066.bit (t:=55514661039502) rfl
  have h352266 : Residue 751 923446043521 352266 519585335703 := h176133.sq (t:=32297238666) rfl
  have h704532 : Residue 751 923446043521 704532 139074848111 := h352266.sq (t:=292349426338) rfl
  have h1409065 : Residue 751 923446043521 1409065 318691571292 := h704532.bit (t:=15729886925299) rfl
  have h2818130 : Residue 751 923446043521 2818130 4056733384 := h1409065.sq (t:=109984030280) rfl
  have h5636261 : Residue 751 923446043521 5636261 590756634000 := h2818130.bit (t:=13383858736) rfl
  have h11272522 : Residue 751 923446043521 11272522 119786950455 := h5636261.sq (t:=377925059145) rfl
  have h22545045 : Residue 751 923446043521 22545045 282185361674 := h11272522.bit (t:=11669370520981) rfl
  have h45090091 : Residue 751 923446043521 45090091 281730706078 := h22545045.bit (t:=64758588501438) rfl
  have h90180183 : Residue 751 923446043521 90180183 354160406608 := h45090091.bit (t:=64550079205356) rfl
  have h180360367 : Residue 751 923446043521 180360367 266932481496 := h90180183.bit (t:=102006636404008) rfl
  have h360720735 : Residue 751 923446043521 360720735 348918864992 := h180360367.bit (t:=57947040418144) rfl
  have h721441470 : Residue 751 923446043521 721441470 309633356239 := h360720735.sq (t:=131837019825) rfl
  have h1442882941 : Residue 751 923446043521 1442882941 185209634079 := h721441470.bit (t:=77969346224752) rfl
  have h2885765883 : Residue 751 923446043521 2885765883 576983399469 := h1442882941.bit (t:=27896875194882) rfl
  have h5771531766 : Residue 751 923446043521 5771531766 838642041541 := h2885765883.sq (t:=360508170020) rfl
  have h11543063532 : Residue 751 923446043521 11543063532 782268795748 := h5771531766.sq (t:=761625953973) rfl
  have h23086127064 : Residue 751 923446043521 23086127064 98477879281 := h11543063532.sq (t:=662674850463) rfl
  have h46172254128 : Residue 751 923446043521 46172254128 105345969053 := h23086127064.sq (t:=10501850948) rfl
  have h92344508256 : Residue 751 923446043521 92344508256 243153383817 := h46172254128.sq (t:=12017781952) rfl
  have h184689016512 : Residue 751 923446043521 184689016512 80187970302 := h92344508256.sq (t:=64024929747) rfl
  have f5 : Tests 751 923446043521 923445082560 5 := Tests.leaf five_prime.arith (t:=184689016512) rfl
    (h184689016512.miss (by decide) (by decide) (by decide))
  have h7 : Residue 751 923446043521 7 716778522871 := h3.bit (t:=145904280) rfl
  have h15 : Residue 751 923446043521 15 211476666312 := h7.bit (t:=417828807968599) rfl
  have h30 : Residue 751 923446043521 30 819922276321 := h15.sq (t:=48429879263) rfl
  have h61 : Residue 751 923446043521 61 731585157077 := h30.bit (t:=546731106259034) rfl
  have h122 : Residue 751 923446043521 122 411962702410 := h61.sq (t:=579586480239) rfl
  have h245 : Residue 751 923446043521 245 902629603701 := h122.bit (t:=138020694652519) rfl
  have h491 : Residue 751 923446043521 491 316070950899 := h245.bit (t:=662594090475012) rfl
  have h982 : Residue 751 923446043521 982 653107072952 := h491.sq (t:=108182656369) rfl
  have h1965 : Residue 751 923446043521 1965 106291637872 := h982.bit (t:=346894317920592) rfl
  have h3931 : Residue 751 923446043521 3931 714626996924 := h1965.bit (t:=9188118984260) rfl
  have h7863 : Residue 751 923446043521 7863 409774110076 := h3931.bit (t:=415324211939700) rfl
  have h15726 : Residue 751 923446043521 15726 30474090665 := h7863.sq (t:=181835010791) rfl
  have h31452 : Residue 751 923446043521 31452 595499313143 := h15726.sq (t:=1005657242) rfl
  have h62904 : Residue 751 923446043521 62904 505518240585 := h31452.sq (t:=384017490184) rfl
  have h125809 : Residue 751 923446043521 125809 744666148268 := h62904.bit (t:=207827050330867) rfl
  have h251618 : Residue 751 923446043521 251618 173335177826 := h125809.sq (t:=600498184238) rfl
  have h503237 : Residue 751 923446043521 503237 297737975442 := h251618.bit (t:=24434408643754) rfl
  have h1006475 : Residue 751 923446043521 1006475 536661479923 := h503237.bit (t:=72093626784521) rfl
  have h2012950 : Residue 751 923446043521 2012950 279305396734 := h1006475.sq (t:=311881290795) rfl
  have h4025901 : Residue 751 923446043521 4025901 678596199595 := h2012950.bit (t:=63443490173841) rfl
  have h8051802 : Residue 751 923446043521 8051802 466130327023 := h4025901.sq (t:=498667794762) rfl
  have h16103604 : Residue 751 923446043521 16103604 59692855443 := h8051802.sq (t:=235289850766) rfl
  have h32207208 : Residue 751 923446043521 32207208 797350435034 := h16103604.sq (t:=3858630415) rfl
  have h64414417 : Residue 751 923446043521 64414417 575797974879 := h32207208.bit (t:=517043262303037) rfl
  have h128828834 : Residue 751 923446043521 128828834 577752825006 := h64414417.sq (t:=359028348435) rfl
  have h257657668 : Residue 751 923446043521 257657668 777491949642 := h128828834.sq (t:=361470309114) rfl
  have h515315336 : Residue 751 923446043521 515315336 420624297820 := h257657668.sq (t:=654606445064) rfl
  have h1030630672 : Residue 751 923446043521 1030630672 53329676546 := h515315336.sq (t:=191591919374) rfl
  have h2061261345 : Residue 751 923446043521 2061261345 913428312197 := h1030630672.bit (t:=2312950355639) rfl
  have h4122522690 : Residue 751 923446043521 4122522690 785062448181 := h2061261345.sq (t:=903519255268) rfl
  have h8245045380 : Residue 751 923446043521 8245045380 871757701893 := h4122522690.sq (t:=667416414708) rfl
  have h16490090760 : Residue 751 923446043521 16490090760 133625635217 := h8245045380.sq (t:=822962528392) rfl
  have h32980181520 : Residue 751 923446043521 32980181520 103463793177 := h16490090760.sq (t:=19336062472) rfl
  have h65960363040 : Residue 751 923446043521 65960363040 909843669758 := h32980181520.sq (t:=11592184051) rfl
  have h131920726080 : Residue 751 923446043521 131920726080 1755476204 := h65960363040.sq (t:=896441659160) rfl
  have f7 : Tests 751 923446043521 923445082560 7 := Tests.leaf prime_7.arith (t:=131920726080) rfl
    (h131920726080.miss (by decide) (by decide) (by decide))
  have h9 : Residue 751 923446043521 9 365083274054 := h4.bit (t:=82290160262057) rfl
  have h19 : Residue 751 923446043521 19 613297195997 := h9.bit (t:=108395757656639) rfl
  have h39 : Residue 751 923446043521 39 237260812848 := h19.bit (t:=305893585657591) rfl
  have h78 : Residue 751 923446043521 78 322988816479 := h39.sq (t:=60959374625) rfl
  have h156 : Residue 751 923446043521 156 160886568864 := h78.sq (t:=112970082337) rfl
  have h312 : Residue 751 923446043521 312 73942446403 := h156.sq (t:=28030319933) rfl
  have h625 : Residue 751 923446043521 625 520191946429 := h312.bit (t:=4446476921130) rfl
  have h1250 : Residue 751 923446043521 1250 313908799990 := h625.sq (t:=293032454931) rfl
  have h2501 : Residue 751 923446043521 2501 125034188108 := h1250.bit (t:=80137426855952) rfl
  have h5003 : Residue 751 923446043521 5003 270492353391 := h2501.bit (t:=12714110128513) rfl
  have h10007 : Residue 751 923446043521 10007 257996903274 := h5003.bit (t:=59502936236517) rfl
  have h20015 : Residue 751 923446043521 20015 799384257424 := h10007.bit (t:=54132414478412) rfl
  have h40030 : Residue 751 923446043521 40030 735883676673 := h20015.sq (t:=691989743743) rfl
  have h80060 : Residue 751 923446043521 80060 188855949603 := h40030.sq (t:=586417354206) rfl
  have h160121 : Residue 751 923446043521 160121 906921038873 := h80060.bit (t:=29006127681166) rfl
  have h320242 : Residue 751 923446043521 320242 283681442701 := h160121.sq (t:=890691748068) rfl
  have h640484 : Residue 751 923446043521 640484 194072465192 := h320242.sq (t:=87146576129) rfl
  have h1280968 : Residue 751 923446043521 1280968 58968921787 := h640484.sq (t:=40786488837) rfl
  have h2561937 : Residue 751 923446043521 2561937 24968170738 := h1280968.bit (t:=2827969922661) rfl
  have h5123874 : Residue 751 923446043521 5123874 337370601454 := h2561937.sq (t:=675090390) rfl
  have h10247748 : Residue 751 923446043521 10247748 421826323451 := h5123874.sq (t:=123254545865) rfl
  have h20495496 : Residue 751 923446043521 20495496 285098870505 := h10247748.sq (t:=192688515376) rfl
  have h40990992 : Residue 751 923446043521 40990992 478259723225 := h20495496.sq (t:=88019615800) rfl
  have h81981985 : Residue 751 923446043521 81981985 899241887398 := h40990992.bit (t:=186018453067737) rfl
  have h163963970 : Residue 751 923446043521 163963970 202041927865 := h81981985.sq (t:=875672138859) rfl
  have h327927941 : Residue 751 923446043521 327927941 795614102595 := h163963970.bit (t:=33197961718780) rfl
  have h655855882 : Residue 751 923446043521 655855882 796751005286 := h327927941.sq (t:=685477841059) rfl
  have h1311711765 : Residue 751 923446043521 1311711765 609315578801 := h655855882.bit (t:=516266152015595) rfl
  have h2623423530 : Residue 751 923446043521 2623423530 885284712431 := h1311711765.sq (t:=402043494770) rfl
  have h5246847060 : Residue 751 923446043521 5246847060 358187300981 := h2623423530.sq (t:=848700395180) rfl
  have h10493694120 : Residue 751 923446043521 10493694120 311957224289 := h5246847060.sq (t:=138934097432) rfl
  have h20987388240 : Residue 751 923446043521 20987388240 380620200422 := h10493694120.sq (t:=105384944219) rfl
  have h41974776480 : Residue 751 923446043521 41974776480 854332769637 := h20987388240.sq (t:=156881647807) rfl
  have h83949552960 : Residue 751 923446043521 83949552960 130018045304 := h41974776480.sq (t:=790392125665) rfl
  have f11 : Tests 751 923446043521 923445082560 11 := Tests.leaf prime_11.arith (t:=83949552960) rfl
    (h83949552960.miss (by decide) (by decide) (by decide))
  have h16 : Residue 751 923446043521 16 909702958221 := h8.sq (t:=791763020380) rfl
  have h33 : Residue 751 923446043521 33 373642245236 := h16.bit (t:=673019466572755) rfl
  have h66 : Residue 751 923446043521 66 522114190617 := h33.sq (t:=151182116599) rfl
  have h132 : Residue 751 923446043521 132 855618921581 := h66.sq (t:=295202118148) rfl
  have h264 : Residue 751 923446043521 264 165811689876 := h132.sq (t:=792773702485) rfl
  have h529 : Residue 751 923446043521 529 541754548324 := h264.bit (t:=22359325740812) rfl
  have h1058 : Residue 751 923446043521 1058 911909782580 := h529.sq (t:=317829062876) rfl
  have h2116 : Residue 751 923446043521 2116 474143113272 := h1058.sq (t:=900517639768) rfl
  have h4233 : Residue 751 923446043521 4233 488846726134 := h2116.bit (t:=182829935515850) rfl
  have h8467 : Residue 751 923446043521 8467 585087210033 := h4233.bit (t:=194345206869163) rfl
  have h16935 : Residue 751 923446043521 16935 596319680420 := h8467.bit (t:=278400250188139) rfl
  have h33871 : Residue 751 923446043521 33871 90895382325 := h16935.bit (t:=289192281430075) rfl
  have h67743 : Residue 751 923446043521 67743 42242201747 := h33871.bit (t:=6719114679268) rfl
  have h135487 : Residue 751 923446043521 135487 692927798649 := h67743.bit (t:=1451180736910) rfl
  have h270974 : Residue 751 923446043521 270974 702997275269 := h135487.sq (t:=519953426092) rfl
  have h541948 : Residue 751 923446043521 541948 575312093967 := h270974.sq (t:=535174927114) rfl
  have h1083896 : Residue 751 923446043521 1083896 462839182683 := h541948.sq (t:=358422679686) rfl
  have h2167792 : Residue 751 923446043521 2167792 380862663673 := h1083896.sq (t:=231979020896) rfl
  have h4335585 : Residue 751 923446043521 4335585 575060067484 := h2167792.bit (t:=117968270661795) rfl
  have h8671171 : Residue 751 923446043521 8671171 511558491096 := h4335585.bit (t:=268939649191960) rfl
  have h17342343 : Residue 751 923446043521 17342343 99152786858 := h8671171.bit (t:=212823218885398) rfl
  have h34684686 : Residue 751 923446043521 34684686 264358473818 := h17342343.sq (t:=10646290826) rfl
  have h69369372 : Residue 751 923446043521 69369372 531646670693 := h34684686.sq (t:=75678923711) rfl
  have h138738744 : Residue 751 923446043521 138738744 240158113924 := h69369372.sq (t:=306079802325) rfl
  have h277477488 : Residue 751 923446043521 277477488 277596709296 := h138738744.sq (t:=62457270880) rfl
  have h554954977 : Residue 751 923446043521 554954977 30119178295 := h277477488.bit (t:=62669616809801) rfl
  have h1109909955 : Residue 751 923446043521 1109909955 330470950957 := h554954977.bit (t:=737759228658) rfl
  have h2219819910 : Residue 751 923446043521 2219819910 401977305374 := h1109909955.sq (t:=118264678475) rfl
  have h4439639820 : Residue 751 923446043521 4439639820 473186084489 := h2219819910.sq (t:=174981261947) rfl
  have h8879279640 : Residue 751 923446043521 8879279640 410865221656 := h4439639820.sq (t:=242466868665) rfl
  have h17758559280 : Residue 751 923446043521 17758559280 396666229744 := h8879279640.sq (t:=182804649552) rfl
  have h35517118560 : Residue 751 923446043521 35517118560 52336016949 := h17758559280.sq (t:=170387971147) rfl
  have h71034237120 : Residue 751 923446043521 71034237120 723129994899 := h35517118560.sq (t:=2966127462) rfl
  have f13 : Tests 751 923446043521 923445082560 13 := Tests.leaf prime_13.arith (t:=71034237120) rfl
    (h71034237120.miss (by decide) (by decide) (by decide))
  have h14 : Residue 751 923446043521 14 907742552310 := h7.sq (t:=556363259611) rfl
  have h29 : Residue 751 923446043521 29 757309239736 := h14.bit (t:=670121884043684) rfl
  have h58 : Residue 751 923446043521 58 818932812646 := h29.sq (t:=621062041050) rfl
  have h117 : Residue 751 923446043521 117 230475093822 := h58.bit (t:=545412336981214) rfl
  have h234 : Residue 751 923446043521 234 553738034557 := h117.sq (t:=57522330887) rfl
  have h469 : Residue 751 923446043521 469 825490168496 := h234.bit (t:=249365932761143) rfl
  have h938 : Residue 751 923446043521 938 7904386828 := h469.sq (t:=737925104628) rfl
  have h1876 : Residue 751 923446043521 1876 540921523978 := h938.sq (t:=67658886) rfl
  have h3753 : Residue 751 923446043521 3753 264628339167 := h1876.bit (t:=237956152353277) rfl
  have h7507 : Residue 751 923446043521 7507 719056381848 := h3753.bit (t:=56950968542871) rfl
  have h15015 : Residue 751 923446043521 15015 129482015983 := h7507.bit (t:=420488673931601) rfl
  have h30030 : Residue 751 923446043521 30030 124076576097 := h15015.sq (t:=18155465152) rfl
  have h60060 : Residue 751 923446043521 60060 459003430305 := h30030.sq (t:=16671246624) rfl
  have h120120 : Residue 751 923446043521 120120 741781394838 := h60060.sq (t:=228149928747) rfl
  have h240240 : Residue 751 923446043521 240240 563076445145 := h120120.sq (t:=595854670219) rfl
  have h480480 : Residue 751 923446043521 480480 524616477768 := h240240.sq (t:=343339045417) rfl
  have h960960 : Residue 751 923446043521 960960 797659131505 := h480480.sq (t:=298038473039) rfl
  have f960961 : Tests 751 923446043521 923445082560 960961 := Tests.leaf prime_960961.arith (t:=960960) rfl
    (h960960.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h923445082560 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f5.pair f7)).pair (f11.pair (f13.pair f960961))))

theorem hit_693507978684271 : Preimage 720719999 693507978684271 :=
  ray_pin (a:=960960) (b:=750) (k:=750) prime_960961 prime_751 (by decide) rfl rfl
    ord_751_923446043521_923445082560 ord_960961_751_750 rfl rfl (by decide)

theorem ord_331_2184001_2184000 : Order 331 2184001 2184000 := by
  have h0 := Residue.one 331 2184001
  have h1 : Residue 331 2184001 1 331 := h0.bit (t:=0) rfl
  have h2 : Residue 331 2184001 2 109561 := h1.sq (t:=0) rfl
  have h4 : Residue 331 2184001 4 343225 := h2.sq (t:=5496) rfl
  have h8 : Residue 331 2184001 8 570686 := h4.sq (t:=53939) rfl
  have h16 : Residue 331 2184001 16 2097475 := h8.sq (t:=149121) rfl
  have h33 : Residue 331 2184001 33 2133090 := h16.bit (t:=666758785) rfl
  have h66 : Residue 331 2184001 66 1704735 := h33.sq (t:=2083365) rfl
  have h133 : Residue 331 2184001 133 140282 := h66.bit (t:=440442193) rfl
  have h266 : Residue 331 2184001 266 1190514 := h133.sq (t:=9010) rfl
  have h533 : Residue 331 2184001 533 883981 := h266.bit (t:=214804895) rfl
  have h1066 : Residue 331 2184001 1066 2138568 := h533.sq (t:=357793) rfl
  have h2132 : Residue 331 2184001 2132 276544 := h1066.sq (t:=2094080) rfl
  have h4265 : Residue 331 2184001 4265 516277 := h2132.bit (t:=11590539) rfl
  have h8531 : Residue 331 2184001 8531 1873081 := h4265.bit (t:=40396218) rfl
  have h17062 : Residue 331 2184001 17062 810137 := h8531.sq (t:=1606424) rfl
  have h34125 : Residue 331 2184001 34125 1986545 := h17062.bit (t:=99469994) rfl
  have h68250 : Residue 331 2184001 68250 86084 := h34125.sq (t:=1806941) rfl
  have h136500 : Residue 331 2184001 136500 139663 := h68250.sq (t:=3393) rfl
  have h273000 : Residue 331 2184001 273000 440638 := h136500.sq (t:=8931) rfl
  have h546000 : Residue 331 2184001 546000 1974143 := h273000.sq (t:=88901) rfl
  have h1092000 : Residue 331 2184001 1092000 2184000 := h546000.sq (t:=1784449) rfl
  have h2184000 : Residue 331 2184001 2184000 1 := h1092000.sq (t:=2183999) rfl
  have f2 : Tests 331 2184001 2184000 2 := Tests.leaf primeTwo.arith (t:=1092000) rfl
    (h1092000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 331 2184001 5 39423 := h2.bit (t:=1819228) rfl
  have h11 : Residue 331 2184001 11 723954 := h5.bit (t:=235545) rfl
  have h22 : Residue 331 2184001 22 1570140 := h11.sq (t:=239976) rfl
  have h44 : Residue 331 2184001 44 2162783 := h22.sq (t:=1128817) rfl
  have h88 : Residue 331 2184001 88 299318 := h44.sq (t:=2141771) rfl
  have h177 : Residue 331 2184001 177 289887 := h88.bit (t:=13578157) rfl
  have h355 : Residue 331 2184001 355 2142552 := h177.bit (t:=12735987) rfl
  have h710 : Residue 331 2184001 710 1394815 := h355.sq (t:=2101889) rfl
  have h1421 : Residue 331 2184001 1421 543555 := h710.bit (t:=294854920) rfl
  have h2843 : Residue 331 2184001 2843 16537 := h1421.bit (t:=44777738) rfl
  have h5687 : Residue 331 2184001 5687 1248693 := h2843.bit (t:=41446) rfl
  have h11375 : Residue 331 2184001 11375 650017 := h5687.bit (t:=236312402) rfl
  have h22750 : Residue 331 2184001 22750 898827 := h11375.sq (t:=193462) rfl
  have h45500 : Residue 331 2184001 45500 1798017 := h22750.sq (t:=369912) rfl
  have h91000 : Residue 331 2184001 91000 2020041 := h45500.sq (t:=1480248) rfl
  have h182000 : Residue 331 2184001 182000 13291 := h91000.sq (t:=1868390) rfl
  have h364000 : Residue 331 2184001 364000 1930601 := h182000.sq (t:=80) rfl
  have h728000 : Residue 331 2184001 728000 1930600 := h364000.sq (t:=1706601) rfl
  have f3 : Tests 331 2184001 2184000 3 := Tests.leaf primeThree.arith (t:=728000) rfl
    (h728000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 331 2184001 3 1320675 := h1.bit (t:=16) rfl
  have h6 : Residue 331 2184001 6 2129008 := h3.sq (t:=798617) rfl
  have h13 : Residue 331 2184001 13 759877 := h6.bit (t:=686957307) rfl
  have h26 : Residue 331 2184001 26 318746 := h13.sq (t:=264383) rfl
  have h53 : Residue 331 2184001 53 1720785 := h26.bit (t:=15398011) rfl
  have h106 : Residue 331 2184001 106 1884411 := h53.sq (t:=1355814) rfl
  have h213 : Residue 331 2184001 213 374254 := h106.bit (t:=538178597) rfl
  have h426 : Residue 331 2184001 426 1704384 := h213.sq (t:=64132) rfl
  have h853 : Residue 331 2184001 853 419096 := h426.bit (t:=440260840) rfl
  have h1706 : Residue 331 2184001 1706 1912795 := h853.sq (t:=80421) rfl
  have h3412 : Residue 331 2184001 3412 2092759 := h1706.sq (t:=1675266) rfl
  have h6825 : Residue 331 2184001 6825 286959 := h3412.bit (t:=663763852) rfl
  have h13650 : Residue 331 2184001 13650 2077978 := h6825.sq (t:=37703) rfl
  have h27300 : Residue 331 2184001 27300 2007383 := h13650.sq (t:=1977101) rfl
  have h54600 : Residue 331 2184001 54600 2015642 := h27300.sq (t:=1845047) rfl
  have h109200 : Residue 331 2184001 109200 787903 := h54600.sq (t:=1860261) rfl
  have h218400 : Residue 331 2184001 218400 1957165 := h109200.sq (t:=284244) rfl
  have h436800 : Residue 331 2184001 436800 1691337 := h218400.sq (t:=1753888) rfl
  have f5 : Tests 331 2184001 2184000 5 := Tests.leaf five_prime.arith (t:=436800) rfl
    (h436800.miss (by decide) (by decide) (by decide))
  have h9 : Residue 331 2184001 9 1072980 := h4.bit (t:=17853895) rfl
  have h19 : Residue 331 2184001 19 759273 := h9.bit (t:=174485127) rfl
  have h38 : Residue 331 2184001 38 32566 := h19.sq (t:=263963) rfl
  have h76 : Residue 331 2184001 76 1303871 := h38.sq (t:=485) rfl
  have h152 : Residue 331 2184001 152 790217 := h76.sq (t:=778424) rfl
  have h304 : Residue 331 2184001 304 2077173 := h152.sq (t:=285916) rfl
  have h609 : Residue 331 2184001 609 1582706 := h304.bit (t:=653913793) rfl
  have h1218 : Residue 331 2184001 1218 863478 := h609.sq (t:=1146958) rfl
  have h2437 : Residue 331 2184001 2437 856394 := h1218.bit (t:=112999810) rfl
  have h4875 : Residue 331 2184001 4875 325808 := h2437.bit (t:=111153308) rfl
  have h9750 : Residue 331 2184001 9750 1852261 := h4875.sq (t:=48603) rfl
  have h19500 : Residue 331 2184001 19500 1801211 := h9750.sq (t:=1570910) rfl
  have h39000 : Residue 331 2184001 39000 1373009 := h19500.sq (t:=1485512) rfl
  have h78000 : Residue 331 2184001 78000 490916 := h39000.sq (t:=863165) rfl
  have h156000 : Residue 331 2184001 156000 560709 := h78000.sq (t:=110347) rfl
  have h312000 : Residue 331 2184001 312000 1086728 := h156000.sq (t:=143953) rfl
  have f7 : Tests 331 2184001 2184000 7 := Tests.leaf prime_7.arith (t:=312000) rfl
    (h312000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 331 2184001 10 1348218 := h5.sq (t:=711) rfl
  have h20 : Residue 331 2184001 20 159248 := h10.sq (t:=832276) rfl
  have h41 : Residue 331 2184001 41 1754358 := h20.bit (t:=3843466) rfl
  have h82 : Residue 331 2184001 82 1342929 := h41.sq (t:=1409235) rfl
  have h164 : Residue 331 2184001 164 2001283 := h82.sq (t:=825758) rfl
  have h328 : Residue 331 2184001 328 1228238 := h164.sq (t:=1833851) rfl
  have h656 : Residue 331 2184001 656 469908 := h328.sq (t:=690736) rfl
  have h1312 : Residue 331 2184001 1312 107359 := h656.sq (t:=101105) rfl
  have h2625 : Residue 331 2184001 2625 1678776 := h1312.bit (t:=1746835) rfl
  have h5250 : Residue 331 2184001 5250 1551752 := h2625.sq (t:=1290424) rfl
  have h10500 : Residue 331 2184001 10500 1094971 := h5250.sq (t:=1102533) rfl
  have h21000 : Residue 331 2184001 21000 1725867 := h10500.sq (t:=548974) rfl
  have h42000 : Residue 331 2184001 42000 2081855 := h21000.sq (t:=1363834) rfl
  have h84000 : Residue 331 2184001 84000 832539 := h42000.sq (t:=1984486) rfl
  have h168000 : Residue 331 2184001 168000 77158 := h84000.sq (t:=317363) rfl
  have f13 : Tests 331 2184001 2184000 13 := Tests.leaf prime_13.arith (t:=168000) rfl
    (h168000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2184000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f5.pair f5)).pair (f5.pair (f7.pair f13))))

theorem prime_2184001 : Prime 2184001 := lucas (a:=331) (k:=2184000) (by decide) rfl ord_331_2184001_2184000

theorem ord_2184001_331_330 : Order 2184001 331 330 := by
  have h0 := Residue.one 2184001 331
  have h1 : Residue 2184001 331 1 63 := h0.bit (t:=6598) rfl
  have h2 : Residue 2184001 331 2 328 := h1.sq (t:=11) rfl
  have h5 : Residue 2184001 331 5 236 := h2.bit (t:=709859708) rfl
  have h10 : Residue 2184001 331 10 88 := h5.sq (t:=168) rfl
  have h20 : Residue 2184001 331 20 131 := h10.sq (t:=23) rfl
  have h41 : Residue 2184001 331 41 97 := h20.bit (t:=113231544) rfl
  have h82 : Residue 2184001 331 82 141 := h41.sq (t:=28) rfl
  have h165 : Residue 2184001 331 165 330 := h82.bit (t:=131178621) rfl
  have h330 : Residue 2184001 331 330 1 := h165.sq (t:=329) rfl
  have f2 : Tests 2184001 331 330 2 := Tests.leaf primeTwo.arith (t:=165) rfl
    (h165.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2184001 331 3 142 := h1.bit (t:=26188217) rfl
  have h6 : Residue 2184001 331 6 304 := h3.sq (t:=60) rfl
  have h13 : Residue 2184001 331 13 249 := h6.bit (t:=609778357) rfl
  have h27 : Residue 2184001 331 27 263 := h13.bit (t:=409094398) rfl
  have h55 : Residue 2184001 331 55 32 := h27.bit (t:=456390227) rfl
  have h110 : Residue 2184001 331 110 31 := h55.sq (t:=3) rfl
  have f3 : Tests 2184001 331 330 3 := Tests.leaf primeThree.arith (t:=110) rfl
    (h110.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2184001 331 4 9 := h2.sq (t:=325) rfl
  have h8 : Residue 2184001 331 8 81 := h4.sq (t:=0) rfl
  have h16 : Residue 2184001 331 16 272 := h8.sq (t:=19) rfl
  have h33 : Residue 2184001 331 33 181 := h16.bit (t:=488160513) rfl
  have h66 : Residue 2184001 331 66 323 := h33.sq (t:=98) rfl
  have f5 : Tests 2184001 331 330 5 := Tests.leaf five_prime.arith (t:=66) rfl
    (h66.miss (by decide) (by decide) (by decide))
  have h7 : Residue 2184001 331 7 285 := h3.bit (t:=133045909) rfl
  have h15 : Residue 2184001 331 15 246 := h7.bit (t:=535938009) rfl
  have h30 : Residue 2184001 331 30 274 := h15.sq (t:=182) rfl
  have f11 : Tests 2184001 331 330 11 := Tests.leaf prime_11.arith (t:=30) rfl
    (h30.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h330 ((f2.pair f3).pair (f5.pair f11))

theorem prime_331 : Prime 331 := lucas (a:=2184001) (k:=330) (by decide) rfl ord_2184001_331_330

theorem ord_331_4769860368001_4769858184000 : Order 331 4769860368001 4769858184000 := by
  have h0 := Residue.one 331 4769860368001
  have h1 : Residue 331 4769860368001 1 331 := h0.bit (t:=0) rfl
  have h2 : Residue 331 4769860368001 2 109561 := h1.sq (t:=0) rfl
  have h4 : Residue 331 4769860368001 4 12003612721 := h2.sq (t:=0) rfl
  have h8 : Residue 331 4769860368001 8 2213293392098 := h4.sq (t:=30207743) rfl
  have h17 : Residue 331 4769860368001 17 4566979531014 := h8.bit (t:=339938460159910) rfl
  have h34 : Residue 331 4769860368001 34 3436224801829 := h17.sq (t:=4372728010367) rfl
  have h69 : Residue 331 4769860368001 69 2736076582046 := h34.bit (t:=819380198292725) rfl
  have h138 : Residue 331 4769860368001 138 753131351594 := h69.sq (t:=1569462098522) rfl
  have h277 : Residue 331 4769860368001 277 306055669859 := h138.bit (t:=39360787770857) rfl
  have h555 : Residue 331 4769860368001 555 1212153110836 := h277.bit (t:=6500147129775) rfl
  have h1110 : Residue 331 4769860368001 1110 4567825840447 := h555.sq (t:=308041546449) rfl
  have h2221 : Residue 331 4769860368001 2221 1466596762825 := h1110.bit (t:=1447909448061954) rfl
  have h4442 : Residue 331 4769860368001 4442 2225277573072 := h2221.sq (t:=450936903553) rfl
  have h8884 : Residue 331 4769860368001 8884 4093304675003 := h4442.sq (t:=1038156234181) rfl
  have h17769 : Residue 331 4769860368001 17769 2759443789252 := h8884.bit (t:=1162707492227727) rfl
  have h35538 : Residue 331 4769860368001 35538 3688188056954 := h17769.sq (t:=1596384262550) rfl
  have h71076 : Residue 331 4769860368001 71076 1252587502640 := h35538.sq (t:=2851809087476) rfl
  have h142152 : Residue 331 4769860368001 142152 382080517461 := h71076.sq (t:=328935300139) rfl
  have h284305 : Residue 331 4769860368001 284305 3912017468782 := h142152.bit (t:=10130528777669) rfl
  have h568611 : Residue 331 4769860368001 568611 1022431209090 := h284305.bit (t:=1061998489045354) rfl
  have h1137222 : Residue 331 4769860368001 1137222 1378839555539 := h568611.sq (t:=219160624561) rfl
  have h2274445 : Residue 331 4769860368001 2274445 4675992305893 := h1137222.bit (t:=131931893502558) rfl
  have h4548891 : Residue 331 4769860368001 4548891 3163508752083 := h2274445.bit (t:=1517294570585536) rfl
  have h9097782 : Residue 331 4769860368001 9097782 2123257200037 := h4548891.sq (t:=2098130102852) rfl
  have h18195564 : Residue 331 4769860368001 18195564 4453494486785 := h9097782.sq (t:=945147402584) rfl
  have h36391129 : Residue 331 4769860368001 36391129 1900572009101 := h18195564.bit (t:=1376335037949374) rfl
  have h72782259 : Residue 331 4769860368001 72782259 350911612123 := h36391129.bit (t:=250663434378408) rfl
  have h145564519 : Residue 331 4769860368001 145564519 1147100817335 := h72782259.bit (t:=8545112950364) rfl
  have h291129039 : Residue 331 4769860368001 291129039 1751551355810 := h145564519.bit (t:=91311506160665) rfl
  have h582258079 : Residue 331 4769860368001 582258079 3382320899702 := h291129039.bit (t:=212896282905398) rfl
  have h1164516158 : Residue 331 4769860368001 1164516158 2081198654358 := h582258079.sq (t:=2398412906446) rfl
  have h2329032316 : Residue 331 4769860368001 2329032316 330646093175 := h1164516158.sq (t:=908074346989) rfl
  have h4658064632 : Residue 331 4769860368001 4658064632 1236307732947 := h2329032316.sq (t:=22920343678) rfl
  have h9316129265 : Residue 331 4769860368001 9316129265 3716430157098 := h4658064632.bit (t:=106065831126681) rfl
  have h18632258531 : Residue 331 4769860368001 18632258531 376593679917 := h9316129265.bit (t:=958460631455007) rfl
  have h37264517062 : Residue 331 4769860368001 37264517062 33883965378 := h18632258531.sq (t:=29733113511) rfl
  have h74529034125 : Residue 331 4769860368001 74529034125 2460180833000 := h37264517062.bit (t:=79672929604) rfl
  have h149058068250 : Residue 331 4769860368001 149058068250 3576666451751 := h74529034125.sq (t:=1268902916249) rfl
  have h298116136500 : Residue 331 4769860368001 298116136500 3298606050013 := h149058068250.sq (t:=2681953331988) rfl
  have h596232273000 : Residue 331 4769860368001 596232273000 2026454160501 := h298116136500.sq (t:=2281157315668) rfl
  have h1192464546000 : Residue 331 4769860368001 1192464546000 881646049826 := h596232273000.sq (t:=860930121175) rfl
  have h2384929092000 : Residue 331 4769860368001 2384929092000 4769860368000 := h1192464546000.sq (t:=162960694276) rfl
  have h4769858184000 : Residue 331 4769860368001 4769858184000 1 := h2384929092000.sq (t:=4769860367999) rfl
  have f2 : Tests 331 4769860368001 4769858184000 2 := Tests.leaf primeTwo.arith (t:=2384929092000) rfl
    (h2384929092000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 331 4769860368001 5 3973195810651 := h2.bit (t:=0) rfl
  have h11 : Residue 331 4769860368001 11 131811736307 := h5.bit (t:=1095474482529824) rfl
  have h23 : Residue 331 4769860368001 23 4173254554932 := h11.bit (t:=1205675649487) rfl
  have h46 : Residue 331 4769860368001 46 1801293248534 := h23.sq (t:=3651271156090) rfl
  have h92 : Residue 331 4769860368001 92 1311903390199 := h46.sq (t:=680241582957) rfl
  have h185 : Residue 331 4769860368001 185 943928160935 := h92.bit (t:=119433466238996) rfl
  have h370 : Residue 331 4769860368001 370 502891931067 := h185.sq (t:=186797999158) rfl
  have h740 : Residue 331 4769860368001 740 2993295516794 := h370.sq (t:=53020481695) rfl
  have h1480 : Residue 331 4769860368001 1480 4372496647306 := h740.sq (t:=1878423551130) rfl
  have h2961 : Residue 331 4769860368001 2961 3977374886501 := h1480.bit (t:=1326726177671015) rfl
  have h5923 : Residue 331 4769860368001 5923 1894127582158 := h2961.bit (t:=1097780172367173) rfl
  have h11846 : Residue 331 4769860368001 11846 3162345540513 := h5923.sq (t:=752164428451) rfl
  have h23692 : Residue 331 4769860368001 23692 3413338899468 := h11846.sq (t:=2096587435701) rfl
  have h47384 : Residue 331 4769860368001 47384 2948340317932 := h23692.sq (t:=2442604509092) rfl
  have h94768 : Residue 331 4769860368001 94768 271973663541 := h47384.sq (t:=1822424549083) rfl
  have h189537 : Residue 331 4769860368001 189537 3792808951909 := h94768.bit (t:=5133056335502) rfl
  have h379074 : Residue 331 4769860368001 379074 3272344169544 := h189537.sq (t:=3015895358737) rfl
  have h758148 : Residue 331 4769860368001 758148 3146043910919 := h379074.sq (t:=2244979001017) rfl
  have h1516297 : Residue 331 4769860368001 1516297 677208782 := h758148.bit (t:=686834161808909) rfl
  have h3032594 : Residue 331 4769860368001 3032594 3969615731377 := h1516297.sq (t:=96147) rfl
  have h6065188 : Residue 331 4769860368001 6065188 2719992928541 := h3032594.sq (t:=3303629003588) rfl
  have h12130376 : Residue 331 4769860368001 12130376 3542030563482 := h6065188.sq (t:=1551064593199) rfl
  have h24260753 : Residue 331 4769860368001 24260753 1922364267739 := h12130376.bit (t:=870616586083505) rfl
  have h48521506 : Residue 331 4769860368001 48521506 3161453286269 := h24260753.sq (t:=774757349852) rfl
  have h97043013 : Residue 331 4769860368001 97043013 4522336331963 := h48521506.bit (t:=693578889623528) rfl
  have h194086026 : Residue 331 4769860368001 194086026 3792001965879 := h97043013.sq (t:=4287657147490) rfl
  have h388172052 : Residue 331 4769860368001 388172052 966210883692 := h194086026.sq (t:=3014612126949) rfl
  have h776344105 : Residue 331 4769860368001 776344105 3778634952516 := h388172052.bit (t:=64783764159468) rfl
  have h1552688210 : Residue 331 4769860368001 1552688210 1528318887431 := h776344105.sq (t:=2993396242825) rfl
  have h3105376421 : Residue 331 4769860368001 3105376421 3286618792519 := h1552688210.bit (t:=162087785412372) rfl
  have h6210752843 : Residue 331 4769860368001 6210752843 4160524133158 := h3105376421.bit (t:=749585188257333) rfl
  have h12421505687 : Residue 331 4769860368001 12421505687 2786369067117 := h6210752843.bit (t:=1201208561607967) rfl
  have h24843011375 : Residue 331 4769860368001 24843011375 2180297584321 := h12421505687.bit (t:=538765289780738) rfl
  have h49686022750 : Residue 331 4769860368001 49686022750 4432551048382 := h24843011375.sq (t:=996611470659) rfl
  have h99372045500 : Residue 331 4769860368001 99372045500 2243741777370 := h49686022750.sq (t:=4119095168554) rfl
  have h198744091000 : Residue 331 4769860368001 198744091000 1473497262718 := h99372045500.sq (t:=1055455878182) rfl
  have h397488182000 : Residue 331 4769860368001 397488182000 2375865501141 := h198744091000.sq (t:=455190302383) rfl
  have h794976364000 : Residue 331 4769860368001 794976364000 2305302346141 := h397488182000.sq (t:=1183417635740) rfl
  have h1589952728000 : Residue 331 4769860368001 1589952728000 2305302346140 := h794976364000.sq (t:=1114166557741) rfl
  have f3 : Tests 331 4769860368001 4769858184000 3 := Tests.leaf primeThree.arith (t:=1589952728000) rfl
    (h1589952728000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 331 4769860368001 3 36264691 := h1.bit (t:=0) rfl
  have h6 : Residue 331 4769860368001 6 3416212125206 := h3.sq (t:=275) rfl
  have h13 : Residue 331 4769860368001 13 3058307592200 := h6.bit (t:=809863801266116) rfl
  have h27 : Residue 331 4769860368001 27 94589756188 := h13.bit (t:=649059713467812) rfl
  have h55 : Residue 331 4769860368001 55 2247851676297 := h27.bit (t:=620884102567) rfl
  have h111 : Residue 331 4769860368001 111 1761731299491 := h55.bit (t:=350636909777688) rfl
  have h222 : Residue 331 4769860368001 222 3004848200898 := h111.sq (t:=650689314183) rfl
  have h444 : Residue 331 4769860368001 444 15875615705 := h222.sq (t:=1892951158699) rfl
  have h888 : Residue 331 4769860368001 888 2113257695916 := h444.sq (t:=52839109) rfl
  have h1776 : Residue 331 4769860368001 1776 4646479942629 := h888.sq (t:=936266000427) rfl
  have h3553 : Residue 331 4769860368001 3553 2643327807408 := h1776.bit (t:=1498202307281763) rfl
  have h7107 : Residue 331 4769860368001 7107 2843244467739 := h3553.bit (t:=484868954143845) rfl
  have h14215 : Residue 331 4769860368001 14215 1182896073545 := h7107.bit (t:=560984334290506) rfl
  have h28430 : Residue 331 4769860368001 28430 3532962994441 := h14215.sq (t:=293350960584) rfl
  have h56861 : Residue 331 4769860368001 56861 3907660079120 := h28430.bit (t:=866164749154091) rfl
  have h113722 : Residue 331 4769860368001 113722 75119488516 := h56861.sq (t:=3201311173884) rfl
  have h227444 : Residue 331 4769860368001 227444 3812383065849 := h113722.sq (t:=1183040407) rfl
  have h454889 : Residue 331 4769860368001 454889 264464247827 := h227444.bit (t:=1008591703935304) rfl
  have h909778 : Residue 331 4769860368001 909778 3870182190318 := h454889.sq (t:=14663183611) rfl
  have h1819556 : Residue 331 4769860368001 1819556 324508935 := h909778.sq (t:=3140198880189) rfl
  have h3639112 : Residue 331 4769860368001 3639112 1841550476148 := h1819556.sq (t:=22077) rfl
  have h7278225 : Residue 331 4769860368001 7278225 489975656969 := h3639112.bit (t:=235336658329255) rfl
  have h14556451 : Residue 331 4769860368001 14556451 3613447054146 := h7278225.bit (t:=16659859549945) rfl
  have h29112903 : Residue 331 4769860368001 29112903 524682606213 := h14556451.bit (t:=906078278713383) rfl
  have h58225807 : Residue 331 4769860368001 58225807 116293012302 := h29112903.bit (t:=19103619624837) rfl
  have h116451615 : Residue 331 4769860368001 116451615 3713582508141 := h58225807.bit (t:=938489824383) rfl
  have h232903231 : Residue 331 4769860368001 232903231 658190937094 := h116451615.bit (t:=956992387123517) rfl
  have h465806463 : Residue 331 4769860368001 465806463 268989696258 := h232903231.bit (t:=30062571320458) rfl
  have h931612926 : Residue 331 4769860368001 931612926 3907764539669 := h465806463.sq (t:=15169302895) rfl
  have h1863225853 : Residue 331 4769860368001 1863225853 440512236392 := h931612926.bit (t:=1059690652116299) rfl
  have h3726451706 : Residue 331 4769860368001 3726451706 2258986173022 := h1863225853.sq (t:=40682748642) rfl
  have h7452903412 : Residue 331 4769860368001 7452903412 3211010089484 := h3726451706.sq (t:=1069846523000) rfl
  have h14905806825 : Residue 331 4769860368001 14905806825 2352363740048 := h7452903412.bit (t:=715493459926688) rfl
  have h29811613650 : Residue 331 4769860368001 29811613650 2532056397343 := h14905806825.sq (t:=1160120996961) rfl
  have h59623227300 : Residue 331 4769860368001 59623227300 2120391794257 := h29811613650.sq (t:=1344129409392) rfl
  have h119246454600 : Residue 331 4769860368001 119246454600 2886836377452 := h59623227300.sq (t:=942598108597) rfl
  have h238492909200 : Residue 331 4769860368001 238492909200 44707288373 := h119246454600.sq (t:=1747184115931) rfl
  have h476985818400 : Residue 331 4769860368001 476985818400 3324695759460 := h238492909200.sq (t:=419035669) rfl
  have h953971636800 : Residue 331 4769860368001 953971636800 3819528968204 := h476985818400.sq (t:=2317384795396) rfl
  have f5 : Tests 331 4769860368001 4769858184000 5 := Tests.leaf five_prime.arith (t:=953971636800) rfl
    (h953971636800.miss (by decide) (by decide) (by decide))
  have h9 : Residue 331 4769860368001 9 2811476480285 := h4.bit (t:=9998763086) rfl
  have h19 : Residue 331 4769860368001 19 4491794119954 := h9.bit (t:=548518446637521) rfl
  have h39 : Residue 331 4769860368001 39 3563341634907 := h19.bit (t:=1400109532873489) rfl
  have h79 : Residue 331 4769860368001 79 2344213901826 := h39.bit (t:=881124450126993) rfl
  have h158 : Residue 331 4769860368001 158 1335325267829 := h79.sq (t:=1152096370447) rfl
  have h317 : Residue 331 4769860368001 317 353186714728 := h158.bit (t:=123736111004043) rfl
  have h634 : Residue 331 4769860368001 634 425952817703 := h317.sq (t:=26151888281) rfl
  have h1269 : Residue 331 4769860368001 1269 3373069956676 := h634.bit (t:=12590567884503) rfl
  have h2538 : Residue 331 4769860368001 2538 1656661394203 := h1269.sq (t:=2385311110773) rfl
  have h5076 : Residue 331 4769860368001 5076 924865126406 := h2538.sq (t:=575389374803) rfl
  have h10153 : Residue 331 4769860368001 10153 1142312783564 := h5076.bit (t:=59357983113152) rfl
  have h20307 : Residue 331 4769860368001 20307 978475118729 := h10153.bit (t:=90550823019047) rfl
  have h40615 : Residue 331 4769860368001 40615 4306204985099 := h20307.bit (t:=66438818589872) rfl
  have h81230 : Residue 331 4769860368001 81230 2363076996617 := h40615.sq (t:=3887619331184) rfl
  have h162460 : Residue 331 4769860368001 162460 520497819364 := h81230.sq (t:=1170712025325) rfl
  have h324920 : Residue 331 4769860368001 324920 1760588471640 := h162460.sq (t:=56797884856) rfl
  have h649841 : Residue 331 4769860368001 649841 643232856026 := h324920.bit (t:=215098823769574) rfl
  have h1299683 : Residue 331 4769860368001 1299683 1228067930650 := h649841.bit (t:=28711690757106) rfl
  have h2599366 : Residue 331 4769860368001 2599366 2558011890103 := h1299683.sq (t:=316183436397) rfl
  have h5198732 : Residue 331 4769860368001 5198732 1245065921087 := h2599366.sq (t:=1371827333522) rfl
  have h10397465 : Residue 331 4769860368001 10397465 3213758650832 := h5198732.bit (t:=107573926352507) rfl
  have h20794931 : Residue 331 4769860368001 20794931 3716109508958 := h10397465.bit (t:=716718880769186) rfl
  have h41589862 : Residue 331 4769860368001 41589862 4394187954779 := h20794931.sq (t:=2895151810985) rfl
  have h83179725 : Residue 331 4769860368001 83179725 847191863820 := h41589862.bit (t:=1339922212124551) rfl
  have h166359451 : Residue 331 4769860368001 166359451 352114254784 := h83179725.bit (t:=49806483541616) rfl
  have h332718902 : Residue 331 4769860368001 332718902 4581885626917 := h166359451.sq (t:=25993307739) rfl
  have h665437804 : Residue 331 4769860368001 665437804 3127642585526 := h332718902.sq (t:=4401318755363) rfl
  have h1330875609 : Residue 331 4769860368001 1330875609 3526052852173 := h665437804.bit (t:=678823023203583) rfl
  have h2661751218 : Residue 331 4769860368001 2661751218 2322616378622 := h1330875609.sq (t:=2606585467307) rfl
  have h5323502437 : Residue 331 4769860368001 5323502437 2995483187164 := h2661751218.bit (t:=374349533743440) rfl
  have h10647004875 : Residue 331 4769860368001 10647004875 2014618944252 := h5323502437.bit (t:=622667359942324) rfl
  have h21294009750 : Residue 331 4769860368001 21294009750 1631205991149 := h10647004875.sq (t:=850903208355) rfl
  have h42588019500 : Residue 331 4769860368001 42588019500 3886580092779 := h21294009750.sq (t:=557842951422) rfl
  have h85176039000 : Residue 331 4769860368001 85176039000 3232065140891 := h42588019500.sq (t:=3166865201950) rfl
  have h170352078000 : Residue 331 4769860368001 170352078000 4132864207252 := h85176039000.sq (t:=2190052594629) rfl
  have h340704156000 : Residue 331 4769860368001 340704156000 635953259896 := h170352078000.sq (t:=3580936387608) rfl
  have h681408312000 : Residue 331 4769860368001 681408312000 3445489800332 := h340704156000.sq (t:=84790018484) rfl
  have f7 : Tests 331 4769860368001 4769858184000 7 := Tests.leaf prime_7.arith (t:=681408312000) rfl
    (h681408312000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 331 4769860368001 10 475943214140 := h5.sq (t:=3309590581661) rfl
  have h21 : Residue 331 4769860368001 21 4651828513021 := h10.bit (t:=15719278422579) rfl
  have h42 : Residue 331 4769860368001 42 281375517067 := h21.sq (t:=4536717397374) rfl
  have h85 : Residue 331 4769860368001 85 4563094586328 := h42.bit (t:=5494079509531) rfl
  have h170 : Residue 331 4769860368001 170 4586836338572 := h85.sq (t:=4365291769012) rfl
  have h341 : Residue 331 4769860368001 341 208254234741 := h170.bit (t:=1459986422511163) rfl
  have h683 : Residue 331 4769860368001 683 451489617174 := h341.bit (t:=3009608540637) rfl
  have h1366 : Residue 331 4769860368001 1366 4650051180056 := h683.sq (t:=42735606220) rfl
  have h2733 : Residue 331 4769860368001 2733 4444919345744 := h1366.bit (t:=1500506198556272) rfl
  have h5467 : Residue 331 4769860368001 5467 2706017840934 := h2733.bit (t:=1371039913163482) rfl
  have h10934 : Residue 331 4769860368001 10934 2287190620453 := h5467.sq (t:=1535167067903) rfl
  have h21869 : Residue 331 4769860368001 21869 1427408693941 := h10934.bit (t:=363017072966238) rfl
  have h43739 : Residue 331 4769860368001 43739 1161751195061 := h21869.bit (t:=141390100505150) rfl
  have h87478 : Residue 331 4769860368001 87478 1991595537476 := h43739.sq (t:=282957096245) rfl
  have h174957 : Residue 331 4769860368001 174957 4671483241852 := h87478.bit (t:=275248282026804) rfl
  have h349914 : Residue 331 4769860368001 349914 4121084807631 := h174957.sq (t:=4575135118273) rfl
  have h699829 : Residue 331 4769860368001 699829 4045297673321 := h349914.bit (t:=1178542997811970) rfl
  have h1399658 : Residue 331 4769860368001 1399658 3298119621551 := h699829.sq (t:=3430799227490) rfl
  have h2799317 : Residue 331 4769860368001 2799317 124198248477 := h1399658.bit (t:=754840397373454) rfl
  have h5598635 : Residue 331 4769860368001 5598635 116710312264 := h2799317.bit (t:=1070417671835) rfl
  have h11197270 : Residue 331 4769860368001 11197270 817093488284 := h5598635.sq (t:=2855701412) rfl
  have h22394541 : Residue 331 4769860368001 22394541 4717220916969 := h11197270.bit (t:=46330376228167) rfl
  have h44789083 : Residue 331 4769860368001 44789083 829049977285 := h22394541.bit (t:=1544168750058806) rfl
  have h89578166 : Residue 331 4769860368001 89578166 4049758363648 := h44789083.sq (t:=144097271577) rfl
  have h179156332 : Residue 331 4769860368001 179156332 3175357341021 := h89578166.sq (t:=3438369582883) rfl
  have h358312664 : Residue 331 4769860368001 358312664 2735770304292 := h179156332.sq (t:=2113876186149) rfl
  have h716625328 : Residue 331 4769860368001 716625328 235328075789 := h358312664.sq (t:=1569110745475) rfl
  have h1433250656 : Residue 331 4769860368001 1433250656 1833995427830 := h716625328.sq (t:=11610256691) rfl
  have h2866501312 : Residue 331 4769860368001 2866501312 3829593230117 := h1433250656.sq (t:=705165134783) rfl
  have h5733002625 : Residue 331 4769860368001 5733002625 648999415936 := h2866501312.bit (t:=1017718388271123) rfl
  have h11466005250 : Residue 331 4769860368001 11466005250 2537609785660 := h5733002625.sq (t:=88304522436) rfl
  have h22932010500 : Residue 331 4769860368001 22932010500 1417577176044 := h11466005250.sq (t:=1350031851556) rfl
  have h45864021000 : Residue 331 4769860368001 45864021000 4214909623769 := h22932010500.sq (t:=421296410167) rfl
  have h91728042000 : Residue 331 4769860368001 91728042000 1973819193617 := h45864021000.sq (t:=3724524779744) rfl
  have h183456084000 : Residue 331 4769860368001 183456084000 3744514227059 := h91728042000.sq (t:=816787475630) rfl
  have h366912168000 : Residue 331 4769860368001 366912168000 3666450723935 := h183456084000.sq (t:=2939580137546) rfl
  have f13 : Tests 331 4769860368001 4769858184000 13 := Tests.leaf prime_13.arith (t:=366912168000) rfl
    (h366912168000.miss (by decide) (by decide) (by decide))
  have h16 : Residue 331 4769860368001 16 1181044318245 := h8.sq (t:=1027004411359) rfl
  have h33 : Residue 331 4769860368001 33 284179975208 := h16.bit (t:=96795399657067) rfl
  have h66 : Residue 331 4769860368001 66 2966825103170 := h33.sq (t:=16930948094) rfl
  have h133 : Residue 331 4769860368001 133 1612836830760 := h66.bit (t:=610810111835140) rfl
  have h266 : Residue 331 4769860368001 266 1589375158249 := h133.sq (t:=545349851351) rfl
  have h533 : Residue 331 4769860368001 533 4601188670751 := h266.bit (t:=175297276815580) rfl
  have h1066 : Residue 331 4769860368001 1066 967711141658 := h533.sq (t:=4438481538343) rfl
  have h2132 : Residue 331 4769860368001 2132 333222045118 := h1066.sq (t:=196329615846) rfl
  have h4265 : Residue 331 4769860368001 4265 931723734890 := h2132.bit (t:=7705304021954) rfl
  have h8531 : Residue 331 4769860368001 8531 2078268832668 := h4265.bit (t:=60241620496432) rfl
  have h17062 : Residue 331 4769860368001 17062 4720249411422 := h8531.sq (t:=905519450802) rfl
  have h34125 : Residue 331 4769860368001 34125 2523097533808 := h17062.bit (t:=1546152124487996) rfl
  have h68250 : Residue 331 4769860368001 68250 3219173880064 := h34125.sq (t:=1334634700800) rfl
  have h136500 : Residue 331 4769860368001 136500 25852159500 := h68250.sq (t:=2172617156596) rfl
  have h273000 : Residue 331 4769860368001 273000 4362061957918 := h136500.sq (t:=140116082) rfl
  have h546000 : Residue 331 4769860368001 546000 1983620882393 := h273000.sq (t:=3989128204331) rfl
  have h1092000 : Residue 331 4769860368001 1092000 2581478261994 := h546000.sq (t:=824919704455) rfl
  have h2184000 : Residue 331 4769860368001 2184000 4376764212013 := h1092000.sq (t:=1397112180023) rfl
  have f2184001 : Tests 331 4769860368001 4769858184000 2184001 := Tests.leaf prime_2184001.arith (t:=2184000) rfl
    (h2184000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h4769858184000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f5.pair f5)).pair ((f5.pair f7).pair (f13.pair f2184001))))

theorem hit_1578823781808331 : Preimage 720719999 1578823781808331 :=
  ray_pin (a:=2184000) (b:=330) (k:=330) prime_2184001 prime_331 (by decide) rfl rfl
    ord_331_4769860368001_4769858184000 ord_2184001_331_330 rfl rfl (by decide)

theorem ord_157_4620001_4620000 : Order 157 4620001 4620000 := by
  have h0 := Residue.one 157 4620001
  have h1 : Residue 157 4620001 1 157 := h0.bit (t:=0) rfl
  have h2 : Residue 157 4620001 2 24649 := h1.sq (t:=0) rfl
  have h4 : Residue 157 4620001 4 2353070 := h2.sq (t:=131) rfl
  have h8 : Residue 157 4620001 8 1206429 := h4.sq (t:=1198471) rfl
  have h17 : Residue 157 4620001 17 109639 := h8.bit (t:=49460798) rfl
  have h35 : Residue 157 4620001 35 4211902 := h17.bit (t:=408495) rfl
  have h70 : Residue 157 4620001 70 2997753 := h35.sq (t:=3839851) rfl
  have h140 : Residue 157 4620001 140 2023875 := h70.sq (t:=1945134) rfl
  have h281 : Residue 157 4620001 281 3617703 := h140.bit (t:=139195422) rfl
  have h563 : Residue 157 4620001 563 2147188 := h281.bit (t:=444757625) rfl
  have h1127 : Residue 157 4620001 1127 2258722 := h563.bit (t:=156674286) rfl
  have h2255 : Residue 157 4620001 2255 3111917 := h1127.bit (t:=173373671) rfl
  have h4511 : Residue 157 4620001 4511 408401 := h2255.bit (t:=329089172) rfl
  have h9023 : Residue 157 4620001 9023 1949740 := h4511.bit (t:=5668017) rfl
  have h18046 : Residue 157 4620001 18046 1404768 := h9023.sq (t:=822832) rfl
  have h36093 : Residue 157 4620001 36093 329867 := h18046.bit (t:=67060501) rfl
  have h72187 : Residue 157 4620001 72187 399442 := h36093.bit (t:=3697731) rfl
  have h144375 : Residue 157 4620001 144375 4502080 := h72187.bit (t:=5422068) rfl
  have h288750 : Residue 157 4620001 288750 3779232 := h144375.sq (t:=4387168) rfl
  have h577500 : Residue 157 4620001 577500 18354 := h288750.sq (t:=3091470) rfl
  have h1155000 : Residue 157 4620001 1155000 4229244 := h577500.sq (t:=72) rfl
  have h2310000 : Residue 157 4620001 2310000 4620000 := h1155000.sq (t:=3871536) rfl
  have h4620000 : Residue 157 4620001 4620000 1 := h2310000.sq (t:=4619999) rfl
  have f2 : Tests 157 4620001 4620000 2 := Tests.leaf primeTwo.arith (t:=2310000) rfl
    (h2310000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 157 4620001 5 4451911 := h2.bit (t:=20646) rfl
  have h11 : Residue 157 4620001 11 4511546 := h5.bit (t:=673520051) rfl
  have h23 : Residue 157 4620001 23 3663205 := h11.bit (t:=691685007) rfl
  have h46 : Residue 157 4620001 46 767465 := h23.sq (t:=2904560) rfl
  have h93 : Residue 157 4620001 93 1761443 := h46.bit (t:=20015882) rfl
  have h187 : Residue 157 4620001 187 595673 := h93.bit (t:=105437420) rfl
  have h375 : Residue 157 4620001 375 881905 := h187.bit (t:=12057948) rfl
  have h751 : Residue 157 4620001 751 1026680 := h375.bit (t:=26430245) rfl
  have h1503 : Residue 157 4620001 1503 4076619 := h751.bit (t:=35820181) rfl
  have h3007 : Residue 157 4620001 3007 4440208 := h1503.bit (t:=564752069) rfl
  have h6015 : Residue 157 4620001 6015 3648786 := h3007.bit (t:=669983662) rfl
  have h12031 : Residue 157 4620001 12031 792874 := h6015.bit (t:=452433098) rfl
  have h24062 : Residue 157 4620001 24062 1023805 := h12031.sq (t:=136071) rfl
  have h48125 : Residue 157 4620001 48125 450076 := h24062.bit (t:=35619849) rfl
  have h96250 : Residue 157 4620001 96250 4461931 := h48125.sq (t:=43845) rfl
  have h192500 : Residue 157 4620001 192500 1159492 := h96250.sq (t:=4309269) rfl
  have h385000 : Residue 157 4620001 385000 1407064 := h192500.sq (t:=291000) rfl
  have h770000 : Residue 157 4620001 770000 1591562 := h385000.sq (t:=428534) rfl
  have h1540000 : Residue 157 4620001 1540000 1591561 := h770000.sq (t:=548283) rfl
  have f3 : Tests 157 4620001 4620000 3 := Tests.leaf primeThree.arith (t:=1540000) rfl
    (h1540000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 157 4620001 3 3869893 := h1.bit (t:=0) rfl
  have h7 : Residue 157 4620001 7 890487 := h3.bit (t:=508927006) rfl
  have h14 : Residue 157 4620001 14 3985532 := h7.sq (t:=171637) rfl
  have h28 : Residue 157 4620001 28 984829 := h14.sq (t:=3438195) rfl
  have h56 : Residue 157 4620001 56 2109309 := h28.sq (t:=209932) rfl
  have h112 : Residue 157 4620001 112 3374455 := h56.sq (t:=963026) rfl
  have h225 : Residue 157 4620001 225 1284003 := h112.bit (t:=386958922) rfl
  have h451 : Residue 157 4620001 451 2403408 := h225.bit (t:=56026005) rfl
  have h902 : Residue 157 4620001 902 1244168 := h451.sq (t:=1250296) rfl
  have h1804 : Residue 157 4620001 1804 4197170 := h902.sq (t:=335054) rfl
  have h3609 : Residue 157 4620001 3609 3130449 := h1804.bit (t:=598646851) rfl
  have h7218 : Residue 157 4620001 7218 440452 := h3609.sq (t:=2121149) rfl
  have h14437 : Residue 157 4620001 14437 403158 := h7218.bit (t:=6592570) rfl
  have h28875 : Residue 157 4620001 28875 11927 := h14437.bit (t:=5523421) rfl
  have h57750 : Residue 157 4620001 57750 3653299 := h28875.sq (t:=30) rfl
  have h115500 : Residue 157 4620001 115500 2054529 := h57750.sq (t:=2888872) rfl
  have h231000 : Residue 157 4620001 231000 2398186 := h115500.sq (t:=913655) rfl
  have h462000 : Residue 157 4620001 462000 65727 := h231000.sq (t:=1244869) rfl
  have h924000 : Residue 157 4620001 924000 337594 := h462000.sq (t:=935) rfl
  have f5 : Tests 157 4620001 4620000 5 := Tests.leaf five_prime.arith (t:=924000) rfl
    (h924000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 157 4620001 10 2941985 := h5.sq (t:=4289936) rfl
  have h20 : Residue 157 4620001 20 4166790 := h10.sq (t:=1873435) rfl
  have h40 : Residue 157 4620001 40 4206063 := h20.sq (t:=3758037) rfl
  have h80 : Residue 157 4620001 80 2690757 := h40.sq (t:=3829212) rfl
  have h161 : Residue 157 4620001 161 3248228 := h80.bit (t:=246040465) rfl
  have h322 : Residue 157 4620001 322 2416222 := h161.sq (t:=2283762) rfl
  have h644 : Residue 157 4620001 644 4429621 := h322.sq (t:=1263663) rfl
  have h1289 : Residue 157 4620001 1289 2919114 := h644.bit (t:=666792523) rfl
  have h2578 : Residue 157 4620001 2578 4300576 := h1289.sq (t:=1844420) rfl
  have h5156 : Residue 157 4620001 5156 4228541 := h2578.sq (t:=4003235) rfl
  have h10312 : Residue 157 4620001 10312 118431 := h5156.sq (t:=3870250) rfl
  have h20625 : Residue 157 4620001 20625 3159840 := h10312.bit (t:=476637) rfl
  have h41250 : Residue 157 4620001 41250 4364435 := h20625.sq (t:=2161165) rfl
  have h82500 : Residue 157 4620001 82500 1026219 := h41250.sq (t:=4123006) rfl
  have h165000 : Residue 157 4620001 165000 828012 := h82500.sq (t:=227949) rfl
  have h330000 : Residue 157 4620001 330000 343745 := h165000.sq (t:=148399) rfl
  have h660000 : Residue 157 4620001 660000 4099450 := h330000.sq (t:=25575) rfl
  have f7 : Tests 157 4620001 4620000 7 := Tests.leaf prime_7.arith (t:=660000) rfl
    (h660000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 157 4620001 6 1329876 := h3.sq (t:=3241573) rfl
  have h12 : Residue 157 4620001 12 1452569 := h6.sq (t:=382807) rfl
  have h25 : Residue 157 4620001 25 1040501 := h12.bit (t:=71701976) rfl
  have h51 : Residue 157 4620001 51 1096073 := h25.bit (t:=36791084) rfl
  have h102 : Residue 157 4620001 102 201291 := h51.sq (t:=260038) rfl
  have h205 : Residue 157 4620001 205 1652005 := h102.bit (t:=1376912) rfl
  have h410 : Residue 157 4620001 410 2769307 := h205.sq (t:=590718) rfl
  have h820 : Residue 157 4620001 820 2820280 := h410.sq (t:=1659969) rfl
  have h1640 : Residue 157 4620001 1640 756760 := h820.sq (t:=1721640) rfl
  have h3281 : Residue 157 4620001 3281 4021808 := h1640.bit (t:=19461392) rfl
  have h6562 : Residue 157 4620001 6562 1927796 := h3281.sq (t:=3501068) rfl
  have h13125 : Residue 157 4620001 13125 3052581 := h6562.bit (t:=126293131) rfl
  have h26250 : Residue 157 4620001 26250 4424625 := h13125.sq (t:=2016936) rfl
  have h52500 : Residue 157 4620001 52500 1333114 := h26250.sq (t:=4237511) rfl
  have h105000 : Residue 157 4620001 105000 3292323 := h52500.sq (t:=384673) rfl
  have h210000 : Residue 157 4620001 210000 4450142 := h105000.sq (t:=2346187) rfl
  have h420000 : Residue 157 4620001 420000 173636 := h210000.sq (t:=4286528) rfl
  have f11 : Tests 157 4620001 4620000 11 := Tests.leaf prime_11.arith (t:=420000) rfl
    (h420000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h4620000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f3))).pair ((f5.pair (f5.pair f5)).pair (f5.pair (f7.pair f11))))

theorem prime_4620001 : Prime 4620001 := lucas (a:=157) (k:=4620000) (by decide) rfl ord_157_4620001_4620000

theorem ord_4620001_157_156 : Order 4620001 157 156 := by
  have h0 := Residue.one 4620001 157
  have h1 : Residue 4620001 157 1 119 := h0.bit (t:=29426) rfl
  have h2 : Residue 4620001 157 2 31 := h1.sq (t:=90) rfl
  have h4 : Residue 4620001 157 4 19 := h2.sq (t:=6) rfl
  have h9 : Residue 4620001 157 9 98 := h4.bit (t:=10623059) rfl
  have h19 : Residue 4620001 157 19 73 := h9.bit (t:=282614583) rfl
  have h39 : Residue 4620001 157 39 28 := h19.bit (t:=156815193) rfl
  have h78 : Residue 4620001 157 78 156 := h39.sq (t:=4) rfl
  have h156 : Residue 4620001 157 156 1 := h78.sq (t:=155) rfl
  have f2 : Tests 4620001 157 156 2 := Tests.leaf primeTwo.arith (t:=78) rfl
    (h78.miss (by decide) (by decide) (by decide))
  have h3 : Residue 4620001 157 3 78 := h1.bit (t:=416712319) rfl
  have h6 : Residue 4620001 157 6 118 := h3.sq (t:=38) rfl
  have h13 : Residue 4620001 157 13 135 := h6.bit (t:=409738177) rfl
  have h26 : Residue 4620001 157 26 13 := h13.sq (t:=116) rfl
  have h52 : Residue 4620001 157 52 12 := h26.sq (t:=1) rfl
  have f3 : Tests 4620001 157 156 3 := Tests.leaf primeThree.arith (t:=52) rfl
    (h52.miss (by decide) (by decide) (by decide))
  have h12 : Residue 4620001 157 12 108 := h6.sq (t:=88) rfl
  have f13 : Tests 4620001 157 156 13 := Tests.leaf prime_13.arith (t:=12) rfl
    (h12.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h156 ((f2.pair f2).pair (f3.pair f13))

theorem prime_157 : Prime 157 := lucas (a:=4620001) (k:=156) (by decide) rfl ord_4620001_157_156

theorem ord_157_21344409240001_21344404620000 : Order 157 21344409240001 21344404620000 := by
  have h0 := Residue.one 157 21344409240001
  have h1 : Residue 157 21344409240001 1 157 := h0.bit (t:=0) rfl
  have h2 : Residue 157 21344409240001 2 24649 := h1.sq (t:=0) rfl
  have h4 : Residue 157 21344409240001 4 607573201 := h2.sq (t:=0) rfl
  have h9 : Residue 157 21344409240001 9 4159742629689 := h4.bit (t:=2715268) rfl
  have h19 : Residue 157 21344409240001 19 17435259864991 := h9.bit (t:=127276561860206) rfl
  have h38 : Residue 157 21344409240001 38 21227349333096 := h19.sq (t:=14242056696985) rfl
  have h77 : Residue 157 21344409240001 77 20896870141037 := h38.bit (t:=3314416233257875) rfl
  have h155 : Residue 157 21344409240001 155 3026578773906 := h77.bit (t:=3212018227099027) rfl
  have h310 : Residue 157 21344409240001 310 19622091835644 := h155.sq (t:=429160581192) rfl
  have h621 : Residue 157 21344409240001 621 7362444891462 := h310.bit (t:=2832083939982090) rfl
  have h1242 : Residue 157 21344409240001 1242 17465468103383 := h621.sq (t:=2539568754061) rfl
  have h2484 : Residue 157 21344409240001 2484 204043611520 := h1242.sq (t:=14291450873169) rfl
  have h4969 : Residue 157 21344409240001 4969 9059466494257 := h2484.bit (t:=306239718543) rfl
  have h9939 : Residue 157 21344409240001 9939 8578893320299 := h4969.bit (t:=603699421301394) rfl
  have h19878 : Residue 157 21344409240001 19878 6828520736804 := h9939.sq (t:=3448088432597) rfl
  have h39757 : Residue 157 21344409240001 39757 11351354085221 := h19878.bit (t:=342979986178091) rfl
  have h79514 : Residue 157 21344409240001 79514 7637882770639 := h39757.sq (t:=6036861368202) rfl
  have h159028 : Residue 157 21344409240001 159028 2305797083760 := h79514.sq (t:=2733139744561) rfl
  have h318056 : Residue 157 21344409240001 318056 18592445059968 := h159028.sq (t:=249090997632) rfl
  have h636112 : Residue 157 21344409240001 636112 10343817176305 := h318056.sq (t:=16195295424719) rfl
  have h1272225 : Residue 157 21344409240001 1272225 5636588230687 := h636112.bit (t:=787004444774238) rfl
  have h2544451 : Residue 157 21344409240001 2544451 1249376520054 := h1272225.bit (t:=233694306759079) rfl
  have h5088902 : Residue 157 21344409240001 5088902 8116020429722 := h2544451.sq (t:=73131173194) rfl
  have h10177805 : Residue 157 21344409240001 10177805 7530806514431 := h5088902.bit (t:=484508919379157) rfl
  have h20355610 : Residue 157 21344409240001 20355610 7535596839695 := h10177805.sq (t:=2657044574066) rfl
  have h40711220 : Residue 157 21344409240001 40711220 20498769926409 := h20355610.sq (t:=2660425926616) rfl
  have h81422441 : Residue 157 21344409240001 81422441 16724053845490 := h40711220.bit (t:=3090801507413627) rfl
  have h162844883 : Residue 157 21344409240001 162844883 145120960041 := h81422441.bit (t:=2057304744275659) rfl
  have h325689767 : Residue 157 21344409240001 325689767 20014906687659 := h162844883.bit (t:=154908696258) rfl
  have h651379535 : Residue 157 21344409240001 651379535 21154596130680 := h325689767.bit (t:=2946609961333437) rfl
  have h1302759071 : Residue 157 21344409240001 1302759071 4262262990865 := h651379535.bit (t:=3291735947805935) rfl
  have h2605518142 : Residue 157 21344409240001 2605518142 18368174208986 := h1302759071.sq (t:=851130879239) rfl
  have h5211036284 : Residue 157 21344409240001 5211036284 337082296077 := h2605518142.sq (t:=15806941292119) rfl
  have h10422072568 : Residue 157 21344409240001 10422072568 6592937686506 := h5211036284.sq (t:=5323383423) rfl
  have h20844145136 : Residue 157 21344409240001 20844145136 16475399247161 := h10422072568.sq (t:=2036450240875) rfl
  have h41688290273 : Residue 157 21344409240001 41688290273 4381615600416 := h20844145136.bit (t:=1996583181867181) rfl
  have h83376580546 : Residue 157 21344409240001 83376580546 12822818041985 := h41688290273.sq (t:=899465291071) rfl
  have h166753161093 : Residue 157 21344409240001 166753161093 994953986777 := h83376580546.bit (t:=1209434832708548) rfl
  have h333506322187 : Residue 157 21344409240001 333506322187 6705399751943 := h166753161093.bit (t:=7281510941510) rfl
  have h667012644375 : Residue 157 21344409240001 667012644375 16508201315282 := h333506322187.bit (t:=330723352258811) rfl
  have h1334025288750 : Residue 157 21344409240001 1334025288750 21083327522721 := h667012644375.sq (t:=12767779496803) rfl
  have h2668050577500 : Residue 157 21344409240001 2668050577500 6312570724711 := h1334025288750.sq (t:=20825439319130) rfl
  have h5336101155000 : Residue 157 21344409240001 5336101155000 6939116371216 := h2668050577500.sq (t:=1866931462305) rfl
  have h10672202310000 : Residue 157 21344409240001 10672202310000 21344409240000 := h5336101155000.sq (t:=2255922638656) rfl
  have h21344404620000 : Residue 157 21344409240001 21344404620000 1 := h10672202310000.sq (t:=21344409239999) rfl
  have f2 : Tests 157 21344409240001 21344404620000 2 := Tests.leaf primeTwo.arith (t:=10672202310000) rfl
    (h10672202310000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 157 21344409240001 3 3869893 := h1.bit (t:=0) rfl
  have h6 : Residue 157 21344409240001 6 14976071831449 := h3.sq (t:=0) rfl
  have h12 : Residue 157 21344409240001 12 18879718699087 := h6.sq (t:=10507797380514) rfl
  have h25 : Residue 157 21344409240001 25 21215295112555 := h12.bit (t:=2621842213637778) rfl
  have h51 : Residue 157 21344409240001 51 10963609969148 := h25.bit (t:=3310653035150777) rfl
  have h103 : Residue 157 21344409240001 103 21293214271600 := h51.bit (t:=884143314815328) rfl
  have h207 : Residue 157 21344409240001 207 9498499878383 := h103.bit (t:=3335016308961617) rfl
  have h414 : Residue 157 21344409240001 414 5950612520031 := h207.sq (t:=4226938254658) rfl
  have h828 : Residue 157 21344409240001 828 6058903475106 := h414.sq (t:=1658972565855) rfl
  have h1656 : Residue 157 21344409240001 1656 18631059492643 := h828.sq (t:=1719902898593) rfl
  have h3313 : Residue 157 21344409240001 3313 2195724133724 := h1656.bit (t:=2553233997001769) rfl
  have h6626 : Residue 157 21344409240001 6626 18084293739944 := h3313.sq (t:=225876688232) rfl
  have h13252 : Residue 157 21344409240001 13252 5479977637833 := h6626.sq (t:=15322123765303) rfl
  have h26504 : Residue 157 21344409240001 26504 13386614720330 := h13252.sq (t:=1406933055559) rfl
  have h53009 : Residue 157 21344409240001 53009 17150361227712 := h26504.bit (t:=1318126349149588) rfl
  have h106018 : Residue 157 21344409240001 106018 16977932055597 := h53009.sq (t:=13780418419347) rfl
  have h212037 : Residue 157 21344409240001 212037 1047640129140 := h106018.bit (t:=2120240352497073) rfl
  have h424075 : Residue 157 21344409240001 424075 14319120233899 := h212037.bit (t:=8073089443301) rfl
  have h848150 : Residue 157 21344409240001 848150 17352061493340 := h424075.sq (t:=9606131608861) rfl
  have h1696300 : Residue 157 21344409240001 1696300 18559796876703 := h848150.sq (t:=14106459198897) rfl
  have h3392601 : Residue 157 21344409240001 3392601 20853963620052 := h1696300.bit (t:=2533739436322761) rfl
  have h6785203 : Residue 157 21344409240001 6785203 3319508536555 := h3392601.bit (t:=3198841608727973) rfl
  have h13570406 : Residue 157 21344409240001 13570406 21253040775073 := h6785203.sq (t:=516254012952) rfl
  have h27140813 : Residue 157 21344409240001 27140813 525048146895 := h13570406.bit (t:=3322443958319758) rfl
  have h54281627 : Residue 157 21344409240001 54281627 17404344153921 := h27140813.bit (t:=2027747027004) rfl
  have h108563255 : Residue 157 21344409240001 108563255 13224650333523 := h54281627.bit (t:=2228080297162314) rfl
  have h217126511 : Residue 157 21344409240001 217126511 11486417839658 := h108563255.bit (t:=1286423334230395) rfl
  have h434253023 : Residue 157 21344409240001 434253023 1372821897770 := h217126511.bit (t:=970475853825578) rfl
  have h868506047 : Residue 157 21344409240001 868506047 10303181612637 := h434253023.bit (t:=13862575012663) rfl
  have h1737012094 : Residue 157 21344409240001 1737012094 8951941440726 := h868506047.sq (t:=4973459333043) rfl
  have h3474024189 : Residue 157 21344409240001 3474024189 5435667838988 := h1737012094.bit (t:=589454080511944) rfl
  have h6948048378 : Residue 157 21344409240001 6948048378 16788353517600 := h3474024189.sq (t:=1384272786544) rfl
  have h13896096757 : Residue 157 21344409240001 13896096757 15632227236576 := h6948048378.bit (t:=2073154767323424) rfl
  have h27792193515 : Residue 157 21344409240001 27792193515 3083381143650 := h13896096757.bit (t:=1797451713169182) rfl
  have h55584387031 : Residue 157 21344409240001 55584387031 17872562469962 := h27792193515.bit (t:=69931032042538) rfl
  have h111168774062 : Residue 157 21344409240001 111168774062 17353794572427 := h55584387031.sq (t:=14965440629017) rfl
  have h222337548125 : Residue 157 21344409240001 222337548125 20254556074178 := h111168774062.bit (t:=2215156516167475) rfl
  have h444675096250 : Residue 157 21344409240001 444675096250 19372407855091 := h222337548125.sq (t:=19220351200593) rfl
  have h889350192500 : Residue 157 21344409240001 889350192500 987757373292 := h444675096250.sq (t:=17582598884989) rfl
  have h1778700385000 : Residue 157 21344409240001 1778700385000 16922533769949 := h889350192500.sq (t:=45710547315) rfl
  have h3557400770000 : Residue 157 21344409240001 3557400770000 1001077268245 := h1778700385000.sq (t:=13416728754356) rfl
  have h7114801540000 : Residue 157 21344409240001 7114801540000 1001077268244 := h3557400770000.sq (t:=46951671781) rfl
  have f3 : Tests 157 21344409240001 21344404620000 3 := Tests.leaf primeThree.arith (t:=7114801540000) rfl
    (h7114801540000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 157 21344409240001 7 3358261137383 := h3.bit (t:=110) rfl
  have h15 : Residue 157 21344409240001 15 2107992984664 := h7.bit (t:=82955357779509) rfl
  have h31 : Residue 157 21344409240001 31 12293823469366 := h15.bit (t:=32685402375306) rfl
  have h62 : Residue 157 21344409240001 62 9989576710761 := h31.sq (t:=7080921931195) rfl
  have h124 : Residue 157 21344409240001 124 4786558359988 := h62.sq (t:=4675305919133) rfl
  have h248 : Residue 157 21344409240001 248 11040826201316 := h124.sq (t:=1073402438828) rfl
  have h496 : Residue 157 21344409240001 496 8300742883076 := h248.sq (t:=5711090048780) rfl
  have h993 : Residue 157 21344409240001 993 18488656373496 := h496.bit (t:=506814972805336) rfl
  have h1987 : Residue 157 21344409240001 1987 14830714908770 := h993.bit (t:=2514352797147742) rfl
  have h3975 : Residue 157 21344409240001 3975 6841520140956 := h1987.bit (t:=1617855338624344) rfl
  have h7951 : Residue 157 21344409240001 7951 9782176196027 := h3975.bit (t:=344287086051925) rfl
  have h15902 : Residue 157 21344409240001 15902 4028603707874 := h7951.sq (t:=4483186676855) rfl
  have h31805 : Residue 157 21344409240001 31805 3573009931587 := h15902.bit (t:=119378085448945) rfl
  have h63611 : Residue 157 21344409240001 63611 11466967724483 := h31805.bit (t:=93903971430850) rfl
  have h127222 : Residue 157 21344409240001 127222 1623447328686 := h63611.sq (t:=6160458568603) rfl
  have h254445 : Residue 157 21344409240001 254445 20999511438329 := h127222.bit (t:=19386165637243) rfl
  have h508890 : Residue 157 21344409240001 508890 16139998177156 := h254445.sq (t:=20660186735085) rfl
  have h1017780 : Residue 157 21344409240001 1017780 1669383348293 := h508890.sq (t:=12204579580043) rfl
  have h2035561 : Residue 157 21344409240001 2035561 2909522262146 := h1017780.bit (t:=20498763632147) rfl
  have h4071122 : Residue 157 21344409240001 4071122 9051136531095 := h2035561.sq (t:=396605954221) rfl
  have h8142244 : Residue 157 21344409240001 8142244 13603822098773 := h4071122.sq (t:=3838151320252) rfl
  have h16284488 : Residue 157 21344409240001 16284488 6835423195835 := h8142244.sq (t:=8670372349694) rfl
  have h32568976 : Residue 157 21344409240001 32568976 548744695254 := h16284488.sq (t:=2189004611971) rfl
  have h65137953 : Residue 157 21344409240001 65137953 16623165483043 := h32568976.bit (t:=2214910505969) rfl
  have h130275907 : Residue 157 21344409240001 130275907 1310782704709 := h65137953.bit (t:=2032558105891584) rfl
  have h260551814 : Residue 157 21344409240001 260551814 15494677104993 := h130275907.sq (t:=80496549688) rfl
  have h521103628 : Residue 157 21344409240001 521103628 20899544451017 := h260551814.sq (t:=11248145399032) rfl
  have h1042207256 : Residue 157 21344409240001 1042207256 1053612264208 := h521103628.sq (t:=20463951630081) rfl
  have h2084414513 : Residue 157 21344409240001 2084414513 18367172714788 := h1042207256.bit (t:=8165394045660) rfl
  have h4168829027 : Residue 157 21344409240001 4168829027 16412243124993 := h2084414513.bit (t:=2481419170211215) rfl
  have h8337658054 : Residue 157 21344409240001 8337658054 19645054035310 := h4168829027.sq (t:=12619778854739) rfl
  have h16675316109 : Residue 157 21344409240001 16675316109 3473163112809 := h8337658054.bit (t:=2838716151034891) rfl
  have h33350632218 : Residue 157 21344409240001 33350632218 16017368711873 := h16675316109.sq (t:=565153238608) rfl
  have h66701264437 : Residue 157 21344409240001 66701264437 11239842949708 := h33350632218.bit (t:=1887112794646545) rfl
  have h133402528875 : Residue 157 21344409240001 133402528875 3538200057771 := h66701264437.bit (t:=929257338248677) rfl
  have h266805057750 : Residue 157 21344409240001 266805057750 4429900852151 := h133402528875.sq (t:=586517036290) rfl
  have h533610115500 : Residue 157 21344409240001 533610115500 18100842572459 := h266805057750.sq (t:=919398674342) rfl
  have h1067220231000 : Residue 157 21344409240001 1067220231000 17643619897150 := h533610115500.sq (t:=15350178969531) rfl
  have h2134440462000 : Residue 157 21344409240001 2134440462000 5445696884449 := h1067220231000.sq (t:=14584489998051) rfl
  have h4268880924000 : Residue 157 21344409240001 4268880924000 9836837166779 := h2134440462000.sq (t:=1389385586822) rfl
  have f5 : Tests 157 21344409240001 21344404620000 5 := Tests.leaf five_prime.arith (t:=4268880924000) rfl
    (h4268880924000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 157 21344409240001 5 95388992557 := h2.bit (t:=0) rfl
  have h11 : Residue 157 21344409240001 11 16298499479358 := h5.bit (t:=66928645735) rfl
  have h22 : Residue 157 21344409240001 22 9657409814827 := h11.sq (t:=12445464397337) rfl
  have h44 : Residue 157 21344409240001 44 12981283910969 := h22.sq (t:=4369554728960) rfl
  have h88 : Residue 157 21344409240001 88 7484282034085 := h44.sq (t:=7894982244876) rfl
  have h177 : Residue 157 21344409240001 177 12683945401446 := h88.bit (t:=412017633232879) rfl
  have h354 : Residue 157 21344409240001 354 10245075743430 := h177.sq (t:=7537452507486) rfl
  have h709 : Residue 157 21344409240001 709 8341684090113 := h354.bit (t:=772050769919187) rfl
  have h1419 : Residue 157 21344409240001 1419 5301383671006 := h709.bit (t:=511826762233727) rfl
  have h2839 : Residue 157 21344409240001 2839 1368699754316 := h1419.bit (t:=206725468775336) rfl
  have h5679 : Residue 157 21344409240001 5679 13762313539793 := h2839.bit (t:=13779450273599) rfl
  have h11359 : Residue 157 21344409240001 11359 19865699215352 := h5679.bit (t:=1393151699751941) rfl
  have h22718 : Residue 157 21344409240001 22718 171157345908 := h11359.sq (t:=18489432097996) rfl
  have h45436 : Residue 157 21344409240001 45436 2912438781547 := h22718.sq (t:=1372482917) rfl
  have h90873 : Residue 157 21344409240001 90873 76436070739 := h45436.bit (t:=62392031143074) rfl
  have h181746 : Residue 157 21344409240001 181746 18711589322317 := h90873.sq (t:=273723804) rfl
  have h363493 : Residue 157 21344409240001 363493 8541984742086 := h181746.bit (t:=2575353604390687) rfl
  have h726986 : Residue 157 21344409240001 726986 19448499401379 := h363493.sq (t:=3418483150017) rfl
  have h1453972 : Residue 157 21344409240001 1453972 20243156996966 := h726986.sq (t:=17720993104675) rfl
  have h2907944 : Residue 157 21344409240001 2907944 14157707109344 := h1453972.sq (t:=19198723215812) rfl
  have h5815888 : Residue 157 21344409240001 5815888 10502540891218 := h2907944.sq (t:=9390780899118) rfl
  have h11631777 : Residue 157 21344409240001 11631777 2133161515493 := h5815888.bit (t:=811342592677775) rfl
  have h23263554 : Residue 157 21344409240001 23263554 17321034865662 := h11631777.sq (t:=213188287387) rfl
  have h46527109 : Residue 157 21344409240001 46527109 1277608806988 := h23263554.bit (t:=2206801066017320) rfl
  have h93054219 : Residue 157 21344409240001 93054219 3041595382219 := h46527109.bit (t:=12006358504389) rfl
  have h186108438 : Residue 157 21344409240001 186108438 6170811750145 := h93054219.sq (t:=433429773816) rfl
  have h372216877 : Residue 157 21344409240001 372216877 840376658686 := h186108438.bit (t:=280091615782239) rfl
  have h744433754 : Residue 157 21344409240001 744433754 5862543556541 := h372216877.sq (t:=33087490055) rfl
  have h1488867509 : Residue 157 21344409240001 1488867509 3393295631350 := h744433754.bit (t:=252806175183567) rfl
  have h2977735019 : Residue 157 21344409240001 2977735019 10592898777714 := h1488867509.bit (t:=84695221714786) rfl
  have h5955470039 : Residue 157 21344409240001 5955470039 875181702001 := h2977735019.bit (t:=825363307587971) rfl
  have h11910940078 : Residue 157 21344409240001 11910940078 11371564256196 := h5955470039.sq (t:=35884947805) rfl
  have h23821880156 : Residue 157 21344409240001 23821880156 7270797995876 := h11910940078.sq (t:=6058376794540) rfl
  have h47643760312 : Residue 157 21344409240001 47643760312 4549883126392 := h23821880156.sq (t:=2476737720984) rfl
  have h95287520625 : Residue 157 21344409240001 95287520625 2826505911637 := h47643760312.bit (t:=152270577661611) rfl
  have h190575041250 : Residue 157 21344409240001 190575041250 412339453685 := h95287520625.sq (t:=374296406084) rfl
  have h381150082500 : Residue 157 21344409240001 381150082500 16086290108099 := h190575041250.sq (t:=7965731126) rfl
  have h762300165000 : Residue 157 21344409240001 762300165000 3532278032574 := h381150082500.sq (t:=12123489881227) rfl
  have h1524600330000 : Residue 157 21344409240001 1524600330000 15781152219578 := h762300165000.sq (t:=584555325898) rfl
  have h3049200660000 : Residue 157 21344409240001 3049200660000 21004584545895 := h1524600330000.sq (t:=11667915592189) rfl
  have f7 : Tests 157 21344409240001 21344404620000 7 := Tests.leaf prime_7.arith (t:=3049200660000) rfl
    (h3049200660000.miss (by decide) (by decide) (by decide))
  have h14 : Residue 157 21344409240001 14 15375963293661 := h7.sq (t:=528378075028) rfl
  have h28 : Residue 157 21344409240001 28 14762304040132 := h14.sq (t:=11076448382789) rfl
  have h56 : Residue 157 21344409240001 56 11661087913353 := h28.sq (t:=10209962624071) rfl
  have h112 : Residue 157 21344409240001 112 15659321203917 := h56.sq (t:=6370800418692) rfl
  have h225 : Residue 157 21344409240001 225 2712579431141 := h112.bit (t:=1803687843322432) rfl
  have h451 : Residue 157 21344409240001 451 4896260983204 := h225.bit (t:=54122823112113) rfl
  have h903 : Residue 157 21344409240001 903 11908354171899 := h451.bit (t:=176337480289813) rfl
  have h1807 : Residue 157 21344409240001 1807 20189738237169 := h903.bit (t:=1043083315436388) rfl
  have h3614 : Residue 157 21344409240001 3614 2339857407948 := h1807.sq (t:=19097531606613) rfl
  have h7228 : Residue 157 21344409240001 7228 2387809713585 := h3614.sq (t:=256504297119) rfl
  have h14457 : Residue 157 21344409240001 14457 4371187005355 := h7228.bit (t:=41938697893970) rfl
  have h28914 : Residue 157 21344409240001 28914 21145915528136 := h14457.sq (t:=895188787889) rfl
  have h57828 : Residue 157 21344409240001 57828 12129173513136 := h28914.sq (t:=20949267721360) rfl
  have h115656 : Residue 157 21344409240001 115656 1358410767588 := h57828.sq (t:=6892523866908) rfl
  have h231313 : Residue 157 21344409240001 231313 19152225441644 := h115656.bit (t:=13573059224164) rfl
  have h462627 : Residue 157 21344409240001 462627 17100157785841 := h231313.bit (t:=2698074911943711) rfl
  have h925255 : Residue 157 21344409240001 925255 18584505950694 := h462627.bit (t:=2150877857662423) rfl
  have h1850510 : Residue 157 21344409240001 1850510 5613102761832 := h925255.sq (t:=16181467359804) rfl
  have h3701020 : Residue 157 21344409240001 3701020 88733935568 := h1850510.sq (t:=1476120620656) rfl
  have h7402040 : Residue 157 21344409240001 7402040 8607246313927 := h3701020.sq (t:=368888697) rfl
  have h14804080 : Residue 157 21344409240001 14804080 13956583761293 := h7402040.sq (t:=3470917760036) rfl
  have h29608160 : Residue 157 21344409240001 29608160 2682162403107 := h14804080.sq (t:=9125866548742) rfl
  have h59216321 : Residue 157 21344409240001 59216321 10903202414221 := h29608160.bit (t:=52915835097272) rfl
  have h118432642 : Residue 157 21344409240001 118432642 12867822421447 := h59216321.sq (t:=5569600055394) rfl
  have h236865285 : Residue 157 21344409240001 236865285 14772180431910 := h118432642.bit (t:=1217939262936103) rfl
  have h473730571 : Residue 157 21344409240001 473730571 12154101198891 := h236865285.bit (t:=1605109704592809) rfl
  have h947461142 : Residue 157 21344409240001 947461142 7496799998165 := h473730571.sq (t:=6920883791716) rfl
  have h1894922285 : Residue 157 21344409240001 1894922285 9485202353991 := h947461142.bit (t:=413397040140334) rfl
  have h3789844570 : Residue 157 21344409240001 3789844570 7765700422057 := h1894922285.sq (t:=4215111446024) rfl
  have h7579689140 : Residue 157 21344409240001 7579689140 13451306621504 := h3789844570.sq (t:=2825381689745) rfl
  have h15159378281 : Residue 157 21344409240001 15159378281 1394601893368 := h7579689140.bit (t:=1330897037403144) rfl
  have h30318756562 : Residue 157 21344409240001 30318756562 2009947987258 := h15159378281.sq (t:=91120556166) rfl
  have h60637513125 : Residue 157 21344409240001 60637513125 18232167098936 := h30318756562.bit (t:=29715644315612) rfl
  have h121275026250 : Residue 157 21344409240001 121275026250 19988360211108 := h60637513125.sq (t:=15573723000988) rfl
  have h242550052500 : Residue 157 21344409240001 242550052500 3872583191335 := h121275026250.sq (t:=18718463436329) rfl
  have h485100105000 : Residue 157 21344409240001 485100105000 745297233642 := h242550052500.sq (t:=702614928583) rfl
  have h970200210000 : Residue 157 21344409240001 970200210000 1036460094483 := h485100105000.sq (t:=26024049681) rfl
  have h1940400420000 : Residue 157 21344409240001 1940400420000 14540002640822 := h970200210000.sq (t:=50329316467) rfl
  have f11 : Tests 157 21344409240001 21344404620000 11 := Tests.leaf prime_11.arith (t:=1940400420000) rfl
    (h1940400420000.miss (by decide) (by decide) (by decide))
  have h8 : Residue 157 21344409240001 8 14981176809107 := h4.sq (t:=17294) rfl
  have h17 : Residue 157 21344409240001 17 7626988820502 := h8.bit (t:=1650849081918991) rfl
  have h35 : Residue 157 21344409240001 35 19599596154237 := h17.bit (t:=427879749530391) rfl
  have h70 : Residue 157 21344409240001 70 13799936744751 := h35.sq (t:=17997413987418) rfl
  have h140 : Residue 157 21344409240001 140 4896325283685 := h70.sq (t:=8922160928316) rfl
  have h281 : Residue 157 21344409240001 281 1351099810148 := h140.bit (t:=176342111848177) rfl
  have h563 : Residue 157 21344409240001 563 4138562082980 := h281.bit (t:=13427352155948) rfl
  have h1127 : Residue 157 21344409240001 1127 17633331015459 := h563.bit (t:=125983729967341) rfl
  have h2255 : Residue 157 21344409240001 2255 3990136275582 := h1127.bit (t:=2287095154291335) rfl
  have h4511 : Residue 157 21344409240001 4511 18962942352933 := h2255.bit (t:=117109188126735) rfl
  have h9023 : Residue 157 21344409240001 9023 5286595174024 := h4511.bit (t:=2645007835356749) rfl
  have h18046 : Residue 157 21344409240001 18046 4293493074095 := h9023.sq (t:=1309386838481) rfl
  have h36093 : Residue 157 21344409240001 36093 1982816979048 := h18046.bit (t:=135592930377877) rfl
  have h72187 : Residue 157 21344409240001 72187 19121140418216 := h36093.bit (t:=28918833551512) rfl
  have h144375 : Residue 157 21344409240001 144375 6983810533726 := h72187.bit (t:=2689323797383266) rfl
  have h288750 : Residue 157 21344409240001 288750 8170022787634 := h144375.sq (t:=2285076575442) rfl
  have h577500 : Residue 157 21344409240001 577500 17800115431192 := h288750.sq (t:=3127248526764) rfl
  have h1155000 : Residue 157 21344409240001 1155000 11581256416008 := h577500.sq (t:=14844360684856) rfl
  have h2310000 : Residue 157 21344409240001 2310000 11803557394881 := h1155000.sq (t:=6283870341183) rfl
  have h4620000 : Residue 157 21344409240001 4620000 19081703690239 := h2310000.sq (t:=6527422033922) rfl
  have f4620001 : Tests 157 21344409240001 21344404620000 4620001 := Tests.leaf prime_4620001.arith (t:=4620000) rfl
    (h4620000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h21344404620000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f3))).pair ((f5.pair (f5.pair f5)).pair ((f5.pair f7).pair (f11.pair f4620001))))

theorem hit_3351072250680157 : Preimage 720719999 3351072250680157 :=
  ray_pin (a:=4620000) (b:=156) (k:=156) prime_4620001 prime_157 (by decide) rfl rfl
    ord_157_21344409240001_21344404620000 ord_4620001_157_156 rfl rfl (by decide)

theorem ord_113_6435001_6435000 : Order 113 6435001 6435000 := by
  have h0 := Residue.one 113 6435001
  have h1 : Residue 113 6435001 1 113 := h0.bit (t:=0) rfl
  have h3 : Residue 113 6435001 3 1442897 := h1.bit (t:=0) rfl
  have h6 : Residue 113 6435001 6 3704074 := h3.sq (t:=323535) rfl
  have h12 : Residue 113 6435001 12 2040361 := h6.sq (t:=2132115) rfl
  have h24 : Residue 113 6435001 24 593379 := h12.sq (t:=646942) rfl
  have h49 : Residue 113 6435001 49 4625506 := h24.bit (t:=6182927) rfl
  have h98 : Residue 113 6435001 98 2076203 := h49.sq (t:=3324833) rfl
  have h196 : Residue 113 6435001 196 4777339 := h98.sq (t:=669870) rfl
  have h392 : Residue 113 6435001 392 1354229 := h196.sq (t:=3546692) rfl
  have h785 : Residue 113 6435001 785 2482520 := h392.bit (t:=32204313) rfl
  have h1571 : Residue 113 6435001 1571 2898255 := h785.bit (t:=108221945) rfl
  have h3142 : Residue 113 6435001 3142 4969683 := h1571.sq (t:=1305342) rfl
  have h6284 : Residue 113 6435001 6284 2927456 := h3142.sq (t:=3838033) rfl
  have h12568 : Residue 113 6435001 12568 5870158 := h6284.sq (t:=1331778) rfl
  have h25136 : Residue 113 6435001 25136 265069 := h12568.sq (t:=5354895) rfl
  have h50273 : Residue 113 6435001 50273 2234185 := h25136.bit (t:=1233808) rfl
  have h100546 : Residue 113 6435001 100546 3818533 := h50273.sq (t:=775692) rfl
  have h201093 : Residue 113 6435001 201093 5892154 := h100546.bit (t:=256048903) rfl
  have h402187 : Residue 113 6435001 402187 2726523 := h201093.bit (t:=609646385) rfl
  have h804375 : Residue 113 6435001 804375 5905411 := h402187.bit (t:=130541366) rfl
  have h1608750 : Residue 113 6435001 1608750 2484516 := h804375.sq (t:=5419405) rfl
  have h3217500 : Residue 113 6435001 3217500 6435000 := h1608750.sq (t:=959256) rfl
  have h6435000 : Residue 113 6435001 6435000 1 := h3217500.sq (t:=6434999) rfl
  have f2 : Tests 113 6435001 6435000 2 := Tests.leaf primeTwo.arith (t:=3217500) rfl
    (h3217500.miss (by decide) (by decide) (by decide))
  have h2 : Residue 113 6435001 2 12769 := h1.sq (t:=0) rfl
  have h4 : Residue 113 6435001 4 2172336 := h2.sq (t:=25) rfl
  have h8 : Residue 113 6435001 8 63556 := h4.sq (t:=733340) rfl
  have h16 : Residue 113 6435001 16 4619509 := h8.sq (t:=627) rfl
  have h32 : Residue 113 6435001 32 3689864 := h16.sq (t:=3316217) rfl
  have h65 : Residue 113 6435001 65 4206032 := h32.bit (t:=239084016) rfl
  have h130 : Residue 113 6435001 130 5840887 := h65.sq (t:=2749137) rfl
  have h261 : Residue 113 6435001 261 2596294 := h130.bit (t:=599083603) rfl
  have h523 : Residue 113 6435001 523 177381 := h261.bit (t:=118368887) rfl
  have h1047 : Residue 113 6435001 1047 6022679 := h523.bit (t:=552514) rfl
  have h2094 : Residue 113 6435001 2094 3140265 := h1047.sq (t:=5636776) rfl
  have h4189 : Residue 113 6435001 4189 604506 := h2094.bit (t:=173165919) rfl
  have h8378 : Residue 113 6435001 8378 3102249 := h4189.sq (t:=56787) rfl
  have h16757 : Residue 113 6435001 16757 3040504 := h8378.bit (t:=168998609) rfl
  have h33515 : Residue 113 6435001 33515 6200513 := h16757.bit (t:=162338295) rfl
  have h67031 : Residue 113 6435001 67031 5001731 := h33515.bit (t:=675126366) rfl
  have h134062 : Residue 113 6435001 134062 4653668 := h67031.sq (t:=3887693) rfl
  have h268125 : Residue 113 6435001 268125 3362310 := h134062.bit (t:=380295002) rfl
  have h536250 : Residue 113 6435001 536250 2949282 := h268125.sq (t:=1756818) rfl
  have h1072500 : Residue 113 6435001 1072500 2678813 := h536250.sq (t:=1351711) rfl
  have h2145000 : Residue 113 6435001 2145000 2678812 := h1072500.sq (t:=1115157) rfl
  have f3 : Tests 113 6435001 6435000 3 := Tests.leaf primeThree.arith (t:=2145000) rfl
    (h2145000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 113 6435001 9 746827 := h4.bit (t:=82867421) rfl
  have h19 : Residue 113 6435001 19 5116758 := h9.bit (t:=9794219) rfl
  have h39 : Residue 113 6435001 39 5316018 := h19.bit (t:=459747714) rfl
  have h78 : Residue 113 6435001 78 459709 := h39.sq (t:=4391615) rfl
  have h157 : Residue 113 6435001 157 4662912 := h78.bit (t:=3711041) rfl
  have h314 : Residue 113 6435001 314 6065919 := h157.sq (t:=3378825) rfl
  have h628 : Residue 113 6435001 628 5421556 := h314.sq (t:=5718005) rfl
  have h1256 : Residue 113 6435001 1256 5998419 := h628.sq (t:=4567717) rfl
  have h2513 : Residue 113 6435001 2513 2740768 := h1256.bit (t:=631834625) rfl
  have h5027 : Residue 113 6435001 5027 5456129 := h2513.bit (t:=131908983) rfl
  have h10054 : Residue 113 6435001 10054 5873482 := h5027.sq (t:=4626159) rfl
  have h20109 : Residue 113 6435001 20109 4704995 := h10054.bit (t:=605788617) rfl
  have h40218 : Residue 113 6435001 40218 1794936 := h20109.sq (t:=3440089) rfl
  have h80437 : Residue 113 6435001 80437 4047432 := h40218.bit (t:=56575416) rfl
  have h160875 : Residue 113 6435001 160875 371239 := h80437.bit (t:=287666273) rfl
  have h321750 : Residue 113 6435001 321750 6413705 := h160875.sq (t:=21416) rfl
  have h643500 : Residue 113 6435001 643500 3069546 := h321750.sq (t:=6392479) rfl
  have h1287000 : Residue 113 6435001 1287000 3486919 := h643500.sq (t:=1464197) rfl
  have f5 : Tests 113 6435001 6435000 5 := Tests.leaf five_prime.arith (t:=1287000) rfl
    (h1287000.miss (by decide) (by decide) (by decide))
  have h17 : Residue 113 6435001 17 769436 := h8.bit (t:=70932) rfl
  have h35 : Residue 113 6435001 35 5528644 := h17.bit (t:=10396204) rfl
  have h71 : Residue 113 6435001 71 1038319 := h35.bit (t:=536743849) rfl
  have h142 : Residue 113 6435001 142 5583224 := h71.sq (t:=167537) rfl
  have h285 : Residue 113 6435001 285 2053019 := h142.bit (t:=547393869) rfl
  have h571 : Residue 113 6435001 571 2973472 := h285.bit (t:=74014321) rfl
  have h1142 : Residue 113 6435001 1142 5235809 := h571.sq (t:=1373975) rfl
  have h2285 : Residue 113 6435001 2285 340964 := h1142.bit (t:=481390389) rfl
  have h4570 : Residue 113 6435001 4570 1721230 := h2285.sq (t:=18066) rfl
  have h9140 : Residue 113 6435001 9140 3297507 := h4570.sq (t:=460393) rfl
  have h18281 : Residue 113 6435001 18281 2498621 := h9140.bit (t:=190941916) rfl
  have h36562 : Residue 113 6435001 36562 4066462 := h18281.sq (t:=970179) rfl
  have h73125 : Residue 113 6435001 73125 1433472 := h36562.bit (t:=290377700) rfl
  have h146250 : Residue 113 6435001 146250 4585462 := h73125.sq (t:=319322) rfl
  have h292500 : Residue 113 6435001 292500 5895930 := h146250.sq (t:=3267514) rfl
  have h585000 : Residue 113 6435001 585000 5767883 := h292500.sq (t:=5402017) rfl
  have f11 : Tests 113 6435001 6435000 11 := Tests.leaf prime_11.arith (t:=585000) rfl
    (h585000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 113 6435001 7 285297 := h3.bit (t:=36559520) rfl
  have h15 : Residue 113 6435001 15 4938315 := h7.bit (t:=1429302) rfl
  have h30 : Residue 113 6435001 30 89489 := h15.sq (t:=3789736) rfl
  have h60 : Residue 113 6435001 60 3139877 := h30.sq (t:=1244) rfl
  have h120 : Residue 113 6435001 120 638066 := h60.sq (t:=1532063) rfl
  have h241 : Residue 113 6435001 241 85969 := h120.bit (t:=7149259) rfl
  have h483 : Residue 113 6435001 483 4727812 := h241.bit (t:=129781) rfl
  have h966 : Residue 113 6435001 966 5108809 := h483.sq (t:=3473535) rfl
  have h1933 : Residue 113 6435001 1933 2062986 := h966.bit (t:=458320367) rfl
  have h3867 : Residue 113 6435001 3867 3930433 := h1933.bit (t:=74734715) rfl
  have h7734 : Residue 113 6435001 7734 2586821 := h3867.sq (t:=2400668) rfl
  have h15468 : Residue 113 6435001 15468 1176159 := h7734.sq (t:=1039882) rfl
  have h30937 : Residue 113 6435001 30937 443830 := h15468.bit (t:=24291923) rfl
  have h61875 : Residue 113 6435001 61875 826600 := h30937.bit (t:=3459100) rfl
  have h123750 : Residue 113 6435001 123750 5588821 := h61875.sq (t:=106179) rfl
  have h247500 : Residue 113 6435001 247500 4466131 := h123750.sq (t:=4853910) rfl
  have h495000 : Residue 113 6435001 495000 4474500 := h247500.sq (t:=3099661) rfl
  have f13 : Tests 113 6435001 6435000 13 := Tests.leaf prime_13.arith (t:=495000) rfl
    (h495000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h6435000 (((f2.pair f2).pair (f2.pair (f3.pair f3))).pair ((f5.pair (f5.pair f5)).pair (f5.pair (f11.pair f13))))

theorem prime_6435001 : Prime 6435001 := lucas (a:=113) (k:=6435000) (by decide) rfl ord_113_6435001_6435000

theorem ord_6435001_113_112 : Order 6435001 113 112 := by
  have h0 := Residue.one 6435001 113
  have h1 : Residue 6435001 113 1 103 := h0.bit (t:=56946) rfl
  have h3 : Residue 6435001 113 3 17 := h1.bit (t:=604149784) rfl
  have h7 : Residue 6435001 113 7 48 := h3.bit (t:=16457657) rfl
  have h14 : Residue 6435001 113 14 44 := h7.sq (t:=20) rfl
  have h28 : Residue 6435001 113 28 15 := h14.sq (t:=17) rfl
  have h56 : Residue 6435001 113 56 112 := h28.sq (t:=1) rfl
  have h112 : Residue 6435001 113 112 1 := h56.sq (t:=111) rfl
  have f2 : Tests 6435001 113 112 2 := Tests.leaf primeTwo.arith (t:=56) rfl
    (h56.miss (by decide) (by decide) (by decide))
  have h2 : Residue 6435001 113 2 100 := h1.sq (t:=93) rfl
  have h4 : Residue 6435001 113 4 56 := h2.sq (t:=88) rfl
  have h8 : Residue 6435001 113 8 85 := h4.sq (t:=27) rfl
  have h16 : Residue 6435001 113 16 106 := h8.sq (t:=63) rfl
  have f7 : Tests 6435001 113 112 7 := Tests.leaf prime_7.arith (t:=16) rfl
    (h16.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h112 ((f2.pair f2).pair (f2.pair (f2.pair f7)))

theorem prime_113 : Prime 113 := lucas (a:=6435001) (k:=112) (by decide) rfl ord_6435001_113_112

theorem ord_113_41409237870001_41409231435000 : Order 113 41409237870001 41409231435000 := by
  have h0 := Residue.one 113 41409237870001
  have h1 : Residue 113 41409237870001 1 113 := h0.bit (t:=0) rfl
  have h2 : Residue 113 41409237870001 2 12769 := h1.sq (t:=0) rfl
  have h4 : Residue 113 41409237870001 4 163047361 := h2.sq (t:=0) rfl
  have h9 : Residue 113 41409237870001 9 8776705045728 := h4.bit (t:=72545) rfl
  have h18 : Residue 113 41409237870001 18 23515736325603 := h9.sq (t:=1860226254381) rfl
  have h37 : Residue 113 41409237870001 37 27024600803892 := h18.bit (t:=1509031723883925) rfl
  have h75 : Residue 113 41409237870001 75 5709525919928 := h37.bit (t:=1992965500886104) rfl
  have h150 : Residue 113 41409237870001 150 5446747845826 := h75.sq (t:=787232219358) rfl
  have h301 : Residue 113 41409237870001 301 21563826584887 := h150.bit (t:=80957249862301) rfl
  have h602 : Residue 113 41409237870001 602 25381007352865 := h301.sq (t:=11229344969904) rfl
  have h1205 : Residue 113 41409237870001 1205 33068779402502 := h602.bit (t:=1757919225616923) rfl
  have h2410 : Residue 113 41409237870001 2410 29028023474578 := h1205.sq (t:=26408217765426) rfl
  have h4820 : Residue 113 41409237870001 4820 583495034755 := h2410.sq (t:=20348748013329) rfl
  have h9641 : Residue 113 41409237870001 9641 12983315516526 := h4820.bit (t:=929085186299) rfl
  have h19282 : Residue 113 41409237870001 19282 17385600872710 := h9641.sq (t:=4070745815966) rfl
  have h38565 : Residue 113 41409237870001 38565 31941926777263 := h19282.bit (t:=824822722116037) rfl
  have h77130 : Residue 113 41409237870001 77130 26951989918829 := h38565.sq (t:=24639108052340) rfl
  have h154261 : Residue 113 41409237870001 154261 13556761137600 := h77130.bit (t:=1982270313782633) rfl
  have h308522 : Residue 113 41409237870001 308522 23246445246023 := h154261.sq (t:=4438279523977) rfl
  have h617045 : Residue 113 41409237870001 617045 1373159757118 := h308522.bit (t:=1474668180680659) rfl
  have h1234091 : Residue 113 41409237870001 1234091 13309601080223 := h617045.bit (t:=5145449739189) rfl
  have h2468182 : Residue 113 41409237870001 2468182 34101033051582 := h1234091.sq (t:=4277921788147) rfl
  have h4936365 : Residue 113 41409237870001 4936365 17948208423666 := h2468182.bit (t:=3173337597964146) rfl
  have h9872730 : Residue 113 41409237870001 9872730 8001899172002 := h4936365.sq (t:=7779379727554) rfl
  have h19745460 : Residue 113 41409237870001 19745460 38381784274386 := h9872730.sq (t:=1546282753618) rfl
  have h39490920 : Residue 113 41409237870001 39490920 32288130915482 := h19745460.sq (t:=35575669581514) rfl
  have h78981840 : Residue 113 41409237870001 78981840 1488678432447 := h39490920.sq (t:=25176106869877) rfl
  have h157963681 : Residue 113 41409237870001 157963681 35013433779318 := h78981840.bit (t:=6047599173099) rfl
  have h315927363 : Residue 113 41409237870001 315927363 8567011926170 := h157963681.bit (t:=3345419735132842) rfl
  have h631854727 : Residue 113 41409237870001 631854727 21634331141637 := h315927363.bit (t:=200281091234063) rfl
  have h1263709455 : Residue 113 41409237870001 1263709455 6717267501640 := h631854727.bit (t:=1277227179402257) rfl
  have h2527418910 : Residue 113 41409237870001 2527418910 13093818394244 := h1263709455.sq (t:=1089652575356) rfl
  have h5054837821 : Residue 113 41409237870001 5054837821 5504111748360 := h2527418910.bit (t:=467857754755208) rfl
  have h10109675643 : Residue 113 41409237870001 10109675643 33804868901485 := h5054837821.bit (t:=82671475973315) rfl
  have h20219351286 : Residue 113 41409237870001 20219351286 37236356175618 := h10109675643.sq (t:=27596961939607) rfl
  have h40438702573 : Residue 113 41409237870001 40438702573 25830710252096 := h20219351286.bit (t:=3783690090885316) rfl
  have h80877405146 : Residue 113 41409237870001 80877405146 4728451074820 := h40438702573.sq (t:=16112964798396) rfl
  have h161754810292 : Residue 113 41409237870001 161754810292 20318882014232 := h80877405146.sq (t:=539933858168) rfl
  have h323509620585 : Residue 113 41409237870001 323509620585 20457628165920 := h161754810292.bit (t:=1126628732924192) rfl
  have h647019241171 : Residue 113 41409237870001 647019241171 24200534154537 := h323509620585.bit (t:=1142067485478663) rfl
  have h1294038482343 : Residue 113 41409237870001 1294038482343 17443125748126 := h647019241171.bit (t:=1598199938815571) rfl
  have h2588076964687 : Residue 113 41409237870001 2588076964687 7361271622420 := h1294038482343.bit (t:=830290042059568) rfl
  have h5176153929375 : Residue 113 41409237870001 5176153929375 9902133964203 := h2588076964687.bit (t:=147872321818997) rfl
  have h10352307858750 : Residue 113 41409237870001 10352307858750 30644281621641 := h5176153929375.sq (t:=2367883643568) rfl
  have h20704615717500 : Residue 113 41409237870001 20704615717500 41409237870000 := h10352307858750.sq (t:=22677838192881) rfl
  have h41409231435000 : Residue 113 41409237870001 41409231435000 1 := h20704615717500.sq (t:=41409237869999) rfl
  have f2 : Tests 113 41409237870001 41409231435000 2 := Tests.leaf primeTwo.arith (t:=20704615717500) rfl
    (h20704615717500.miss (by decide) (by decide) (by decide))
  have h3 : Residue 113 41409237870001 3 1442897 := h1.bit (t:=0) rfl
  have h6 : Residue 113 41409237870001 6 2081951752609 := h3.sq (t:=0) rfl
  have h12 : Residue 113 41409237870001 12 25436486348194 := h6.sq (t:=104675268687) rfl
  have h25 : Residue 113 41409237870001 25 28114991825890 := h12.bit (t:=1765612709278978) rfl
  have h50 : Residue 113 41409237870001 50 36948831243950 := h25.sq (t:=19088802548150) rfl
  have h100 : Residue 113 41409237870001 100 4307968166446 := h50.sq (t:=32968878456054) rfl
  have h200 : Residue 113 41409237870001 200 35843588181262 := h100.sq (t:=448175109654) rfl
  have h401 : Residue 113 41409237870001 401 27610033139818 := h200.bit (t:=3505937453008954) rfl
  have h803 : Residue 113 41409237870001 803 19667758814259 := h401.bit (t:=2080247754338753) rfl
  have h1606 : Residue 113 41409237870001 1606 3054557195857 := h803.sq (t:=9341411643224) rfl
  have h3213 : Residue 113 41409237870001 3213 18134243034058 := h1606.bit (t:=25461133218679) rfl
  have h6427 : Residue 113 41409237870001 6427 38435896527780 := h3213.bit (t:=897387611284352) rfl
  have h12855 : Residue 113 41409237870001 12855 32289650927279 := h6427.bit (t:=4031393926111921) rfl
  have h25710 : Residue 113 41409237870001 25710 24902346342800 := h12855.sq (t:=25178477331041) rfl
  have h51420 : Residue 113 41409237870001 51420 26484461240790 := h25710.sq (t:=14975567899210) rfl
  have h102840 : Residue 113 41409237870001 102840 11330274613110 := h51420.sq (t:=16938893910990) rfl
  have h205681 : Residue 113 41409237870001 205681 9872020959337 := h102840.bit (t:=350317697777963) rfl
  have h411363 : Residue 113 41409237870001 411363 16529284119651 := h205681.bit (t:=265945927051646) rfl
  have h822727 : Residue 113 41409237870001 822727 40312597432424 := h411363.bit (t:=745571495021089) rfl
  have h1645455 : Residue 113 41409237870001 1645455 7823966254701 := h822727.bit (t:=4434684922337987) rfl
  have h3290910 : Residue 113 41409237870001 3290910 9774482874322 := h1645455.sq (t:=1478279995079) rfl
  have h6581820 : Residue 113 41409237870001 6581820 15338465127982 := h3290910.sq (t:=2307227091702) rfl
  have h13163640 : Residue 113 41409237870001 13163640 37930035774163 := h6581820.sq (t:=5681546548161) rfl
  have h26327280 : Residue 113 41409237870001 26327280 2301918766073 := h13163640.sq (t:=34743156064496) rfl
  have h52654560 : Residue 113 41409237870001 52654560 7967467691557 := h26327280.sq (t:=127962509772) rfl
  have h105309121 : Residue 113 41409237870001 105309121 19956062956791 := h52654560.bit (t:=173229490543346) rfl
  have h210618242 : Residue 113 41409237870001 210618242 14198783280547 := h105309121.sq (t:=9617285157134) rfl
  have h421236485 : Residue 113 41409237870001 421236485 16401072751699 := h210618242.bit (t:=550152976558918) rfl
  have h842472970 : Residue 113 41409237870001 842472970 17805535993621 := h421236485.sq (t:=6496018792980) rfl
  have h1684945940 : Residue 113 41409237870001 1684945940 27353176924694 := h842472970.sq (t:=7656192876947) rfl
  have h3369891881 : Residue 113 41409237870001 3369891881 26244323203308 := h1684945940.bit (t:=2041722689877560) rfl
  have h6739783762 : Residue 113 41409237870001 6739783762 20271780613751 := h3369891881.sq (t:=16633112219113) rfl
  have h13479567524 : Residue 113 41409237870001 13479567524 5556042654833 := h6739783762.sq (t:=9923995475168) rfl
  have h26959135048 : Residue 113 41409237870001 26959135048 39450379388031 := h13479567524.sq (t:=745476409858) rfl
  have h53918270097 : Residue 113 41409237870001 53918270097 33614392929048 := h26959135048.bit (t:=4247012842357545) rfl
  have h107836540195 : Residue 113 41409237870001 107836540195 24723671166807 := h53918270097.bit (t:=3083413366735545) rfl
  have h215673080390 : Residue 113 41409237870001 215673080390 9804682988027 := h107836540195.sq (t:=14761438447222) rfl
  have h431346160781 : Residue 113 41409237870001 431346160781 9113312067267 := h215673080390.bit (t:=262330217091110) rfl
  have h862692321562 : Residue 113 41409237870001 862692321562 14552769412835 := h431346160781.sq (t:=2005650456454) rfl
  have h1725384643125 : Residue 113 41409237870001 1725384643125 4269111725730 := h862692321562.bit (t:=577926357930695) rfl
  have h3450769286250 : Residue 113 41409237870001 3450769286250 29175911383222 := h1725384643125.sq (t:=440126789678) rfl
  have h6901538572500 : Residue 113 41409237870001 6901538572500 7451032421704 := h3450769286250.sq (t:=20556616079580) rfl
  have h13803077145000 : Residue 113 41409237870001 13803077145000 7451032421703 := h6901538572500.sq (t:=1340712531913) rfl
  have f3 : Tests 113 41409237870001 41409231435000 3 := Tests.leaf primeThree.arith (t:=13803077145000) rfl
    (h13803077145000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 113 41409237870001 7 28214358694812 := h3.bit (t:=5) rfl
  have h15 : Residue 113 41409237870001 15 21450269961689 := h7.bit (t:=2172308855662183) rfl
  have h30 : Residue 113 41409237870001 30 27594539202684 := h15.sq (t:=11111387340037) rfl
  have h60 : Residue 113 41409237870001 60 18447130416563 := h30.sq (t:=18388616477293) rfl
  have h120 : Residue 113 41409237870001 120 11581593172847 := h60.sq (t:=8217891420122) rfl
  have h241 : Residue 113 41409237870001 241 9871857900057 := h120.bit (t:=366030956551160) rfl
  have h482 : Residue 113 41409237870001 482 24245175860516 := h241.sq (t:=2353426032733) rfl
  have h964 : Residue 113 41409237870001 964 17193486280008 := h482.sq (t:=14195589746248) rfl
  have h1928 : Residue 113 41409237870001 1928 25924599651844 := h964.sq (t:=7138889428220) rfl
  have h3856 : Residue 113 41409237870001 3856 15994011624725 := h1928.sq (t:=16230312405611) rfl
  have h7713 : Residue 113 41409237870001 7713 27480249861098 := h3856.bit (t:=698065252444527) rfl
  have h15426 : Residue 113 41409237870001 15426 4459970090061 := h7713.sq (t:=18236610265543) rfl
  have h30852 : Residue 113 41409237870001 30852 37451807234136 := h15426.sq (t:=480359799585) rfl
  have h61704 : Residue 113 41409237870001 61704 28793358452525 := h30852.sq (t:=33872583443971) rfl
  have h123409 : Residue 113 41409237870001 123409 26859842371495 := h61704.bit (t:=2262381567474130) rfl
  have h246818 : Residue 113 41409237870001 246818 21111808880805 := h123409.sq (t:=17422468254220) rfl
  have h493636 : Residue 113 41409237870001 493636 8979118449037 := h246818.sq (t:=10763503438988) rfl
  have h987273 : Residue 113 41409237870001 987273 34058499794589 := h493636.bit (t:=220013133938108) rfl
  have h1974546 : Residue 113 41409237870001 1974546 25026707494969 := h987273.sq (t:=28012623943952) rfl
  have h3949092 : Residue 113 41409237870001 3949092 13167626517129 := h1974546.sq (t:=15125515953832) rfl
  have h7898184 : Residue 113 41409237870001 7898184 1030690511804 := h3949092.sq (t:=4187142700837) rfl
  have h15796368 : Residue 113 41409237870001 15796368 20443019184646 := h7898184.sq (t:=25654249770) rfl
  have h31592736 : Residue 113 41409237870001 31592736 5088853651394 := h15796368.sq (t:=10092362353922) rfl
  have h63185472 : Residue 113 41409237870001 63185472 40328498169481 := h31592736.sq (t:=625378123755) rfl
  have h126370945 : Residue 113 41409237870001 126370945 15260001406059 := h63185472.bit (t:=4438184010471734) rfl
  have h252741891 : Residue 113 41409237870001 252741891 13626585542943 := h126370945.bit (t:=635463123754410) rfl
  have h505483782 : Residue 113 41409237870001 505483782 40229134660651 := h252741891.sq (t:=4484116180598) rfl
  have h1010967564 : Residue 113 41409237870001 1010967564 7520858992940 := h505483782.sq (t:=39082662680861) rfl
  have h2021935128 : Residue 113 41409237870001 2021935128 14755463181613 := h1010967564.sq (t:=1365958971987) rfl
  have h4043870257 : Residue 113 41409237870001 4043870257 10463349213054 := h2021935128.bit (t:=594137411216843) rfl
  have h8087740514 : Residue 113 41409237870001 8087740514 34782174501843 := h4043870257.sq (t:=2643894995073) rfl
  have h16175481029 : Residue 113 41409237870001 16175481029 33814173104496 := h8087740514.bit (t:=3301373533046841) rfl
  have h32350962058 : Residue 113 41409237870001 32350962058 15803594584967 := h16175481029.sq (t:=27612155199049) rfl
  have h64701924117 : Residue 113 41409237870001 64701924117 30263064825296 := h32350962058.bit (t:=681542536297761) rfl
  have h129403848234 : Residue 113 41409237870001 129403848234 23092633257216 := h64701924117.sq (t:=22117120230400) rfl
  have h258807696468 : Residue 113 41409237870001 258807696468 39330319278975 := h129403848234.sq (t:=12878037321681) rfl
  have h517615392937 : Residue 113 41409237870001 517615392937 24698179725669 := h258807696468.bit (t:=4221202143274956) rfl
  have h1035230785875 : Residue 113 41409237870001 1035230785875 23159916460293 := h517615392937.bit (t:=1664604633764100) rfl
  have h2070461571750 : Residue 113 41409237870001 2070461571750 3970176805670 := h1035230785875.sq (t:=12953190110179) rfl
  have h4140923143500 : Residue 113 41409237870001 4140923143500 17556500467828 := h2070461571750.sq (t:=380647041072) rfl
  have h8281846287000 : Residue 113 41409237870001 8281846287000 3998179003236 := h4140923143500.sq (t:=7443525274348) rfl
  have f5 : Tests 113 41409237870001 41409231435000 5 := Tests.leaf five_prime.arith (t:=8281846287000) rfl
    (h8281846287000.miss (by decide) (by decide) (by decide))
  have h13 : Residue 113 41409237870001 13 17085544315853 := h6.bit (t:=11828305361700) rfl
  have h27 : Residue 113 41409237870001 27 23647529750741 := h13.bit (t:=796597326419076) rfl
  have h54 : Residue 113 41409237870001 54 37073320591278 := h27.sq (t:=13504369847803) rfl
  have h109 : Residue 113 41409237870001 109 23823595702995 := h54.bit (t:=3750629623988097) rfl
  have h219 : Residue 113 41409237870001 219 41199993393484 := h109.bit (t:=1548801735549341) rfl
  have h438 : Residue 113 41409237870001 438 25799990460771 := h219.sq (t:=40991806247485) rfl
  have h876 : Residue 113 41409237870001 876 26546881825533 := h438.sq (t:=16074662128908) rfl
  have h1752 : Residue 113 41409237870001 1752 2788665302902 := h876.sq (t:=17018833741187) rfl
  have h3505 : Residue 113 41409237870001 3505 12358169252482 := h1752.bit (t:=21221398088770) rfl
  have h7011 : Residue 113 41409237870001 7011 10732888754731 := h3505.bit (t:=416763314891881) rfl
  have h14023 : Residue 113 41409237870001 14023 28767115583349 := h7011.bit (t:=314350721843444) rfl
  have h28047 : Residue 113 41409237870001 28047 18196549895462 := h14023.bit (t:=2258259483040051) rfl
  have h56095 : Residue 113 41409237870001 56095 33873021091505 := h28047.bit (t:=903564815477667) rfl
  have h112190 : Residue 113 41409237870001 112190 12085857988160 := h56095.sq (t:=27708347626865) rfl
  have h224380 : Residue 113 41409237870001 224380 28691251580231 := h112190.sq (t:=3527424575369) rfl
  have h448760 : Residue 113 41409237870001 448760 28614549949713 := h224380.sq (t:=19879330303648) rfl
  have h897520 : Residue 113 41409237870001 897520 26096948485081 := h448760.sq (t:=19773183737288) rfl
  have h1795041 : Residue 113 41409237870001 1795041 6992407002871 := h897520.bit (t:=1858491857008522) rfl
  have h3590083 : Residue 113 41409237870001 3590083 6955281883068 := h1795041.bit (t:=133424198985365) rfl
  have h7180167 : Residue 113 41409237870001 7180167 27304847802408 := h3590083.bit (t:=132011169184104) rfl
  have h14360334 : Residue 113 41409237870001 14360334 13822173969819 := h7180167.sq (t:=18004550478645) rfl
  have h28720669 : Residue 113 41409237870001 28720669 14797275461516 := h14360334.bit (t:=521355447430477) rfl
  have h57441338 : Residue 113 41409237870001 57441338 4525666231973 := h28720669.sq (t:=5287693576283) rfl
  have h114882677 : Residue 113 41409237870001 114882677 21442897220661 := h57441338.bit (t:=55891562277716) rfl
  have h229765355 : Residue 113 41409237870001 229765355 26847206998681 := h114882677.bit (t:=1254723794253392) rfl
  have h459530711 : Residue 113 41409237870001 459530711 30797669506516 := h229765355.bit (t:=1966887085096477) rfl
  have h919061422 : Residue 113 41409237870001 919061422 16235278977597 := h459530711.sq (t:=22905431150659) rfl
  have h1838122844 : Residue 113 41409237870001 1838122844 38575579716812 := h919061422.sq (t:=6365349787597) rfl
  have h3676245688 : Residue 113 41409237870001 3676245688 31416939369572 := h1838122844.sq (t:=35935830433772) rfl
  have h7352491376 : Residue 113 41409237870001 7352491376 8892218393587 := h3676245688.sq (t:=23835842679597) rfl
  have h14704982753 : Residue 113 41409237870001 14704982753 31561177282997 := h7352491376.bit (t:=215775159819300) rfl
  have h29409965507 : Residue 113 41409237870001 29409965507 13251704365791 := h14704982753.bit (t:=2718238726141226) rfl
  have h58819931015 : Residue 113 41409237870001 58819931015 23556835981486 := h29409965507.bit (t:=479208688020467) rfl
  have h117639862031 : Residue 113 41409237870001 117639862031 32053562743861 := h58819931015.bit (t:=1514311157372287) rfl
  have h235279724062 : Residue 113 41409237870001 235279724062 2358121354991 := h117639862031.sq (t:=24811634732330) rfl
  have h470559448125 : Residue 113 41409237870001 470559448125 33811633107804 := h235279724062.bit (t:=15174469201349) rfl
  have h941118896250 : Residue 113 41409237870001 941118896250 12225232355264 := h470559448125.sq (t:=27608007107152) rfl
  have h1882237792500 : Residue 113 41409237870001 1882237792500 26203555192965 := h941118896250.sq (t:=3609250346731) rfl
  have h3764475585000 : Residue 113 41409237870001 3764475585000 8978691878172 := h1882237792500.sq (t:=16581476503053) rfl
  have f11 : Tests 113 41409237870001 41409231435000 11 := Tests.leaf prime_11.arith (t:=3764475585000) rfl
    (h3764475585000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 113 41409237870001 5 18424351793 := h2.bit (t:=0) rfl
  have h11 : Residue 113 41409237870001 11 16349052678126 := h5.bit (t:=926329811) rfl
  have h23 : Residue 113 41409237870001 23 7084806210346 := h11.bit (t:=729401063771642) rfl
  have h46 : Residue 113 41409237870001 46 3732774676733 := h23.sq (t:=1212156552983) rfl
  have h92 : Residue 113 41409237870001 92 25668641575216 := h46.sq (t:=336485468073) rfl
  have h185 : Residue 113 41409237870001 185 3615018663835 := h92.bit (t:=1797988780898293) rfl
  have h370 : Residue 113 41409237870001 370 33175055059005 := h185.sq (t:=315590448220) rfl
  have h741 : Residue 113 41409237870001 741 28893148846003 := h370.bit (t:=3003340071686822) rfl
  have h1483 : Residue 113 41409237870001 1483 19699654514933 := h741.bit (t:=2278090409994084) rfl
  have h2966 : Residue 113 41409237870001 2966 39103602487542 := h1483.sq (t:=9371734616947) rfl
  have h5933 : Residue 113 41409237870001 5933 33193919852248 := h2966.bit (t:=4172676776867084) rfl
  have h11866 : Residue 113 41409237870001 11866 21060805737954 := h5933.sq (t:=26608466415550) rfl
  have h23732 : Residue 113 41409237870001 23732 10348122379775 := h11866.sq (t:=10711560056341) rfl
  have h47465 : Residue 113 41409237870001 47465 30353986198661 := h23732.bit (t:=292216219841964) rfl
  have h94930 : Residue 113 41409237870001 94930 13400770896748 := h47465.sq (t:=22250215786173) rfl
  have h189860 : Residue 113 41409237870001 189860 19961886243514 := h94930.sq (t:=4336729431990) rfl
  have h379720 : Residue 113 41409237870001 379720 14201983370865 := h189860.sq (t:=9622898727331) rfl
  have h759440 : Residue 113 41409237870001 759440 35753207425642 := h379720.sq (t:=4870805212583) rfl
  have h1518881 : Residue 113 41409237870001 1518881 15840865307573 := h759440.bit (t:=3488279077036959) rfl
  have h3037763 : Residue 113 41409237870001 3037763 19428207734457 := h1518881.bit (t:=684760985852720) rfl
  have h6075526 : Residue 113 41409237870001 6075526 35570816292880 := h3037763.sq (t:=9115242761969) rfl
  have h12151052 : Residue 113 41409237870001 12151052 40122205620081 := h6075526.sq (t:=30555572544319) rfl
  have h24302104 : Residue 113 41409237870001 24302104 21360068384151 := h12151052.sq (t:=38875175362410) rfl
  have h48604209 : Residue 113 41409237870001 48604209 1018459275804 := h24302104.bit (t:=1245049113854709) rfl
  have h97208419 : Residue 113 41409237870001 97208419 21673880263218 := h48604209.bit (t:=2830535081790) rfl
  have h194416839 : Residue 113 41409237870001 194416839 37553950756613 := h97208419.bit (t:=1281901174967599) rfl
  have h388833678 : Residue 113 41409237870001 388833678 21370412832103 := h194416839.sq (t:=34057598979666) rfl
  have h777667357 : Residue 113 41409237870001 777667357 7105679711598 := h388833678.bit (t:=1246255333253219) rfl
  have h1555334714 : Residue 113 41409237870001 1555334714 19463206983566 := h777667357.sq (t:=1219309670038) rfl
  have h3110669428 : Residue 113 41409237870001 3110669428 23630798989211 := h1555334714.sq (t:=9148113937145) rfl
  have h6221338857 : Residue 113 41409237870001 6221338857 19483790625971 := h3110669428.bit (t:=1523835258118902) rfl
  have h12442677714 : Residue 113 41409237870001 12442677714 2249776900019 := h6221338857.sq (t:=9167473652822) rfl
  have h24885355429 : Residue 113 41409237870001 24885355429 23841946394882 := h12442677714.bit (t:=13812112675911) rfl
  have h49770710859 : Residue 113 41409237870001 49770710859 32598911761363 := h24885355429.bit (t:=1551188657322049) rfl
  have h99541421718 : Residue 113 41409237870001 99541421718 38137830946688 := h49770710859.sq (t:=25663091201081) rfl
  have h199082843437 : Residue 113 41409237870001 199082843437 26506006770207 := h99541421718.bit (t:=3969110452815665) rfl
  have h398165686875 : Residue 113 41409237870001 398165686875 3141117864730 := h199082843437.bit (t:=1917210572027207) rfl
  have h796331373750 : Residue 113 41409237870001 796331373750 11304854470596 := h398165686875.sq (t:=238271022304) rfl
  have h1592662747500 : Residue 113 41409237870001 1592662747500 11852819423060 := h796331373750.sq (t:=3086261452156) rfl
  have h3185325495000 : Residue 113 41409237870001 3185325495000 20793577645824 := h1592662747500.sq (t:=3392704997776) rfl
  have f13 : Tests 113 41409237870001 41409231435000 13 := Tests.leaf prime_13.arith (t:=3185325495000) rfl
    (h3185325495000.miss (by decide) (by decide) (by decide))
  have h24 : Residue 113 41409237870001 24 13807582239079 := h12.sq (t:=15624891232557) rfl
  have h49 : Residue 113 41409237870001 49 34040696595434 := h24.bit (t:=520255264085799) rfl
  have h98 : Residue 113 41409237870001 98 35727925568327 := h49.sq (t:=27983345850029) rfl
  have h196 : Residue 113 41409237870001 196 13079240834854 := h98.sq (t:=30826084494075) rfl
  have h392 : Residue 113 41409237870001 392 8101583958216 := h196.sq (t:=4131120243100) rfl
  have h785 : Residue 113 41409237870001 785 3164053864214 := h392.bit (t:=179110513955914) rfl
  have h1571 : Residue 113 41409237870001 1571 29597152932656 := h785.bit (t:=27319260698292) rfl
  have h3142 : Residue 113 41409237870001 3142 14271620972494 := h1571.sq (t:=21154493701842) rfl
  have h6284 : Residue 113 41409237870001 6284 16861475172731 := h3142.sq (t:=4918689057305) rfl
  have h12568 : Residue 113 41409237870001 12568 5846268628668 := h6284.sq (t:=6865843459693) rfl
  have h25136 : Residue 113 41409237870001 25136 35434507016596 := h12568.sq (t:=825392077628) rfl
  have h50273 : Residue 113 41409237870001 50273 27823209107915 := h25136.bit (t:=3426367926257493) rfl
  have h100546 : Residue 113 41409237870001 100546 25118759951991 := h50273.sq (t:=18694644115234) rfl
  have h201093 : Residue 113 41409237870001 201093 26992608576808 := h100546.bit (t:=1721779755914345) rfl
  have h402187 : Residue 113 41409237870001 402187 34565385372988 := h201093.bit (t:=1988249674328644) rfl
  have h804375 : Residue 113 41409237870001 804375 38885899703284 := h402187.bit (t:=3260348410176988) rfl
  have h1608750 : Residue 113 41409237870001 1608750 34008352139418 := h804375.sq (t:=36516325185238) rfl
  have h3217500 : Residue 113 41409237870001 3217500 10091252738181 := h1608750.sq (t:=27930193230543) rfl
  have h6435000 : Residue 113 41409237870001 6435000 21226732393638 := h3217500.sq (t:=2459194785123) rfl
  have f6435001 : Tests 113 41409237870001 41409231435000 6435001 := Tests.leaf prime_6435001.arith (t:=6435000) rfl
    (h6435000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h41409231435000 (((f2.pair (f2.pair f2)).pair (f3.pair (f3.pair f5))).pair ((f5.pair (f5.pair f5)).pair (f11.pair (f13.pair f6435001))))

theorem hit_4679243879310113 : Preimage 720719999 4679243879310113 :=
  ray_pin (a:=6435000) (b:=112) (k:=112) prime_6435001 prime_113 (by decide) rfl rfl
    ord_113_41409237870001_41409231435000 ord_6435001_113_112 rfl rfl (by decide)

theorem ord_79_9240001_9240000 : Order 79 9240001 9240000 := by
  have h0 := Residue.one 79 9240001
  have h1 : Residue 79 9240001 1 79 := h0.bit (t:=0) rfl
  have h2 : Residue 79 9240001 2 6241 := h1.sq (t:=0) rfl
  have h4 : Residue 79 9240001 4 1990077 := h2.sq (t:=4) rfl
  have h8 : Residue 79 9240001 8 3437314 := h4.sq (t:=428615) rfl
  have h17 : Residue 79 9240001 17 936312 := h8.bit (t:=101016772) rfl
  have h35 : Residue 79 9240001 35 7490752 := h17.bit (t:=7495424) rfl
  have h70 : Residue 79 9240001 70 8772847 := h35.sq (t:=6072657) rfl
  have h140 : Residue 79 9240001 140 2516098 := h70.sq (t:=8329311) rfl
  have h281 : Residue 79 9240001 281 416187 := h140.bit (t:=54126529) rfl
  have h563 : Residue 79 9240001 563 6377630 := h281.bit (t:=1480921) rfl
  have h1127 : Residue 79 9240001 1127 1819836 := h563.bit (t:=347755264) rfl
  have h2255 : Residue 79 9240001 2255 2929588 := h1127.bit (t:=28315196) rfl
  have h4511 : Residue 79 9240001 4511 3631388 := h2255.bit (t:=73378388) rfl
  have h9023 : Residue 79 9240001 9023 2491174 := h4511.bit (t:=112745802) rfl
  have h18046 : Residue 79 9240001 18046 2866637 := h9023.sq (t:=671639) rfl
  have h36093 : Residue 79 9240001 36093 4072992 := h18046.bit (t:=70258759) rfl
  have h72187 : Residue 79 9240001 72187 6138457 := h36093.bit (t:=141834599) rfl
  have h144375 : Residue 79 9240001 144375 7045668 := h72187.bit (t:=322161403) rfl
  have h288750 : Residue 79 9240001 288750 3433775 := h144375.sq (t:=5372449) rfl
  have h577500 : Residue 79 9240001 577500 5834564 := h288750.sq (t:=1276061) rfl
  have h1155000 : Residue 79 9240001 1155000 5265883 := h577500.sq (t:=3684213) rfl
  have h2310000 : Residue 79 9240001 2310000 3568659 := h1155000.sq (t:=3001030) rfl
  have h4620000 : Residue 79 9240001 4620000 9240000 := h2310000.sq (t:=1378281) rfl
  have h9240000 : Residue 79 9240001 9240000 1 := h4620000.sq (t:=9239999) rfl
  have f2 : Tests 79 9240001 9240000 2 := Tests.leaf primeTwo.arith (t:=4620000) rfl
    (h4620000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 79 9240001 5 136066 := h2.bit (t:=333) rfl
  have h11 : Residue 79 9240001 11 2793834 := h5.bit (t:=158290) rfl
  have h23 : Residue 79 9240001 23 2409524 := h11.bit (t:=66735400) rfl
  have h46 : Residue 79 9240001 46 8358243 := h23.sq (t:=628333) rfl
  have h93 : Residue 79 9240001 93 7387125 := h46.bit (t:=597289746) rfl
  have h187 : Residue 79 9240001 187 6446023 := h93.bit (t:=466558352) rfl
  have h375 : Residue 79 9240001 375 7391957 := h187.bit (t:=355253834) rfl
  have h751 : Residue 79 9240001 751 2369157 := h375.bit (t:=467168914) rfl
  have h1503 : Residue 79 9240001 1503 6532155 := h751.bit (t:=47989116) rfl
  have h3007 : Residue 79 9240001 3007 2446882 := h1503.bit (t:=364811093) rfl
  have h6015 : Residue 79 9240001 6015 322468 := h3007.bit (t:=51189528) rfl
  have h12031 : Residue 79 9240001 12031 3421842 := h6015.bit (t:=889054) rfl
  have h24062 : Residue 79 9240001 24062 8725757 := h12031.sq (t:=1267207) rfl
  have h48125 : Residue 79 9240001 48125 4050381 := h24062.bit (t:=650970490) rfl
  have h96250 : Residue 79 9240001 96250 1429665 := h48125.sq (t:=1775496) rfl
  have h192500 : Residue 79 9240001 192500 7591020 := h96250.sq (t:=221205) rfl
  have h385000 : Residue 79 9240001 385000 84082 := h192500.sq (t:=6236318) rfl
  have h770000 : Residue 79 9240001 770000 1181959 := h385000.sq (t:=765) rfl
  have h1540000 : Residue 79 9240001 1540000 3606488 := h770000.sq (t:=151193) rfl
  have h3080000 : Residue 79 9240001 3080000 3606487 := h1540000.sq (t:=1407657) rfl
  have f3 : Tests 79 9240001 9240000 3 := Tests.leaf primeThree.arith (t:=3080000) rfl
    (h3080000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 79 9240001 3 493039 := h1.bit (t:=0) rfl
  have h7 : Residue 79 9240001 7 8347815 := h3.bit (t:=2078344) rfl
  have h14 : Residue 79 9240001 14 6732450 := h7.sq (t:=7541775) rfl
  have h28 : Residue 79 9240001 28 577102 := h14.sq (t:=4905398) rfl
  have h56 : Residue 79 9240001 56 122360 := h28.sq (t:=36044) rfl
  have h112 : Residue 79 9240001 112 3167980 := h56.sq (t:=1620) rfl
  have h225 : Residue 79 9240001 225 1345150 := h112.bit (t:=85806450) rfl
  have h451 : Residue 79 9240001 451 5007280 := h225.bit (t:=15470220) rfl
  have h902 : Residue 79 9240001 902 8644889 := h451.sq (t:=2713511) rfl
  have h1804 : Residue 79 9240001 1804 7534216 := h902.sq (t:=8088105) rfl
  have h3609 : Residue 79 9240001 3609 5434452 := h1804.bit (t:=485323372) rfl
  have h7218 : Residue 79 9240001 7218 7744064 := h3609.sq (t:=3196240) rfl
  have h14437 : Residue 79 9240001 14437 6876613 := h7218.bit (t:=512734971) rfl
  have h28875 : Residue 79 9240001 28875 889286 := h14437.bit (t:=404300465) rfl
  have h57750 : Residue 79 9240001 57750 5624209 := h28875.sq (t:=85587) rfl
  have h115500 : Residue 79 9240001 115500 6412335 := h57750.sq (t:=3423346) rfl
  have h231000 : Residue 79 9240001 231000 7982222 := h115500.sq (t:=4450003) rfl
  have h462000 : Residue 79 9240001 462000 8961629 := h231000.sq (t:=6895655) rfl
  have h924000 : Residue 79 9240001 924000 4321998 := h462000.sq (t:=8691643) rfl
  have h1848000 : Residue 79 9240001 1848000 6770396 := h924000.sq (t:=2021608) rfl
  have f5 : Tests 79 9240001 9240000 5 := Tests.leaf five_prime.arith (t:=1848000) rfl
    (h1848000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 79 9240001 10 6234353 := h5.sq (t:=2003) rfl
  have h20 : Residue 79 9240001 20 7882208 := h10.sq (t:=4206401) rfl
  have h40 : Residue 79 9240001 40 9111326 := h20.sq (t:=6723938) rfl
  have h80 : Residue 79 9240001 80 8413834 := h40.sq (t:=8984442) rfl
  have h161 : Residue 79 9240001 161 4403561 := h80.bit (t:=605261363) rfl
  have h322 : Residue 79 9240001 322 6182091 := h161.sq (t:=2098630) rfl
  have h644 : Residue 79 9240001 644 6476108 := h322.sq (t:=4136173) rfl
  have h1289 : Residue 79 9240001 1289 487788 := h644.bit (t:=358577668) rfl
  have h2578 : Residue 79 9240001 2578 7107194 := h1289.sq (t:=25750) rfl
  have h5156 : Residue 79 9240001 5156 3966948 := h2578.sq (t:=5466688) rfl
  have h10312 : Residue 79 9240001 10312 3011601 := h5156.sq (t:=1703103) rfl
  have h20625 : Residue 79 9240001 20625 4128569 := h10312.bit (t:=77544310) rfl
  have h41250 : Residue 79 9240001 41250 5943056 := h20625.sq (t:=1844705) rfl
  have h82500 : Residue 79 9240001 82500 1556635 := h41250.sq (t:=3822501) rfl
  have h165000 : Residue 79 9240001 165000 5420984 := h82500.sq (t:=262241) rfl
  have h330000 : Residue 79 9240001 330000 2027838 := h165000.sq (t:=3180418) rfl
  have h660000 : Residue 79 9240001 660000 3109209 := h330000.sq (t:=445035) rfl
  have h1320000 : Residue 79 9240001 1320000 5119450 := h660000.sq (t:=1046231) rfl
  have f7 : Tests 79 9240001 9240000 7 := Tests.leaf prime_7.arith (t:=1320000) rfl
    (h1320000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 79 9240001 6 1509213 := h3.sq (t:=26308) rfl
  have h12 : Residue 79 9240001 12 8192863 := h6.sq (t:=246506) rfl
  have h25 : Residue 79 9240001 25 4357657 := h12.bit (t:=573887094) rfl
  have h51 : Residue 79 9240001 51 4128957 := h25.bit (t:=162353314) rfl
  have h102 : Residue 79 9240001 102 3582797 := h51.sq (t:=1845052) rfl
  have h205 : Residue 79 9240001 205 2844788 := h102.bit (t:=109748723) rfl
  have h410 : Residue 79 9240001 410 849098 := h205.sq (t:=875846) rfl
  have h820 : Residue 79 9240001 820 7095578 := h410.sq (t:=78026) rfl
  have h1640 : Residue 79 9240001 1640 4785251 := h820.sq (t:=5448833) rfl
  have h3281 : Residue 79 9240001 3281 3568795 := h1640.bit (t:=195778284) rfl
  have h6562 : Residue 79 9240001 6562 493638 := h3281.sq (t:=1378387) rfl
  have h13125 : Residue 79 9240001 13125 9165079 := h6562.bit (t:=2083397) rfl
  have h26250 : Residue 79 9240001 26250 4625477 := h13125.sq (t:=9090764) rfl
  have h52500 : Residue 79 9240001 52500 9202050 := h26250.sq (t:=2315479) rfl
  have h105000 : Residue 79 9240001 105000 8078246 := h52500.sq (t:=9164254) rfl
  have h210000 : Residue 79 9240001 210000 6213957 := h105000.sq (t:=7062559) rfl
  have h420000 : Residue 79 9240001 420000 8898926 := h210000.sq (t:=4178923) rfl
  have h840000 : Residue 79 9240001 840000 543035 := h420000.sq (t:=8570441) rfl
  have f11 : Tests 79 9240001 9240000 11 := Tests.leaf prime_11.arith (t:=840000) rfl
    (h840000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h9240000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f5.pair f5)).pair ((f5.pair f5).pair (f7.pair f11))))

theorem prime_9240001 : Prime 9240001 := lucas (a:=79) (k:=9240000) (by decide) rfl ord_79_9240001_9240000

theorem ord_9240001_79_78 : Order 9240001 79 78 := by
  have h0 := Residue.one 9240001 79
  have h1 : Residue 9240001 79 1 3 := h0.bit (t:=116962) rfl
  have h2 : Residue 9240001 79 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 9240001 79 4 2 := h2.sq (t:=1) rfl
  have h9 : Residue 9240001 79 9 12 := h4.bit (t:=467848) rfl
  have h19 : Residue 9240001 79 19 37 := h9.bit (t:=16842533) rfl
  have h39 : Residue 9240001 79 39 78 := h19.bit (t:=160121029) rfl
  have h78 : Residue 9240001 79 78 1 := h39.sq (t:=77) rfl
  have f2 : Tests 9240001 79 78 2 := Tests.leaf primeTwo.arith (t:=39) rfl
    (h39.miss (by decide) (by decide) (by decide))
  have h3 : Residue 9240001 79 3 27 := h1.bit (t:=1052658) rfl
  have h6 : Residue 9240001 79 6 18 := h3.sq (t:=9) rfl
  have h13 : Residue 9240001 79 13 24 := h6.bit (t:=37895700) rfl
  have h26 : Residue 9240001 79 26 23 := h13.sq (t:=7) rfl
  have f3 : Tests 9240001 79 78 3 := Tests.leaf primeThree.arith (t:=26) rfl
    (h26.miss (by decide) (by decide) (by decide))
  have f13 : Tests 9240001 79 78 13 := Tests.leaf prime_13.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h78 (f2.pair (f3.pair f13))

theorem prime_79 : Prime 79 := lucas (a:=9240001) (k:=78) (by decide) rfl ord_9240001_79_78

theorem ord_79_85377618480001_85377609240000 : Order 79 85377618480001 85377609240000 := by
  have h0 := Residue.one 79 85377618480001
  have h1 : Residue 79 85377618480001 1 79 := h0.bit (t:=0) rfl
  have h2 : Residue 79 85377618480001 2 6241 := h1.sq (t:=0) rfl
  have h4 : Residue 79 85377618480001 4 38950081 := h2.sq (t:=0) rfl
  have h9 : Residue 79 85377618480001 9 66797255176916 := h4.bit (t:=1403) rfl
  have h19 : Residue 79 85377618480001 19 52510550685519 := h9.bit (t:=4128576047327905) rfl
  have h38 : Residue 79 85377618480001 38 4263387137033 := h19.sq (t:=32296027722328) rfl
  have h77 : Residue 79 85377618480001 77 67364966024117 := h38.bit (t:=16818706659914) rfl
  have h155 : Residue 79 85377618480001 155 17029015041790 := h77.bit (t:=4199051924023641) rfl
  have h310 : Residue 79 85377618480001 310 56817633631433 := h155.sq (t:=3396526612667) rfl
  have h621 : Residue 79 85377618480001 621 61342404752229 := h310.bit (t:=2987097091333402) rfl
  have h1242 : Residue 79 85377618480001 1242 17718918039823 := h621.sq (t:=44073501788618) rfl
  have h2484 : Residue 79 85377618480001 2484 77154791900652 := h1242.sq (t:=3677311010677) rfl
  have h4969 : Residue 79 85377618480001 4969 79886925219704 := h2484.bit (t:=5508189377003512) rfl
  have h9939 : Residue 79 85377618480001 9939 65407986526096 := h4969.bit (t:=5905198034795568) rfl
  have h19878 : Residue 79 85377618480001 19878 70652212979275 := h9939.sq (t:=50109206341941) rfl
  have h39757 : Residue 79 85377618480001 39757 36146288091806 := h19878.bit (t:=4618857819312569) rfl
  have h79514 : Residue 79 85377618480001 79514 74161207410108 := h39757.sq (t:=15303239491528) rfl
  have h159028 : Residue 79 85377618480001 159028 17440867170750 := h79514.sq (t:=64418342680914) rfl
  have h318056 : Residue 79 85377618480001 318056 35363337354561 := h159028.sq (t:=3562805487939) rfl
  have h636112 : Residue 79 85377618480001 636112 12252304203865 := h318056.sq (t:=14647464418856) rfl
  have h1272225 : Residue 79 85377618480001 1272225 17040733381927 := h636112.bit (t:=138905229697848) rfl
  have h2544451 : Residue 79 85377618480001 2544451 13193373048014 := h1272225.bit (t:=268695020424977) rfl
  have h5088902 : Residue 79 85377618480001 5088902 49123704974852 := h2544451.sq (t:=2038767249344) rfl
  have h10177804 : Residue 79 85377618480001 10177804 35557865213950 := h5088902.sq (t:=28264297287954) rfl
  have h20355608 : Residue 79 85377618480001 20355608 6989241133789 := h10177804.sq (t:=14809054188711) rfl
  have h40711216 : Residue 79 85377618480001 40711216 12044289927422 := h20355608.sq (t:=572158049099) rfl
  have h81422433 : Residue 79 85377618480001 81422433 72096430784152 := h40711216.bit (t:=134228722616484) rfl
  have h162844866 : Residue 79 85377618480001 162844866 26142240647560 := h81422433.sq (t:=60881240591544) rfl
  have h325689732 : Residue 79 85377618480001 325689732 437220338888 := h162844866.sq (t:=8004635854712) rfl
  have h651379465 : Residue 79 85377618480001 651379465 72641244594946 := h325689732.bit (t:=176882052030) rfl
  have h1302758930 : Residue 79 85377618480001 1302758930 47370860609458 := h651379465.sq (t:=61804844293458) rfl
  have h2605517860 : Residue 79 85377618480001 2605517860 35858587785550 := h1302758930.sq (t:=26283216548214) rfl
  have h5211035720 : Residue 79 85377618480001 5211035720 42987553282509 := h2605517860.sq (t:=15060601839991) rfl
  have h10422071440 : Residue 79 85377618480001 10422071440 42748047340031 := h5211035720.sq (t:=21644193995050) rfl
  have h20844142880 : Residue 79 85377618480001 20844142880 19042434379380 := h10422071440.sq (t:=21403683821581) rfl
  have h41688285761 : Residue 79 85377618480001 41688285761 16687968660046 := h20844142880.bit (t:=335527398987554) rfl
  have h83376571523 : Residue 79 85377618480001 83376571523 59159009301228 := h41688285761.bit (t:=257685514465936) rfl
  have h166753143046 : Residue 79 85377618480001 166753143046 36796644542988 := h83376571523.sq (t:=40991871684996) rfl
  have h333506286093 : Residue 79 85377618480001 333506286093 11939941147538 := h166753143046.bit (t:=1252851190095838) rfl
  have h667012572187 : Residue 79 85377618480001 667012572187 55774164497708 := h333506286093.bit (t:=131912948316368) rfl
  have h1334025144375 : Residue 79 85377618480001 1334025144375 50978127442780 := h667012572187.bit (t:=2878387111085076) rfl
  have h2668050288750 : Residue 79 85377618480001 2668050288750 7949037694060 := h1334025144375.sq (t:=30438533234340) rfl
  have h5336100577500 : Residue 79 85377618480001 5336100577500 38146536842976 := h2668050288750.sq (t:=740090920624) rfl
  have h10672201155000 : Residue 79 85377618480001 10672201155000 82561345361092 := h5336100577500.sq (t:=17043790855484) rfl
  have h21344402310000 : Residue 79 85377618480001 21344402310000 83582844254420 := h10672201155000.sq (t:=79837970058044) rfl
  have h42688804620000 : Residue 79 85377618480001 42688804620000 85377618480000 := h21344402310000.sq (t:=81825799056400) rfl
  have h85377609240000 : Residue 79 85377618480001 85377609240000 1 := h42688804620000.sq (t:=85377618479999) rfl
  have f2 : Tests 79 85377618480001 85377609240000 2 := Tests.leaf primeTwo.arith (t:=42688804620000) rfl
    (h42688804620000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 79 85377618480001 3 493039 := h1.bit (t:=0) rfl
  have h6 : Residue 79 85377618480001 6 243087455521 := h3.sq (t:=0) rfl
  have h12 : Residue 79 85377618480001 12 3965077421983 := h6.sq (t:=692119458) rfl
  have h25 : Residue 79 85377618480001 25 7005819315862 := h12.bit (t:=14547434094969) rfl
  have h51 : Residue 79 85377618480001 51 36170995203566 := h25.bit (t:=45415167436910) rfl
  have h103 : Residue 79 85377618480001 103 82411491599924 := h51.bit (t:=1210609202592200) rfl
  have h207 : Residue 79 85377618480001 207 50839617062109 := h103.bit (t:=6284324526994195) rfl
  have h414 : Residue 79 85377618480001 414 9518481367809 := h207.sq (t:=30273351600072) rfl
  have h828 : Residue 79 85377618480001 828 3697135438034 := h414.sq (t:=1061185462447) rfl
  have h1656 : Residue 79 85377618480001 1656 16005445898386 := h828.sq (t:=160098286770) rfl
  have h3313 : Residue 79 85377618480001 3313 58325981534596 := h1656.bit (t:=237038347220088) rfl
  have h6626 : Residue 79 85377618480001 6626 9841848053837 := h3313.sq (t:=39845572909379) rfl
  have h13252 : Residue 79 85377618480001 13252 67661505949169 := h6626.sq (t:=1134512473400) rfl
  have h26504 : Residue 79 85377618480001 26504 44352452236837 := h13252.sq (t:=53621540033724) rfl
  have h53009 : Residue 79 85377618480001 53009 47742286773839 := h26504.bit (t:=1820196724867112) rfl
  have h106018 : Residue 79 85377618480001 106018 76883048871888 := h53009.sq (t:=26696996086033) rfl
  have h212037 : Residue 79 85377618480001 212037 20904581938270 := h106018.bit (t:=5469457469260706) rfl
  have h424075 : Residue 79 85377618480001 424075 60835335114174 := h212037.bit (t:=404357989244926) rfl
  have h848150 : Residue 79 85377618480001 848150 63207884868539 := h424075.sq (t:=43347871073737) rfl
  have h1696300 : Residue 79 85377618480001 1696300 31430696470337 := h848150.sq (t:=46794895204184) rfl
  have h3392601 : Residue 79 85377618480001 3392601 24711170721337 := h1696300.bit (t:=914094433150614) rfl
  have h6785202 : Residue 79 85377618480001 6785202 59228277195254 := h3392601.sq (t:=7152248672315) rfl
  have h13570405 : Residue 79 85377618480001 13570405 14091715618749 := h6785202.bit (t:=3245945737018015) rfl
  have h27140811 : Residue 79 85377618480001 27140811 32707537136942 := h13570405.bit (t:=183742996778137) rfl
  have h54281622 : Residue 79 85377618480001 54281622 2561132648977 := h27140811.sq (t:=12530016702387) rfl
  have h108563244 : Residue 79 85377618480001 108563244 11863740163773 := h54281622.sq (t:=76828102756) rfl
  have h217126488 : Residue 79 85377618480001 217126488 23489593752048 := h108563244.sq (t:=1648538963481) rfl
  have h434252976 : Residue 79 85377618480001 434252976 3008284915017 := h217126488.sq (t:=6462595519287) rfl
  have h868505953 : Residue 79 85377618480001 868505953 26914629909711 := h434252976.bit (t:=8373769203120) rfl
  have h1737011906 : Residue 79 85377618480001 1737011906 78479761964970 := h868505953.sq (t:=8484627658551) rfl
  have h3474023813 : Residue 79 85377618480001 3474023813 77671585609329 := h1737011906.bit (t:=5698996747281771) rfl
  have h6948047626 : Residue 79 85377618480001 6948047626 67819631231264 := h3474023813.sq (t:=70661085638977) rfl
  have h13896095253 : Residue 79 85377618480001 13896095253 3576540810662 := h6948047626.bit (t:=4255924380607322) rfl
  have h27792190507 : Residue 79 85377618480001 27792190507 33332914723145 := h13896095253.bit (t:=11836121778131) rfl
  have h55584381015 : Residue 79 85377618480001 55584381015 23487253366441 := h27792190507.bit (t:=1028086454904534) rfl
  have h111168762031 : Residue 79 85377618480001 111168762031 13307510088506 := h55584381015.bit (t:=510443314783493) rfl
  have h222337524062 : Residue 79 85377618480001 222337524062 51852650046002 := h111168762031.sq (t:=2074194946034) rfl
  have h444675048125 : Residue 79 85377618480001 444675048125 76740374515615 := h222337524062.bit (t:=2487854449540701) rfl
  have h889350096250 : Residue 79 85377618480001 889350096250 50289242792223 := h444675048125.sq (t:=68976919076002) rfl
  have h1778700192500 : Residue 79 85377618480001 1778700192500 41239416414159 := h889350096250.sq (t:=29621439267570) rfl
  have h3557400385000 : Residue 79 85377618480001 3557400385000 3017719730675 := h1778700192500.sq (t:=19919617066606) rfl
  have h7114800770000 : Residue 79 85377618480001 7114800770000 72627092802033 := h3557400385000.sq (t:=106662993592) rfl
  have h14229601540000 : Residue 79 85377618480001 14229601540000 3605830836729 := h7114800770000.sq (t:=61780765296360) rfl
  have h28459203080000 : Residue 79 85377618480001 28459203080000 3605830836728 := h14229601540000.sq (t:=152288342713) rfl
  have f3 : Tests 79 85377618480001 85377609240000 3 := Tests.leaf primeThree.arith (t:=28459203080000) rfl
    (h28459203080000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 79 85377618480001 7 19203908986159 := h3.bit (t:=0) rfl
  have h15 : Residue 79 85377618480001 15 46476720493440 := h7.bit (t:=341241885475759) rfl
  have h31 : Residue 79 85377618480001 31 29000017540714 := h15.bit (t:=1998729424833686) rfl
  have h62 : Residue 79 85377618480001 62 48850569849552 := h31.sq (t:=9850368660244) rfl
  have h124 : Residue 79 85377618480001 124 65536264610445 := h62.sq (t:=27950863670259) rfl
  have h248 : Residue 79 85377618480001 248 17577263760125 := h124.sq (t:=50305947337900) rfl
  have h496 : Residue 79 85377618480001 496 12686218506633 := h248.sq (t:=3618749348992) rfl
  have h993 : Residue 79 85377618480001 993 54279052980195 := h496.bit (t:=148918080478236) rfl
  have h1987 : Residue 79 85377618480001 1987 39786487303810 := h993.bit (t:=2726136380300165) rfl
  have h3975 : Residue 79 85377618480001 3975 81174743252372 := h1987.bit (t:=1464718780079528) rfl
  have h7951 : Residue 79 85377618480001 7951 57139634494015 := h3975.bit (t:=6097122239910321) rfl
  have h15902 : Residue 79 85377618480001 15902 19681587138843 := h7951.sq (t:=38241144321382) rfl
  have h31805 : Residue 79 85377618480001 31805 73632383875550 := h15902.bit (t:=358429122957721) rfl
  have h63611 : Residue 79 85377618480001 63611 77244734773851 := h31805.bit (t:=5016730568103649) rfl
  have h127222 : Residue 79 85377618480001 127222 64459668211052 := h63611.sq (t:=69886571639149) rfl
  have h254445 : Residue 79 85377618480001 254445 32082463230088 := h127222.bit (t:=3844671040119528) rfl
  have h508890 : Residue 79 85377618480001 508890 28952549545460 := h254445.sq (t:=12055670622284) rfl
  have h1017780 : Residue 79 85377618480001 1017780 58787133207827 := h508890.sq (t:=9818148363773) rfl
  have h2035560 : Residue 79 85377618480001 2035560 5551510849985 := h1017780.sq (t:=40478138091944) rfl
  have h4071121 : Residue 79 85377618480001 4071121 69526553881437 := h2035560.bit (t:=28517105396338) rfl
  have h8142243 : Residue 79 85377618480001 8142243 47568176208736 := h4071121.bit (t:=4472851324203815) rfl
  have h16284486 : Residue 79 85377618480001 16284486 43670249005133 := h8142243.sq (t:=26502629472563) rfl
  have h32568973 : Residue 79 85377618480001 32568973 84909008772010 := h16284486.bit (t:=1764632978615421) rfl
  have h65137946 : Residue 79 85377618480001 65137946 56204090411296 := h32568973.sq (t:=84442971108804) rfl
  have h130275893 : Residue 79 85377618480001 130275893 77580794455777 := h65137946.bit (t:=2922933281353887) rfl
  have h260551786 : Residue 79 85377618480001 260551786 19736522295964 := h130275893.sq (t:=70495989177765) rfl
  have h521103572 : Residue 79 85377618480001 521103572 9458420335684 := h260551786.sq (t:=4562440593612) rfl
  have h1042207144 : Residue 79 85377618480001 1042207144 65232056783995 := h521103572.sq (t:=1047835683861) rfl
  have h2084414288 : Residue 79 85377618480001 2084414288 10146453082253 := h1042207144.sq (t:=49840008517772) rfl
  have h4168828576 : Residue 79 85377618480001 4168828576 70407769648304 := h2084414288.sq (t:=1205825507705) rfl
  have h8337657152 : Residue 79 85377618480001 8337657152 45537041802903 := h4168828576.sq (t:=58062688033513) rfl
  have h16675314304 : Residue 79 85377618480001 16675314304 82383631511575 := h8337657152.sq (t:=24287655395834) rfl
  have h33350628609 : Residue 79 85377618480001 33350628609 35009834924221 := h16675314304.bit (t:=6280076278625154) rfl
  have h66701257218 : Residue 79 85377618480001 66701257218 37057915591321 := h33350628609.sq (t:=14356087265520) rfl
  have h133402514437 : Residue 79 85377618480001 133402514437 4179753775742 := h66701257218.bit (t:=1270705853142497) rfl
  have h266805028875 : Residue 79 85377618480001 266805028875 37887340629647 := h133402514437.bit (t:=16165325444909) rfl
  have h533610057750 : Residue 79 85377618480001 533610057750 52490760385026 := h266805028875.sq (t:=16812961119583) rfl
  have h1067220115500 : Residue 79 85377618480001 1067220115500 11690880717581 := h533610057750.sq (t:=32271688703095) rfl
  have h2134440231000 : Residue 79 85377618480001 2134440231000 10281569614945 := h1067220115500.sq (t:=1600849196616) rfl
  have h4268880462000 : Residue 79 85377618480001 4268880462000 67952417755785 := h2134440231000.sq (t:=1238154397240) rfl
  have h8537760924000 : Residue 79 85377618480001 8537760924000 2464247908691 := h4268880462000.sq (t:=54083624737534) rfl
  have h17075521848000 : Residue 79 85377618480001 17075521848000 68351491207742 := h8537760924000.sq (t:=71125405739) rfl
  have f5 : Tests 79 85377618480001 85377609240000 5 := Tests.leaf five_prime.arith (t:=17075521848000) rfl
    (h17075521848000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 79 85377618480001 5 3077056399 := h2.bit (t:=0) rfl
  have h11 : Residue 79 85377618480001 11 68136139767874 := h5.bit (t:=8761005) rfl
  have h22 : Residue 79 85377618480001 22 11126799059003 := h11.sq (t:=54376470380873) rfl
  have h44 : Residue 79 85377618480001 44 41105146598347 := h22.sq (t:=1450094995662) rfl
  have h88 : Residue 79 85377618480001 88 51836607681921 := h44.sq (t:=19790117210488) rfl
  have h177 : Residue 79 85377618480001 177 29487101102647 := h88.bit (t:=2486315284506392) rfl
  have h354 : Residue 79 85377618480001 354 23019352864107 := h177.sq (t:=10184040582502) rfl
  have h709 : Residue 79 85377618480001 709 56277437551992 := h354.bit (t:=490308334216479) rfl
  have h1419 : Residue 79 85377618480001 1419 22324726110507 := h709.bit (t:=2930567198646549) rfl
  have h2839 : Residue 79 85377618480001 2839 62755925971101 := h1419.bit (t:=461163932395770) rfl
  have h5679 : Residue 79 85377618480001 5679 44886040256815 := h2839.bit (t:=3644118902047064) rfl
  have h11359 : Residue 79 85377618480001 11359 4945887699767 := h5679.bit (t:=1864256406054008) rfl
  have h22718 : Residue 79 85377618480001 22718 58883247886033 := h11359.sq (t:=286513088256) rfl
  have h45436 : Residue 79 85377618480001 45436 27136563897685 := h22718.sq (t:=40610606659404) rfl
  have h90873 : Residue 79 85377618480001 90873 62802347320449 := h45436.bit (t:=681385308578326) rfl
  have h181746 : Residue 79 85377618480001 181746 16656911018645 := h90873.sq (t:=46196355662956) rfl
  have h363493 : Residue 79 85377618480001 363493 15496343668060 := h181746.bit (t:=256727260377915) rfl
  have h726986 : Residue 79 85377618480001 726986 6656190343371 := h363493.sq (t:=2812641900229) rfl
  have h1453972 : Residue 79 85377618480001 1453972 85210007416133 := h726986.sq (t:=518928387508) rfl
  have h2907944 : Residue 79 85377618480001 2907944 82494392471854 := h1453972.sq (t:=85042725401835) rfl
  have h5815888 : Residue 79 85377618480001 5815888 2498931746498 := h2907944.sq (t:=79708533810818) rfl
  have h11631776 : Residue 79 85377618480001 11631776 69617864574181 := h5815888.sq (t:=73141649823) rfl
  have h23263552 : Residue 79 85377618480001 23263552 7707167725063 := h11631776.sq (t:=56767185055698) rfl
  have h46527104 : Residue 79 85377618480001 46527104 52449765698663 := h23263552.sq (t:=695737775306) rfl
  have h93054209 : Residue 79 85377618480001 93054209 46430138967465 := h46527104.bit (t:=2545482758770486) rfl
  have h186108418 : Residue 79 85377618480001 186108418 2816465975501 := h93054209.sq (t:=25249683030724) rfl
  have h372216837 : Residue 79 85377618480001 372216837 31080384861399 := h186108418.bit (t:=7339932617680) rfl
  have h744433674 : Residue 79 85377618480001 744433674 40151750255558 := h372216837.sq (t:=11314327341643) rfl
  have h1488867348 : Residue 79 85377618480001 1488867348 57817735594468 := h744433674.sq (t:=18882736216896) rfl
  have h2977734697 : Residue 79 85377618480001 2977734697 84367449062357 := h1488867348.bit (t:=3093180134256539) rfl
  have h5955469394 : Residue 79 85377618480001 5955469394 72689975925835 := h2977734697.sq (t:=83369231749614) rfl
  have h11910938789 : Residue 79 85377618480001 11910938789 84738532927256 := h5955469394.bit (t:=4889135851283519) rfl
  have h23821877578 : Residue 79 85377618480001 23821877578 75885040264573 := h11910938789.sq (t:=84104231184963) rfl
  have h47643755156 : Residue 79 85377618480001 47643755156 56481571863347 := h23821877578.sq (t:=67447879648982) rfl
  have h95287510312 : Residue 79 85377618480001 95287510312 27153052007041 := h47643755156.sq (t:=37365389395368) rfl
  have h190575020625 : Residue 79 85377618480001 190575020625 5846263641281 := h95287510312.bit (t:=682213576197518) rfl
  have h381150041250 : Residue 79 85377618480001 381150041250 29360580360607 := h190575020625.sq (t:=400325040354) rfl
  have h762300082500 : Residue 79 85377618480001 762300082500 46631412963324 := h381150041250.sq (t:=10096834445125) rfl
  have h1524600165000 : Residue 79 85377618480001 1524600165000 74149821485855 := h762300082500.sq (t:=25469071563121) rfl
  have h3049200330000 : Residue 79 85377618480001 3049200330000 48698309258217 := h1524600165000.sq (t:=64398563982808) rfl
  have h6098400660000 : Residue 79 85377618480001 6098400660000 2891504342142 := h3049200330000.sq (t:=27776897116947) rfl
  have h12196801320000 : Residue 79 85377618480001 12196801320000 46529185155075 := h6098400660000.sq (t:=97927273089) rfl
  have f7 : Tests 79 85377618480001 85377609240000 7 := Tests.leaf prime_7.arith (t:=12196801320000) rfl
    (h12196801320000.miss (by decide) (by decide) (by decide))
  have h14 : Residue 79 85377618480001 14 71916449875614 := h7.sq (t:=4319517537667) rfl
  have h28 : Residue 79 85377618480001 28 19838827884161 := h14.sq (t:=60577653192835) rfl
  have h56 : Residue 79 85377618480001 56 33022682616243 := h28.sq (t:=4609862617678) rfl
  have h112 : Residue 79 85377618480001 112 63152887482707 := h56.sq (t:=12772639792342) rfl
  have h225 : Residue 79 85377618480001 225 24324978497723 := h112.bit (t:=3690366330242348) rfl
  have h451 : Residue 79 85377618480001 451 33700533974523 := h225.bit (t:=547504867979068) rfl
  have h903 : Residue 79 85377618480001 903 79374989616523 := h451.bit (t:=1050888450868268) rfl
  have h1807 : Residue 79 85377618480001 1807 8838067316905 := h903.bit (t:=5829756533555886) rfl
  have h3614 : Residue 79 85377618480001 3614 37573497692201 := h1807.sq (t:=914893566824) rfl
  have h7228 : Residue 79 85377618480001 7228 36178680401009 := h3614.sq (t:=16535571663392) rfl
  have h14457 : Residue 79 85377618480001 14457 73036492359772 := h7228.bit (t:=1211123689908627) rfl
  have h28914 : Residue 79 85377618480001 28914 76608328268872 := h14457.sq (t:=62479245863112) rfl
  have h57828 : Residue 79 85377618480001 57828 45122039574974 := h28914.sq (t:=68739747777410) rfl
  have h115656 : Residue 79 85377618480001 115656 59493897347208 := h57828.sq (t:=23846981113468) rfl
  have h231313 : Residue 79 85377618480001 231313 42190076555989 := h115656.bit (t:=3275125107509867) rfl
  have h462627 : Residue 79 85377618480001 462627 10675624878722 := h231313.bit (t:=1647038237042837) rfl
  have h925254 : Residue 79 85377618480001 925254 38000047925152 := h462627.sq (t:=1334881068132) rfl
  have h1850509 : Residue 79 85377618480001 1850509 29593749868879 := h925254.bit (t:=1336138085996337) rfl
  have h3701019 : Residue 79 85377618480001 3701019 38794327978732 := h1850509.bit (t:=810369435275907) rfl
  have h7402039 : Residue 79 85377618480001 7402039 2318497509999 := h3701019.bit (t:=1392577971828097) rfl
  have h14804078 : Residue 79 85377618480001 14804078 65739035045915 := h7402039.sq (t:=62960654086) rfl
  have h29608157 : Residue 79 85377618480001 29608157 41685982638247 := h14804078.bit (t:=3998800196712528) rfl
  have h59216315 : Residue 79 85377618480001 59216315 27320388288527 := h29608157.bit (t:=1607915202799184) rfl
  have h118432630 : Residue 79 85377618480001 118432630 3669062415056 := h59216315.sq (t:=8742380374673) rfl
  have h236865260 : Residue 79 85377618480001 236865260 59853443116594 := h118432630.sq (t:=157676206542) rfl
  have h473730520 : Residue 79 85377618480001 473730520 84487727926882 := h236865260.sq (t:=41959880313954) rfl
  have h947461040 : Residue 79 85377618480001 947461040 7027591062723 := h473730520.sq (t:=83607112699201) rfl
  have h1894922080 : Residue 79 85377618480001 1894922080 38184500443259 := h947461040.sq (t:=578454131470) rfl
  have h3789844160 : Residue 79 85377618480001 3789844160 5801711334499 := h1894922080.sq (t:=17077731846582) rfl
  have h7579688320 : Residue 79 85377618480001 7579688320 74566545003064 := h3789844160.sq (t:=394246817937) rfl
  have h15159376640 : Residue 79 85377618480001 15159376640 61952138100261 := h7579688320.sq (t:=65124440487835) rfl
  have h30318753281 : Residue 79 85377618480001 30318753281 46986953022738 := h15159376640.bit (t:=3551367808078821) rfl
  have h60637506562 : Residue 79 85377618480001 60637506562 55677806172098 := h30318753281.sq (t:=25858928764546) rfl
  have h121275013125 : Residue 79 85377618480001 121275013125 53877179875941 := h60637506562.bit (t:=2868450002130775) rfl
  have h242550026250 : Residue 79 85377618480001 242550026250 50078906605271 := h121275013125.sq (t:=33998963230210) rfl
  have h485100052500 : Residue 79 85377618480001 485100052500 69787306634787 := h242550026250.sq (t:=29374172428654) rfl
  have h970200105000 : Residue 79 85377618480001 970200105000 2056102340767 := h485100052500.sq (t:=57043851234602) rfl
  have h1940400210000 : Residue 79 85377618480001 1940400210000 14320196723761 := h970200105000.sq (t:=49515984528) rfl
  have h3880800420000 : Residue 79 85377618480001 3880800420000 62123067382200 := h1940400210000.sq (t:=2401894522921) rfl
  have h7761600840000 : Residue 79 85377618480001 7761600840000 15779067090726 := h3880800420000.sq (t:=45202426229274) rfl
  have f11 : Tests 79 85377618480001 85377609240000 11 := Tests.leaf prime_11.arith (t:=7761600840000) rfl
    (h7761600840000.miss (by decide) (by decide) (by decide))
  have h8 : Residue 79 85377618480001 8 65689295746544 := h4.sq (t:=17) rfl
  have h17 : Residue 79 85377618480001 17 33442622995643 := h8.bit (t:=3992751362095301) rfl
  have h35 : Residue 79 85377618480001 35 53379484027751 := h17.bit (t:=1034865052064720) rfl
  have h70 : Residue 79 85377618480001 70 65904066425320 := h35.sq (t:=33373726812681) rfl
  have h140 : Residue 79 85377618480001 140 68623928382929 := h70.sq (t:=50872184639471) rfl
  have h281 : Residue 79 85377618480001 281 78469784908587 := h140.bit (t:=4357467997035652) rfl
  have h563 : Residue 79 85377618480001 563 30068494231795 := h281.bit (t:=5697547823477156) rfl
  have h1127 : Residue 79 85377618480001 1127 42571809547174 := h563.bit (t:=836577952812801) rfl
  have h2255 : Residue 79 85377618480001 2255 22914558609518 := h1127.bit (t:=1676977655626286) rfl
  have h4511 : Residue 79 85377618480001 4511 50115902575186 := h2255.bit (t:=485854295818410) rfl
  have h9023 : Residue 79 85377618480001 9023 33918188921973 := h4511.bit (t:=2323989531631111) rfl
  have h18046 : Residue 79 85377618480001 18046 25394676454978 := h9023.sq (t:=13474767277751) rfl
  have h36093 : Residue 79 85377618480001 36093 519116569173 := h18046.bit (t:=596717016649063) rfl
  have h72187 : Residue 79 85377618480001 72187 27747692181453 := h36093.bit (t:=249351988938) rfl
  have h144375 : Residue 79 85377618480001 144375 71935558510900 := h72187.bit (t:=712421128314611) rfl
  have h288750 : Residue 79 85377618480001 288750 16721078843415 := h144375.sq (t:=60609849166585) rfl
  have h577500 : Residue 79 85377618480001 577500 21742301067626 := h288750.sq (t:=3274798274599) rfl
  have h1155000 : Residue 79 85377618480001 1155000 64887773688368 := h577500.sq (t:=5536903747508) rfl
  have h2310000 : Residue 79 85377618480001 2310000 42830198683961 := h1155000.sq (t:=49315303579463) rfl
  have h4620000 : Residue 79 85377618480001 4620000 50615247077839 := h2310000.sq (t:=21486028211682) rfl
  have h9240000 : Residue 79 85377618480001 9240000 69524742804323 := h4620000.sq (t:=30006731065598) rfl
  have f9240001 : Tests 79 85377618480001 85377609240000 9240001 := Tests.leaf prime_9240001.arith (t:=9240000) rfl
    (h9240000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h85377609240000 (((f2.pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f3))).pair ((f5.pair (f5.pair f5)).pair ((f5.pair f7).pair (f11.pair f9240001))))

theorem hit_6744831859920079 : Preimage 720719999 6744831859920079 :=
  ray_pin (a:=9240000) (b:=78) (k:=78) prime_9240001 prime_79 (by decide) rfl rfl
    ord_79_85377618480001_85377609240000 ord_9240001_79_78 rfl rfl (by decide)

theorem ord_71_10296001_10296000 : Order 71 10296001 10296000 := by
  have h0 := Residue.one 71 10296001
  have h1 : Residue 71 10296001 1 71 := h0.bit (t:=0) rfl
  have h2 : Residue 71 10296001 2 5041 := h1.sq (t:=0) rfl
  have h4 : Residue 71 10296001 4 4819679 := h2.sq (t:=2) rfl
  have h9 : Residue 71 10296001 9 8417379 := h4.bit (t:=160186532) rfl
  have h19 : Residue 71 10296001 19 2147678 := h9.bit (t:=488588833) rfl
  have h39 : Residue 71 10296001 39 5482169 := h19.bit (t:=31807395) rfl
  have h78 : Residue 71 10296001 78 5881547 := h39.sq (t:=2919014) rfl
  have h157 : Residue 71 10296001 157 2099412 := h78.bit (t:=238546427) rfl
  have h314 : Residue 71 10296001 314 8341663 := h157.sq (t:=428081) rfl
  have h628 : Residue 71 10296001 628 1599281 := h314.sq (t:=6758288) rfl
  have h1256 : Residue 71 10296001 1256 8332545 := h628.sq (t:=248416) rfl
  have h2513 : Residue 71 10296001 2513 7938735 := h1256.bit (t:=478790040) rfl
  have h5027 : Residue 71 10296001 5027 8861313 := h2513.bit (t:=434602662) rfl
  have h10054 : Residue 71 10296001 10054 4617429 := h5027.sq (t:=7626540) rfl
  have h20109 : Residue 71 10296001 20109 10240238 := h10054.bit (t:=147024673) rfl
  have h40218 : Residue 71 10296001 40218 119867 := h20109.sq (t:=10184777) rfl
  have h80437 : Residue 71 10296001 80437 7156839 := h40218.bit (t:=99080) rfl
  have h160875 : Residue 71 10296001 160875 8640980 := h80437.bit (t:=353209411) rfl
  have h321750 : Residue 71 10296001 321750 8180407 := h160875.sq (t:=7251993) rfl
  have h643500 : Residue 71 10296001 643500 4562130 := h321750.sq (t:=6499519) rfl
  have h1287000 : Residue 71 10296001 1287000 3883433 := h643500.sq (t:=2021467) rfl
  have h2574000 : Residue 71 10296001 2574000 4992741 := h1287000.sq (t:=1464748) rfl
  have h5148000 : Residue 71 10296001 5148000 10296000 := h2574000.sq (t:=2421081) rfl
  have h10296000 : Residue 71 10296001 10296000 1 := h5148000.sq (t:=10295999) rfl
  have f2 : Tests 71 10296001 10296000 2 := Tests.leaf primeTwo.arith (t:=5148000) rfl
    (h5148000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 71 10296001 3 357911 := h1.bit (t:=0) rfl
  have h6 : Residue 71 10296001 6 7735480 := h3.sq (t:=12441) rfl
  have h13 : Residue 71 10296001 13 10053068 := h6.bit (t:=412633332) rfl
  have h26 : Residue 71 10296001 26 10060758 := h13.sq (t:=9815866) rfl
  have h52 : Residue 71 10296001 52 8559675 := h26.sq (t:=9830889) rfl
  have h104 : Residue 71 10296001 104 4445461 := h52.sq (t:=7116164) rfl
  have h209 : Residue 71 10296001 209 4625735 := h104.bit (t:=136277256) rfl
  have h418 : Residue 71 10296001 418 7315999 := h209.sq (t:=2078226) rfl
  have h837 : Residue 71 10296001 837 8642019 := h418.bit (t:=369094052) rfl
  have h1675 : Residue 71 10296001 1675 10278243 := h837.bit (t:=515015388) rfl
  have h3351 : Residue 71 10296001 3351 6099870 := h1675.bit (t:=728496609) rfl
  have h6703 : Residue 71 10296001 6703 6927097 := h3351.bit (t:=256584803) rfl
  have h13406 : Residue 71 10296001 13406 5746894 := h6703.sq (t:=4660515) rfl
  have h26812 : Residue 71 10296001 26812 9655507 := h13406.sq (t:=3207729) rfl
  have h53625 : Residue 71 10296001 53625 377641 := h26812.bit (t:=642894838) rfl
  have h107250 : Residue 71 10296001 107250 2815030 := h53625.sq (t:=13851) rfl
  have h214500 : Residue 71 10296001 214500 4659243 := h107250.sq (t:=769657) rfl
  have h429000 : Residue 71 10296001 429000 3800605 := h214500.sq (t:=2108444) rfl
  have h858000 : Residue 71 10296001 858000 9091093 := h429000.sq (t:=1402932) rfl
  have h1716000 : Residue 71 10296001 1716000 5371458 := h858000.sq (t:=8027191) rfl
  have h3432000 : Residue 71 10296001 3432000 5371457 := h1716000.sq (t:=2802307) rfl
  have f3 : Tests 71 10296001 10296000 3 := Tests.leaf primeThree.arith (t:=3432000) rfl
    (h3432000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 71 10296001 7 3531027 := h3.bit (t:=883364) rfl
  have h15 : Residue 71 10296001 15 598866 := h7.bit (t:=85978893) rfl
  have h31 : Residue 71 10296001 31 1997734 := h15.bit (t:=2473142) rfl
  have h62 : Residue 71 10296001 62 5227136 := h31.sq (t:=387620) rfl
  have h125 : Residue 71 10296001 125 2113393 := h62.bit (t:=188415823) rfl
  have h251 : Residue 71 10296001 251 6123909 := h125.bit (t:=30799970) rfl
  have h502 : Residue 71 10296001 502 4437871 := h251.sq (t:=3642410) rfl
  have h1005 : Residue 71 10296001 1005 1805206 := h502.bit (t:=135812305) rfl
  have h2010 : Residue 71 10296001 2010 2017928 := h1005.sq (t:=316508) rfl
  have h4021 : Residue 71 10296001 4021 7887806 := h2010.bit (t:=28080258) rfl
  have h8043 : Residue 71 10296001 8043 3707780 := h4021.bit (t:=429044376) rfl
  have h16087 : Residue 71 10296001 16087 578359 := h8043.bit (t:=94802041) rfl
  have h32175 : Residue 71 10296001 32175 2991885 := h16087.bit (t:=2306666) rfl
  have h64350 : Residue 71 10296001 64350 1695822 := h32175.sq (t:=869403) rfl
  have h128700 : Residue 71 10296001 128700 5328371 := h64350.sq (t:=279313) rfl
  have h257400 : Residue 71 10296001 257400 5876111 := h128700.sq (t:=2757530) rfl
  have h514800 : Residue 71 10296001 514800 1234720 := h257400.sq (t:=3353601) rfl
  have h1029600 : Residue 71 10296001 1029600 4610330 := h514800.sq (t:=148070) rfl
  have h2059200 : Residue 71 10296001 2059200 6172493 := h1029600.sq (t:=2064407) rfl
  have f5 : Tests 71 10296001 10296000 5 := Tests.leaf five_prime.arith (t:=2059200) rfl
    (h2059200.miss (by decide) (by decide) (by decide))
  have h14 : Residue 71 10296001 14 3343759 := h7.sq (t:=1210970) rfl
  have h28 : Residue 71 10296001 28 8476153 := h14.sq (t:=1085928) rfl
  have h57 : Residue 71 10296001 57 8026283 := h28.bit (t:=495435756) rfl
  have h114 : Residue 71 10296001 114 5403173 := h57.sq (t:=6256916) rfl
  have h228 : Residue 71 10296001 228 8816433 := h114.sq (t:=2835496) rfl
  have h457 : Residue 71 10296001 457 6418383 := h228.bit (t:=536013336) rfl
  have h914 : Residue 71 10296001 914 1853559 := h457.sq (t:=4001130) rfl
  have h1828 : Residue 71 10296001 1828 8392791 := h914.sq (t:=333690) rfl
  have h3656 : Residue 71 10296001 3656 3080293 := h1828.sq (t:=6841388) rfl
  have h7312 : Residue 71 10296001 7312 7612307 := h3656.sq (t:=921542) rfl
  have h14625 : Residue 71 10296001 14625 7846548 := h7312.bit (t:=399597131) rfl
  have h29250 : Residue 71 10296001 29250 448476 := h14625.sq (t:=5979828) rfl
  have h58500 : Residue 71 10296001 58500 8639042 := h29250.sq (t:=19534) rfl
  have h117000 : Residue 71 10296001 117000 2093023 := h58500.sq (t:=7248741) rfl
  have h234000 : Residue 71 10296001 234000 2773049 := h117000.sq (t:=425480) rfl
  have h468000 : Residue 71 10296001 468000 5897529 := h234000.sq (t:=746872) rfl
  have h936000 : Residue 71 10296001 936000 9695749 := h468000.sq (t:=3378092) rfl
  have f11 : Tests 71 10296001 10296000 11 := Tests.leaf prime_11.arith (t:=936000) rfl
    (h936000.miss (by decide) (by decide) (by decide))
  have h12 : Residue 71 10296001 12 866663 := h6.sq (t:=5811737) rfl
  have h24 : Residue 71 10296001 24 1186618 := h12.sq (t:=72951) rfl
  have h48 : Residue 71 10296001 48 1773166 := h24.sq (t:=136758) rfl
  have h96 : Residue 71 10296001 96 7246184 := h48.sq (t:=305372) rfl
  have h193 : Residue 71 10296001 193 4784482 := h96.bit (t:=362083294) rfl
  have h386 : Residue 71 10296001 386 4249008 := h193.sq (t:=2223316) rfl
  have h773 : Residue 71 10296001 773 3729829 := h386.bit (t:=124498715) rfl
  have h1546 : Residue 71 10296001 1546 7586074 := h773.sq (t:=1351167) rfl
  have h3093 : Residue 71 10296001 3093 9525047 := h1546.bit (t:=396847749) rfl
  have h6187 : Residue 71 10296001 6187 4199531 := h3093.bit (t:=625639308) rfl
  have h12375 : Residue 71 10296001 12375 3417052 := h6187.bit (t:=121616179) rfl
  have h24750 : Residue 71 10296001 24750 2660648 := h12375.sq (t:=1134056) rfl
  have h49500 : Residue 71 10296001 49500 1404351 := h24750.sq (t:=687553) rfl
  have h99000 : Residue 71 10296001 99000 2739651 := h49500.sq (t:=191550) rfl
  have h198000 : Residue 71 10296001 198000 5832811 := h99000.sq (t:=728990) rfl
  have h396000 : Residue 71 10296001 396000 593362 := h198000.sq (t:=3304359) rfl
  have h792000 : Residue 71 10296001 792000 6708849 := h396000.sq (t:=34195) rfl
  have f13 : Tests 71 10296001 10296000 13 := Tests.leaf prime_13.arith (t:=792000) rfl
    (h792000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h10296000 (((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f2))).pair ((f3.pair (f3.pair f5)).pair ((f5.pair f5).pair (f11.pair f13))))

theorem prime_10296001 : Prime 10296001 := lucas (a:=71) (k:=10296000) (by decide) rfl ord_71_10296001_10296000

theorem ord_10296001_71_70 : Order 10296001 71 70 := by
  have h0 := Residue.one 10296001 71
  have h1 : Residue 10296001 71 1 7 := h0.bit (t:=145014) rfl
  have h2 : Residue 10296001 71 2 49 := h1.sq (t:=0) rfl
  have h4 : Residue 10296001 71 4 58 := h2.sq (t:=33) rfl
  have h8 : Residue 10296001 71 8 27 := h4.sq (t:=47) rfl
  have h17 : Residue 10296001 71 17 62 := h8.bit (t:=105715277) rfl
  have h35 : Residue 10296001 71 35 70 := h17.bit (t:=557434194) rfl
  have h70 : Residue 10296001 71 70 1 := h35.sq (t:=69) rfl
  have f2 : Tests 10296001 71 70 2 := Tests.leaf primeTwo.arith (t:=35) rfl
    (h35.miss (by decide) (by decide) (by decide))
  have h3 : Residue 10296001 71 3 59 := h1.bit (t:=7105690) rfl
  have h7 : Residue 10296001 71 7 14 := h3.bit (t:=504794077) rfl
  have h14 : Residue 10296001 71 14 54 := h7.sq (t:=2) rfl
  have f5 : Tests 10296001 71 70 5 := Tests.leaf five_prime.arith (t:=14) rfl
    (h14.miss (by decide) (by decide) (by decide))
  have h5 : Residue 10296001 71 5 51 := h2.bit (t:=348178850) rfl
  have h10 : Residue 10296001 71 10 45 := h5.sq (t:=36) rfl
  have f7 : Tests 10296001 71 70 7 := Tests.leaf prime_7.arith (t:=10) rfl
    (h10.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h70 (f2.pair (f5.pair f7))

theorem prime_71 : Prime 71 := lucas (a:=10296001) (k:=70) (by decide) rfl ord_10296001_71_70

theorem ord_71_106007636592001_106007626296000 : Order 71 106007636592001 106007626296000 := by
  have h0 := Residue.one 71 106007636592001
  have h1 : Residue 71 106007636592001 1 71 := h0.bit (t:=0) rfl
  have h3 : Residue 71 106007636592001 3 357911 := h1.bit (t:=0) rfl
  have h6 : Residue 71 106007636592001 6 128100283921 := h3.sq (t:=0) rfl
  have h12 : Residue 71 106007636592001 12 67772428737066 := h6.sq (t:=154797175) rfl
  have h24 : Residue 71 106007636592001 24 91626029141804 := h12.sq (t:=43328030362552) rfl
  have h48 : Residue 71 106007636592001 48 10783878780551 := h24.sq (t:=79195513513865) rfl
  have h96 : Residue 71 106007636592001 96 2290177636617 := h48.sq (t:=1097015698984) rfl
  have h192 : Residue 71 106007636592001 192 7639815092109 := h96.sq (t:=49476752580) rfl
  have h385 : Residue 71 106007636592001 385 45302402719676 := h192.bit (t:=39091910099875) rfl
  have h771 : Residue 71 106007636592001 771 32605489517664 := h385.bit (t:=1374559898031632) rfl
  have h1542 : Residue 71 106007636592001 1542 93597144725796 := h771.sq (t:=10028692091100) rfl
  have h3085 : Residue 71 106007636592001 3085 53564712802432 := h1542.bit (t:=5867409467416304) rfl
  have h6170 : Residue 71 106007636592001 6170 49849293356495 := h3085.sq (t:=27065771390129) rfl
  have h12340 : Residue 71 106007636592001 12340 55299165716488 := h6170.sq (t:=23441255064537) rfl
  have h24681 : Residue 71 106007636592001 24681 49959372232911 := h12340.bit (t:=2048133943315313) rfl
  have h49363 : Residue 71 106007636592001 49363 32946801505726 := h24681.bit (t:=1671687679722665) rfl
  have h98727 : Residue 71 106007636592001 98727 46737778836742 := h49363.bit (t:=727022271877654) rfl
  have h197454 : Residue 71 106007636592001 197454 104704390513693 := h98727.sq (t:=20606251028871) rfl
  have h394909 : Residue 71 106007636592001 394909 2619733551004 := h197454.bit (t:=7342618814224675) rfl
  have h789818 : Residue 71 106007636592001 789818 40295224144542 := h394909.sq (t:=64740655474) rfl
  have h1579636 : Residue 71 106007636592001 1579636 91630981875471 := h789818.sq (t:=15316869058293) rfl
  have h3159273 : Residue 71 106007636592001 3159273 105734648969857 := h1579636.bit (t:=5623489351962854) rfl
  have h6318546 : Residue 71 106007636592001 6318546 74827952535365 := h3159273.sq (t:=105462364337084) rfl
  have h12637093 : Residue 71 106007636592001 12637093 77968379461991 := h6318546.bit (t:=3750152431518984) rfl
  have h25274187 : Residue 71 106007636592001 25274187 18924615609228 := h12637093.bit (t:=4071535370344523) rfl
  have h50548375 : Residue 71 106007636592001 50548375 63395376986863 := h25274187.bit (t:=239869666096001) rfl
  have h101096750 : Residue 71 106007636592001 101096750 55964007657825 := h50548375.sq (t:=37912116074944) rfl
  have h202193501 : Residue 71 106007636592001 202193501 51499614722076 := h101096750.bit (t:=2097677941144299) rfl
  have h404387002 : Residue 71 106007636592001 404387002 28478293346528 := h202193501.sq (t:=25019049587248) rfl
  have h808774004 : Residue 71 106007636592001 808774004 58651372991007 := h404387002.sq (t:=7650516679777) rfl
  have h1617548008 : Residue 71 106007636592001 1617548008 66895755972911 := h808774004.sq (t:=32450337205138) rfl
  have h3235096017 : Residue 71 106007636592001 3235096017 26253182943609 := h1617548008.bit (t:=2997217974900782) rfl
  have h6470192034 : Residue 71 106007636592001 6470192034 68118206684642 := h3235096017.sq (t:=6501697772239) rfl
  have h12940384069 : Residue 71 106007636592001 12940384069 80827656868793 := h6470192034.bit (t:=3107760972778851) rfl
  have h25880768138 : Residue 71 106007636592001 25880768138 24202983303701 := h12940384069.sq (t:=61628674357148) rfl
  have h51761536277 : Residue 71 106007636592001 51761536277 96825657517529 := h25880768138.bit (t:=392336757933942) rfl
  have h103523072554 : Residue 71 106007636592001 103523072554 101608850322332 := h51761536277.sq (t:=88438986615509) rfl
  have h207046145109 : Residue 71 106007636592001 207046145109 10165412831635 := h103523072554.bit (t:=6914874008114269) rfl
  have h414092290218 : Residue 71 106007636592001 414092290218 60899209319520 := h207046145109.sq (t:=974794093705) rfl
  have h828184580437 : Residue 71 106007636592001 828184580437 73114902376453 := h414092290218.bit (t:=2483959466157947) rfl
  have h1656369160875 : Residue 71 106007636592001 1656369160875 82729560716095 := h828184580437.bit (t:=3580412011981744) rfl
  have h3312738321750 : Residue 71 106007636592001 3312738321750 73455354986764 := h1656369160875.sq (t:=64563086550261) rfl
  have h6625476643500 : Residue 71 106007636592001 6625476643500 50669703987429 := h3312738321750.sq (t:=50899061140267) rfl
  have h13250953287000 : Residue 71 106007636592001 13250953287000 59572449453412 := h6625476643500.sq (t:=24219188208629) rfl
  have h26501906574000 : Residue 71 106007636592001 26501906574000 3705175392606 := h13250953287000.sq (t:=33477557353138) rfl
  have h53003813148000 : Residue 71 106007636592001 53003813148000 106007636592000 := h26501906574000.sq (t:=129503167236) rfl
  have h106007626296000 : Residue 71 106007636592001 106007626296000 1 := h53003813148000.sq (t:=106007636591999) rfl
  have f2 : Tests 71 106007636592001 106007626296000 2 := Tests.leaf primeTwo.arith (t:=53003813148000) rfl
    (h53003813148000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 71 106007636592001 2 5041 := h1.sq (t:=0) rfl
  have h4 : Residue 71 106007636592001 4 25411681 := h2.sq (t:=0) rfl
  have h8 : Residue 71 106007636592001 8 9707711693755 := h4.sq (t:=6) rfl
  have h16 : Residue 71 106007636592001 16 38778427069840 := h8.sq (t:=888989410185) rfl
  have h32 : Residue 71 106007636592001 32 65495712048377 := h16.sq (t:=14185453561223) rfl
  have h64 : Residue 71 106007636592001 64 13194327807517 := h32.sq (t:=40465842222612) rfl
  have h128 : Residue 71 106007636592001 128 54382726266484 := h64.sq (t:=1642242878805) rfl
  have h257 : Residue 71 106007636592001 257 93790371003769 := h128.bit (t:=1980811494332407) rfl
  have h514 : Residue 71 106007636592001 514 71137207826124 := h257.sq (t:=82981132075237) rfl
  have h1028 : Residue 71 106007636592001 1028 23932142718401 := h514.sq (t:=47737148944975) rfl
  have h2056 : Residue 71 106007636592001 2056 42469082000596 := h1028.sq (t:=5402888636205) rfl
  have h4113 : Residue 71 106007636592001 4113 96967537347988 := h2056.bit (t:=1208000025856348) rfl
  have h8227 : Residue 71 106007636592001 8227 25858228553086 := h4113.bit (t:=6297583416769138) rfl
  have h16454 : Residue 71 106007636592001 16454 74974642915768 := h8227.sq (t:=6307545431628) rfl
  have h32909 : Residue 71 106007636592001 32909 93815025907723 := h16454.bit (t:=3764870206857781) rfl
  have h65818 : Residue 71 106007636592001 65818 50597472233516 := h32909.sq (t:=83024764715213) rfl
  have h131636 : Residue 71 106007636592001 131636 8325400800556 := h65818.sq (t:=24150186521700) rfl
  have h263272 : Residue 71 106007636592001 263272 7031068685726 := h131636.sq (t:=653842503410) rfl
  have h526545 : Residue 71 106007636592001 526545 24779581813439 := h263272.bit (t:=33110358084957) rfl
  have h1053091 : Residue 71 106007636592001 1053091 1502993210795 := h526545.bit (t:=411253059834396) rfl
  have h2106182 : Residue 71 106007636592001 2106182 25999548726116 := h1053091.sq (t:=21309677909) rfl
  have h4212364 : Residue 71 106007636592001 4212364 100631692985649 := h2106182.sq (t:=6376677715807) rfl
  have h8424729 : Residue 71 106007636592001 8424729 88868730331933 := h4212364.bit (t:=6782514874107338) rfl
  have h16849458 : Residue 71 106007636592001 16849458 58757971736936 := h8424729.sq (t:=74500776403553) rfl
  have h33698916 : Residue 71 106007636592001 33698916 99411881303812 := h16849458.sq (t:=32568401236284) rfl
  have h67397833 : Residue 71 106007636592001 67397833 17243375235748 := h33698916.bit (t:=6619082311497676) rfl
  have h134795667 : Residue 71 106007636592001 134795667 1211404125044 := h67397833.bit (t:=199143325279740) rfl
  have h269591334 : Residue 71 106007636592001 269591334 105835274212067 := h134795667.sq (t:=13843341869) rfl
  have h539182669 : Residue 71 106007636592001 539182669 81411901466905 := h269591334.bit (t:=7502086637931814) rfl
  have h1078365339 : Residue 71 106007636592001 1078365339 64999488170062 := h539182669.bit (t:=4439121103544713) rfl
  have h2156730678 : Residue 71 106007636592001 2156730678 102427231357239 := h1078365339.sq (t:=39854991566605) rfl
  have h4313461356 : Residue 71 106007636592001 4313461356 15202229788733 := h2156730678.sq (t:=98967754218388) rfl
  have h8626922712 : Residue 71 106007636592001 8626922712 81856271288307 := h4313461356.sq (t:=2180105112982) rfl
  have h17253845425 : Residue 71 106007636592001 17253845425 32545133646379 := h8626922712.bit (t:=4487713384517300) rfl
  have h34507690851 : Residue 71 106007636592001 34507690851 85082942147424 := h17253845425.bit (t:=709403480975087) rfl
  have h69015381703 : Residue 71 106007636592001 69015381703 81016688044000 := h34507690851.bit (t:=4848486549464096) rfl
  have h138030763406 : Residue 71 106007636592001 138030763406 32255015202439 := h69015381703.sq (t:=61917272685561) rfl
  have h276061526812 : Residue 71 106007636592001 276061526812 63276679674247 := h138030763406.sq (t:=9814255266474) rfl
  have h552123053625 : Residue 71 106007636592001 552123053625 105076847591239 := h276061526812.bit (t:=2681689929816400) rfl
  have h1104246107250 : Residue 71 106007636592001 1104246107250 34325191900867 := h552123053625.sq (t:=104154231286254) rfl
  have h2208492214500 : Residue 71 106007636592001 2208492214500 6413054210111 := h1104246107250.sq (t:=11114470965578) rfl
  have h4416984429000 : Residue 71 106007636592001 4416984429000 37174333171165 := h2208492214500.sq (t:=387965109156) rfl
  have h8833968858000 : Residue 71 106007636592001 8833968858000 76797581966064 := h4416984429000.sq (t:=13036146179161) rfl
  have h17667937716000 : Residue 71 106007636592001 17667937716000 88727379573112 := h8833968858000.sq (t:=55636261550984) rfl
  have h35335875432000 : Residue 71 106007636592001 35335875432000 88727379573111 := h17667937716000.sq (t:=74263969455433) rfl
  have f3 : Tests 71 106007636592001 106007626296000 3 := Tests.leaf primeThree.arith (t:=35335875432000) rfl
    (h35335875432000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 71 106007636592001 9 53201710704599 := h4.bit (t:=432) rfl
  have h19 : Residue 71 106007636592001 19 69782549181314 := h9.bit (t:=1895712139381557) rfl
  have h38 : Residue 71 106007636592001 38 53939384878560 := h19.sq (t:=45936352576036) rfl
  have h77 : Residue 71 106007636592001 77 68715870101775 := h38.bit (t:=1948647010323825) rfl
  have h154 : Residue 71 106007636592001 154 92693097874013 := h77.sq (t:=44542741972612) rfl
  have h308 : Residue 71 106007636592001 308 56935210664170 := h154.sq (t:=81050862651999) rfl
  have h617 : Residue 71 106007636592001 617 102721086227815 := h308.bit (t:=2171116162464085) rfl
  have h1234 : Residue 71 106007636592001 1234 54208859393854 := h617.sq (t:=99536428648371) rfl
  have h2468 : Residue 71 106007636592001 2468 11254314030866 := h1234.sq (t:=27720648542450) rfl
  have h4936 : Residue 71 106007636592001 4936 87646846377715 := h2468.sq (t:=1194815660241) rfl
  have h9872 : Residue 71 106007636592001 9872 35839941555212 := h4936.sq (t:=72466191370013) rfl
  have h19745 : Residue 71 106007636592001 19745 55950143072517 := h9872.bit (t:=860311606694507) rfl
  have h39490 : Residue 71 106007636592001 39490 29087047958603 := h19745.sq (t:=29530122644686) rfl
  have h78981 : Residue 71 106007636592001 78981 50856604387513 := h39490.bit (t:=566657303344726) rfl
  have h157963 : Residue 71 106007636592001 157963 12070573940330 := h78981.bit (t:=1732271323098669) rfl
  have h315927 : Residue 71 106007636592001 315927 91702551000137 := h157963.bit (t:=97583645435763) rfl
  have h631854 : Residue 71 106007636592001 631854 89719609752143 := h315927.sq (t:=79327849674626) rfl
  have h1263709 : Residue 71 106007636592001 1263709 42518281575121 := h631854.bit (t:=5391330407252758) rfl
  have h2527418 : Residue 71 106007636592001 2527418 52503114935238 := h1263709.sq (t:=17053528653403) rfl
  have h5054837 : Residue 71 106007636592001 5054837 57531468084239 := h2527418.bit (t:=1846253523077485) rfl
  have h10109675 : Residue 71 106007636592001 10109675 32358418735165 := h5054837.bit (t:=2216828567920426) rfl
  have h20219350 : Residue 71 106007636592001 20219350 65398585465832 := h10109675.sq (t:=9877281455393) rfl
  have h40438700 : Residue 71 106007636592001 40438700 54773245803015 := h20219350.sq (t:=40345913921209) rfl
  have h80877400 : Residue 71 106007636592001 80877400 27438956386604 := h40438700.sq (t:=28300871071621) rfl
  have h161754800 : Residue 71 106007636592001 161754800 69200179165668 := h80877400.sq (t:=7102283871148) rfl
  have h323509601 : Residue 71 106007636592001 323509601 13677065623217 := h161754800.bit (t:=3207270829594687) rfl
  have h647019203 : Residue 71 106007636592001 647019203 49552652205618 := h323509601.bit (t:=125287302267701) rfl
  have h1294038406 : Residue 71 106007636592001 1294038406 56061807824214 := h647019203.sq (t:=23163098617710) rfl
  have h2588076813 : Residue 71 106007636592001 2588076813 69408986973444 := h1294038406.bit (t:=2105015961366072) rfl
  have h5176153627 : Residue 71 106007636592001 5176153627 55748258281137 := h2588076813.bit (t:=3226655565171519) rfl
  have h10352307255 : Residue 71 106007636592001 10352307255 38070921582595 := h5176153627.bit (t:=2081535410956004) rfl
  have h20704614510 : Residue 71 106007636592001 20704614510 67569556944551 := h10352307255.sq (t:=13672553381474) rfl
  have h41409229021 : Residue 71 106007636592001 41409229021 21545447626862 := h20704614510.bit (t:=3057900423448809) rfl
  have h82818458043 : Residue 71 106007636592001 82818458043 87643543125385 := h41409229021.bit (t:=310908245046739) rfl
  have h165636916087 : Residue 71 106007636592001 165636916087 94261505048798 := h82818458043.bit (t:=5144711775441177) rfl
  have h331273832175 : Residue 71 106007636592001 331273832175 105761081247939 := h165636916087.bit (t:=5950999805293145) rfl
  have h662547664350 : Residue 71 106007636592001 662547664350 74863573742953 := h331273832175.sq (t:=105515099348768) rfl
  have h1325095328700 : Residue 71 106007636592001 1325095328700 36586505113838 := h662547664350.sq (t:=52869348414371) rfl
  have h2650190657400 : Residue 71 106007636592001 2650190657400 10132032764185 := h1325095328700.sq (t:=12627131398059) rfl
  have h5300381314800 : Residue 71 106007636592001 5300381314800 43971874017492 := h2650190657400.sq (t:=968402760733) rfl
  have h10600762629600 : Residue 71 106007636592001 10600762629600 54727666909759 := h5300381314800.sq (t:=18239494500305) rfl
  have h21201525259200 : Residue 71 106007636592001 21201525259200 3657917927768 := h10600762629600.sq (t:=28253790214313) rfl
  have f5 : Tests 71 106007636592001 106007626296000 5 := Tests.leaf five_prime.arith (t:=21201525259200) rfl
    (h21201525259200.miss (by decide) (by decide) (by decide))
  have h17 : Residue 71 106007636592001 17 103077407158615 := h8.bit (t:=63118248123160) rfl
  have h35 : Residue 71 106007636592001 35 61107720887316 := h17.bit (t:=7116200367978659) rfl
  have h70 : Residue 71 106007636592001 70 16982859766802 := h35.sq (t:=35225325949054) rfl
  have h140 : Residue 71 106007636592001 140 18991121277927 := h70.sq (t:=2720724045277) rfl
  have h280 : Residue 71 106007636592001 280 49224084806546 := h140.sq (t:=3402233074783) rfl
  have h560 : Residue 71 106007636592001 560 74603844865318 := h280.sq (t:=22856943168798) rfl
  have h1121 : Residue 71 106007636592001 1121 81795023660479 := h560.bit (t:=3727722862059325) rfl
  have h2243 : Residue 71 106007636592001 2243 46772828315915 := h1121.bit (t:=4481000179422396) rfl
  have h4487 : Residue 71 106007636592001 4487 25598310700459 := h2243.bit (t:=1465238970220516) rfl
  have h8975 : Residue 71 106007636592001 8975 60600717669607 := h4487.bit (t:=438877997440744) rfl
  have h17950 : Residue 71 106007636592001 17950 43717701453855 := h8975.sq (t:=34643230432594) rfl
  have h35900 : Residue 71 106007636592001 35900 75089597881583 := h17950.sq (t:=18029242815442) rfl
  have h71801 : Residue 71 106007636592001 71801 98392451785230 := h35900.bit (t:=3776424041524889) rfl
  have h143603 : Residue 71 106007636592001 143603 9197548760319 := h71801.bit (t:=6484026212143581) rfl
  have h287206 : Residue 71 106007636592001 287206 77667784692368 := h143603.sq (t:=798007633393) rfl
  have h574413 : Residue 71 106007636592001 574413 68427359908453 := h287206.bit (t:=4040201565466651) rfl
  have h1148826 : Residue 71 106007636592001 1148826 25737512641035 := h574413.sq (t:=44169493204174) rfl
  have h2297653 : Residue 71 106007636592001 2297653 49850431883310 := h1148826.bit (t:=443664155293665) rfl
  have h4595306 : Residue 71 106007636592001 4595306 10311460104001 := h2297653.sq (t:=23442325844099) rfl
  have h9190613 : Residue 71 106007636592001 9190613 15825723567377 := h4595306.bit (t:=71213368352694) rfl
  have h18381227 : Residue 71 106007636592001 18381227 25890781679151 := h9190613.bit (t:=167744522454008) rfl
  have h36762454 : Residue 71 106007636592001 36762454 87078074312164 := h18381227.sq (t:=6323436664637) rfl
  have h73524909 : Residue 71 106007636592001 73524909 48532311200316 := h36762454.bit (t:=5078539434965300) rfl
  have h147049818 : Residue 71 106007636592001 147049818 71950693449906 := h73524909.sq (t:=22219014649950) rfl
  have h294099637 : Residue 71 106007636592001 294099637 84893651851324 := h147049818.bit (t:=3467297963232032) rfl
  have h588199275 : Residue 71 106007636592001 588199275 30567037530233 := h294099637.bit (t:=4826936976435063) rfl
  have h1176398551 : Residue 71 106007636592001 1176398551 86056299336123 := h588199275.bit (t:=625788959666396) rfl
  have h2352797103 : Residue 71 106007636592001 2352797103 71113142825774 := h1176398551.bit (t:=4960055420904385) rfl
  have h4705594207 : Residue 71 106007636592001 4705594207 103141027019911 := h2352797103.bit (t:=3387044805494485) rfl
  have h9411188414 : Residue 71 106007636592001 9411188414 71660279643374 := h4705594207.sq (t:=100351934980547) rfl
  have h18822376828 : Residue 71 106007636592001 18822376828 32782782157951 := h9411188414.sq (t:=48441752345925) rfl
  have h37644753656 : Residue 71 106007636592001 37644753656 69199473548421 := h18822376828.sq (t:=10138050809980) rfl
  have h75289507312 : Residue 71 106007636592001 75289507312 83351361147202 := h37644753656.sq (t:=45171907358039) rfl
  have h150579014625 : Residue 71 106007636592001 150579014625 17523811844549 := h75289507312.bit (t:=4653145033880535) rfl
  have h301158029250 : Residue 71 106007636592001 301158029250 15307528455221 := h150579014625.sq (t:=2896809998180) rfl
  have h602316058500 : Residue 71 106007636592001 602316058500 8970440694296 := h301158029250.sq (t:=2210410824545) rfl
  have h1204632117000 : Residue 71 106007636592001 1204632117000 95876311925018 := h602316058500.sq (t:=759084994598) rfl
  have h2409264234000 : Residue 71 106007636592001 2409264234000 67678417858321 := h1204632117000.sq (t:=86713254666003) rfl
  have h4818528468000 : Residue 71 106007636592001 4818528468000 32645896628264 := h2409264234000.sq (t:=43207908326777) rfl
  have h9637056936000 : Residue 71 106007636592001 9637056936000 84399840829090 := h4818528468000.sq (t:=10053564072606) rfl
  have f11 : Tests 71 106007636592001 106007626296000 11 := Tests.leaf prime_11.arith (t:=9637056936000) rfl
    (h9637056936000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 71 106007636592001 7 9095120158391 := h3.bit (t:=0) rfl
  have h14 : Residue 71 106007636592001 14 84208164122484 := h7.sq (t:=780332562397) rfl
  have h29 : Residue 71 106007636592001 29 14921061952014 := h14.bit (t:=4749299903592162) rfl
  have h59 : Residue 71 106007636592001 59 50135385662077 := h29.bit (t:=149114770239839) rfl
  have h118 : Residue 71 106007636592001 118 51550046062981 := h59.sq (t:=23711092674948) rfl
  have h237 : Residue 71 106007636592001 237 83717885184439 := h118.bit (t:=1779833234203192) rfl
  have h474 : Residue 71 106007636592001 474 10660372732439 := h237.sq (t:=66114900068282) rfl
  have h949 : Residue 71 106007636592001 949 63191761600872 := h474.bit (t:=76114250650319) rfl
  have h1898 : Residue 71 106007636592001 1898 83508387106344 := h949.sq (t:=37668972374040) rfl
  have h3797 : Residue 71 106007636592001 3797 33386650933798 := h1898.bit (t:=4670693705020058) rfl
  have h7594 : Residue 71 106007636592001 7594 82100440540967 := h3797.sq (t:=10514982659837) rfl
  have h15188 : Residue 71 106007636592001 15188 103924374343015 := h7594.sq (t:=63584875144074) rfl
  have h30377 : Residue 71 106007636592001 30377 84362249136275 := h15188.bit (t:=7233625718069700) rfl
  have h60755 : Residue 71 106007636592001 60755 75288373994899 := h30377.bit (t:=4766696446382476) rfl
  have h121510 : Residue 71 106007636592001 121510 80728016256067 := h60755.sq (t:=53471046436134) rfl
  have h243021 : Residue 71 106007636592001 243021 53236005001586 := h121510.bit (t:=4364854364165133) rfl
  have h486042 : Residue 71 106007636592001 486042 88521872411258 := h243021.sq (t:=26734604408138) rfl
  have h972084 : Residue 71 106007636592001 972084 1656401313694 := h486042.sq (t:=73920352788870) rfl
  have h1944168 : Residue 71 106007636592001 1944168 26324267435226 := h972084.sq (t:=25881770410) rfl
  have h3888336 : Residue 71 106007636592001 3888336 7839589030342 := h1944168.sq (t:=6536954112734) rfl
  have h7776673 : Residue 71 106007636592001 7776673 88510390345799 := h3888336.bit (t:=41163073038645) rfl
  have h15553346 : Residue 71 106007636592001 15553346 22878421475736 := h7776673.sq (t:=73901177792665) rfl
  have h31106692 : Residue 71 106007636592001 31106692 14936257885369 := h15553346.sq (t:=4937589272327) rfl
  have h62213384 : Residue 71 106007636592001 62213384 74471793141426 := h31106692.sq (t:=2104488004735) rfl
  have h124426769 : Residue 71 106007636592001 124426769 29863517196807 := h62213384.bit (t:=3714538110571989) rfl
  have h248853539 : Residue 71 106007636592001 248853539 5366184312985 := h124426769.bit (t:=597314569501694) rfl
  have h497707079 : Residue 71 106007636592001 497707079 24802796170997 := h248853539.bit (t:=19286453178978) rfl
  have h995414159 : Residue 71 106007636592001 995414159 73662406693276 := h497707079.bit (t:=412023972565363) rfl
  have h1990828318 : Residue 71 106007636592001 1990828318 61800477195402 := h995414159.sq (t:=51186408208774) rfl
  have h3981656636 : Residue 71 106007636592001 3981656636 51118911392591 := h1990828318.sq (t:=36028526853013) rfl
  have h7963313273 : Residue 71 106007636592001 7963313273 62444347920591 := h3981656636.bit (t:=1750186743182360) rfl
  have h15926626546 : Residue 71 106007636592001 15926626546 62788254702132 := h7963313273.sq (t:=36783166879149) rfl
  have h31853253093 : Residue 71 106007636592001 31853253093 101284020036282 := h15926626546.bit (t:=2640450432864822) rfl
  have h63706506187 : Residue 71 106007636592001 63706506187 29971304647435 := h31853253093.bit (t:=6870732771334769) rfl
  have h127413012375 : Residue 71 106007636592001 127413012375 30742657770935 := h63706506187.bit (t:=601634168174040) rfl
  have h254826024750 : Residue 71 106007636592001 254826024750 65667588158618 := h127413012375.sq (t:=8915499271607) rfl
  have h509652049500 : Residue 71 106007636592001 509652049500 90361196524690 := h254826024750.sq (t:=40678504617234) rfl
  have h1019304099000 : Residue 71 106007636592001 1019304099000 18320531887034 := h509652049500.sq (t:=77024128637066) rfl
  have h2038608198000 : Residue 71 106007636592001 2038608198000 48479405519 := h1019304099000.sq (t:=3166204807637) rfl
  have h4077216396000 : Residue 71 106007636592001 4077216396000 63664303472763 := h2038608198000.sq (t:=22170598) rfl
  have h8154432792000 : Residue 71 106007636592001 8154432792000 101907940438666 := h4077216396000.sq (t:=38234448639503) rfl
  have f13 : Tests 71 106007636592001 106007626296000 13 := Tests.leaf prime_13.arith (t:=8154432792000) rfl
    (h8154432792000.miss (by decide) (by decide) (by decide))
  have h39 : Residue 71 106007636592001 39 13421409065724 := h19.bit (t:=3261481032898592) rfl
  have h78 : Residue 71 106007636592001 78 2475493993979 := h39.sq (t:=1699257026197) rfl
  have h157 : Residue 71 106007636592001 157 47428263009886 := h78.bit (t:=4104355313425) rfl
  have h314 : Residue 71 106007636592001 314 52716418917749 := h157.sq (t:=21219604591247) rfl
  have h628 : Residue 71 106007636592001 628 90315420699174 := h314.sq (t:=26215288943827) rfl
  have h1256 : Residue 71 106007636592001 1256 73772924993746 := h628.sq (t:=76946109528530) rfl
  have h2513 : Residue 71 106007636592001 2513 81163764773772 := h1256.bit (t:=3645148304726864) rfl
  have h5027 : Residue 71 106007636592001 5027 43071383100624 := h2513.bit (t:=4412102199486240) rfl
  have h10054 : Residue 71 106007636592001 10054 54037989289873 := h5027.sq (t:=17500098123503) rfl
  have h20109 : Residue 71 106007636592001 20109 90340222110539 := h10054.bit (t:=1955778008134620) rfl
  have h40218 : Residue 71 106007636592001 40218 190404066360 := h20109.sq (t:=76988375492161) rfl
  have h80437 : Residue 71 106007636592001 80437 22833551534549 := h40218.bit (t:=24281395051) rfl
  have h160875 : Residue 71 106007636592001 160875 87674091644333 := h80437.bit (t:=349195091631138) rfl
  have h321750 : Residue 71 106007636592001 321750 93433663847159 := h160875.sq (t:=72511251007730) rfl
  have h643500 : Residue 71 106007636592001 643500 43484680873583 := h321750.sq (t:=82351138281698) rfl
  have h1287000 : Residue 71 106007636592001 1287000 25250390351879 := h643500.sq (t:=17837558986010) rfl
  have h2574000 : Residue 71 106007636592001 2574000 29374114893704 := h1287000.sq (t:=6014493232937) rfl
  have h5148000 : Residue 71 106007636592001 5148000 20770411105327 := h2574000.sq (t:=8139400646289) rfl
  have h10296000 : Residue 71 106007636592001 10296000 64466814381346 := h5148000.sq (t:=4069612259583) rfl
  have f10296001 : Tests 71 106007636592001 106007626296000 10296001 := Tests.leaf prime_10296001.arith (t:=10296000) rfl
    (h10296000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h106007626296000 (((f2.pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f3))).pair ((f3.pair (f5.pair f5)).pair ((f5.pair f11).pair (f13.pair f10296001))))

theorem hit_7526542198032071 : Preimage 720719999 7526542198032071 :=
  ray_pin (a:=10296000) (b:=70) (k:=70) prime_10296001 prime_71 (by decide) rfl rfl
    ord_71_106007636592001_106007626296000 ord_10296001_71_70 rfl rfl (by decide)

theorem ord_17_720720001_720720000 : Order 17 720720001 720720000 := by
  have h0 := Residue.one 17 720720001
  have h1 : Residue 17 720720001 1 17 := h0.bit (t:=0) rfl
  have h2 : Residue 17 720720001 2 289 := h1.sq (t:=0) rfl
  have h5 : Residue 17 720720001 5 1419857 := h2.bit (t:=0) rfl
  have h10 : Residue 17 720720001 10 140057652 := h5.sq (t:=2797) rfl
  have h21 : Residue 17 720720001 21 62946465 := h10.bit (t:=462696303) rfl
  have h42 : Residue 17 720720001 42 511858588 := h21.sq (t:=5497637) rfl
  have h85 : Residue 17 720720001 85 102621014 := h42.bit (t:=6179912634) rfl
  have h171 : Residue 17 720720001 171 713797412 := h85.bit (t:=248401920) rfl
  have h343 : Residue 17 720720001 343 669219291 := h171.bit (t:=12018002357) rfl
  have h687 : Residue 17 720720001 687 227527966 := h343.bit (t:=10563777611) rfl
  have h1374 : Residue 17 720720001 1374 702987632 := h687.sq (t:=71829524) rfl
  have h2749 : Residue 17 720720001 2749 21209949 := h1374.bit (t:=11656756259) rfl
  have h5498 : Residue 17 720720001 5498 43478417 := h2749.sq (t:=624184) rfl
  have h10997 : Residue 17 720720001 10997 465530902 := h5498.bit (t:=44589211) rfl
  have h21994 : Residue 17 720720001 21994 378715663 := h10997.sq (t:=300697941) rfl
  have h43989 : Residue 17 720720001 43989 157269054 := h21994.bit (t:=3383053619) rfl
  have h87978 : Residue 17 720720001 87978 225497074 := h43989.sq (t:=34317842) rfl
  have h175957 : Residue 17 720720001 175957 97184749 := h87978.bit (t:=1199400343) rfl
  have h351914 : Residue 17 720720001 351914 545648224 := h175957.sq (t:=13104777) rfl
  have h703828 : Residue 17 720720001 703828 592450636 := h351914.sq (t:=413103540) rfl
  have h1407656 : Residue 17 720720001 1407656 661954624 := h703828.sq (t:=487009872) rfl
  have h2815312 : Residue 17 720720001 2815312 9560574 := h1407656.sq (t:=607980802) rfl
  have h5630625 : Residue 17 720720001 5630625 411365085 := h2815312.bit (t:=2156007) rfl
  have h11261250 : Residue 17 720720001 11261250 341862530 := h5630625.sq (t:=234794695) rfl
  have h22522500 : Residue 17 720720001 22522500 180003628 := h11261250.sq (t:=162157272) rfl
  have h45045000 : Residue 17 720720001 45045000 71165527 := h22522500.sq (t:=44956857) rfl
  have h90090000 : Residue 17 720720001 90090000 353760684 := h45045000.sq (t:=7027045) rfl
  have h180180000 : Residue 17 720720001 180180000 571306746 := h90090000.sq (t:=173641110) rfl
  have h360360000 : Residue 17 720720001 360360000 720720000 := h180180000.sq (t:=452868516) rfl
  have h720720000 : Residue 17 720720001 720720000 1 := h360360000.sq (t:=720719999) rfl
  have f2 : Tests 17 720720001 720720000 2 := Tests.leaf primeTwo.arith (t:=360360000) rfl
    (h360360000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 17 720720001 3 4913 := h1.bit (t:=0) rfl
  have h7 : Residue 17 720720001 7 410338673 := h3.bit (t:=0) rfl
  have h14 : Residue 17 720720001 14 469536462 := h7.sq (t:=233624467) rfl
  have h28 : Residue 17 720720001 28 117102660 := h14.sq (t:=305894784) rfl
  have h57 : Residue 17 720720001 57 289468712 := h28.bit (t:=323456488) rfl
  have h114 : Residue 17 720720001 114 524517241 := h57.sq (t:=116261703) rfl
  have h229 : Residue 17 720720001 229 189165144 := h114.bit (t:=6489360233) rfl
  have h458 : Residue 17 720720001 458 591531148 := h229.sq (t:=49649588) rfl
  have h916 : Residue 17 720720001 916 550218545 := h458.sq (t:=485499359) rfl
  have h1832 : Residue 17 720720001 1832 33064235 := h916.sq (t:=420052790) rfl
  have h3665 : Residue 17 720720001 3665 13311915 := h1832.bit (t:=25786910) rfl
  have h7331 : Residue 17 720720001 7331 141542949 := h3665.bit (t:=4179876) rfl
  have h14663 : Residue 17 720720001 14663 101160184 := h7331.bit (t:=472562033) rfl
  have h29326 : Residue 17 720720001 29326 613675024 := h14663.sq (t:=14198832) rfl
  have h58652 : Residue 17 720720001 58652 705831669 := h29326.sq (t:=522528907) rfl
  have h117304 : Residue 17 720720001 117304 669114668 := h58652.sq (t:=691250893) rfl
  have h234609 : Residue 17 720720001 234609 106998934 := h117304.bit (t:=10560474874) rfl
  have h469218 : Residue 17 720720001 469218 607331170 := h234609.sq (t:=15885186) rfl
  have h938437 : Residue 17 720720001 938437 73586110 := h469218.bit (t:=8700285190) rfl
  have h1876875 : Residue 17 720720001 1876875 653561252 := h938437.bit (t:=127724448) rfl
  have h3753750 : Residue 17 720720001 3753750 89306957 := h1876875.sq (t:=592660547) rfl
  have h7507500 : Residue 17 720720001 7507500 713453510 := h3753750.sq (t:=11066339) rfl
  have h15015000 : Residue 17 720720001 15015000 502739819 := h7507500.sq (t:=706260281) rfl
  have h30030000 : Residue 17 720720001 30030000 347385497 := h15015000.sq (t:=350687264) rfl
  have h60060000 : Residue 17 720720001 60060000 431697944 := h30030000.sq (t:=167439065) rfl
  have h120120000 : Residue 17 720720001 120120000 57648056 := h60060000.sq (t:=258579080) rfl
  have h240240000 : Residue 17 720720001 240240000 57648055 := h120120000.sq (t:=4611081) rfl
  have f3 : Tests 17 720720001 720720000 3 := Tests.leaf primeThree.arith (t:=240240000) rfl
    (h240240000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 17 720720001 4 83521 := h2.sq (t:=0) rfl
  have h8 : Residue 17 720720001 8 489277432 := h4.sq (t:=9) rfl
  have h17 : Residue 17 720720001 17 528634606 := h8.bit (t:=5646674002) rfl
  have h34 : Residue 17 720720001 34 502631666 := h17.sq (t:=387743570) rfl
  have h68 : Residue 17 720720001 68 710999161 := h34.sq (t:=350536395) rfl
  have h137 : Residue 17 720720001 137 487846304 := h68.bit (t:=11923960353) rfl
  have h274 : Residue 17 720720001 274 296803389 := h137.sq (t:=330217027) rfl
  have h549 : Residue 17 720720001 549 349532395 := h274.bit (t:=2077878062) rfl
  have h1099 : Residue 17 720720001 1099 153416383 := h549.bit (t:=2881756042) rfl
  have h2199 : Residue 17 720720001 2199 133675923 := h1099.bit (t:=555169790) rfl
  have h4398 : Residue 17 720720001 4398 324468317 := h2199.sq (t:=24793612) rfl
  have h8797 : Residue 17 720720001 8797 663885176 := h4398.bit (t:=2483287137) rfl
  have h17595 : Residue 17 720720001 17595 485478270 := h8797.bit (t:=10396048322) rfl
  have h35191 : Residue 17 720720001 35191 275715908 := h17595.bit (t:=5559323392) rfl
  have h70382 : Residue 17 720720001 70382 180467633 := h35191.sq (t:=105476831) rfl
  have h140765 : Residue 17 720720001 140765 644773883 := h70382.bit (t:=768211830) rfl
  have h281531 : Residue 17 720720001 281531 148420287 := h140765.bit (t:=9806120426) rfl
  have h563062 : Residue 17 720720001 563062 347957682 := h281531.sq (t:=30564687) rfl
  have h1126125 : Residue 17 720720001 1126125 542614345 := h563062.bit (t:=2855848763) rfl
  have h2252250 : Residue 17 720720001 2252250 160616538 := h1126125.sq (t:=408522487) rfl
  have h4504500 : Residue 17 720720001 4504500 22991138 := h2252250.sq (t:=35794306) rfl
  have h9009000 : Residue 17 720720001 9009000 521961622 := h4504500.sq (t:=733422) rfl
  have h18018000 : Residue 17 720720001 18018000 60214547 := h9009000.sq (t:=378016337) rfl
  have h36036000 : Residue 17 720720001 36036000 696584419 := h18018000.sq (t:=5030790) rfl
  have h72072000 : Residue 17 720720001 72072000 53350468 := h36036000.sq (t:=673257093) rfl
  have h144144000 : Residue 17 720720001 144144000 683549818 := h72072000.sq (t:=3949206) rfl
  have f5 : Tests 17 720720001 720720000 5 := Tests.leaf five_prime.arith (t:=144144000) rfl
    (h144144000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 17 720720001 6 24137569 := h3.sq (t:=0) rfl
  have h12 : Residue 17 720720001 12 116341372 := h6.sq (t:=808389) rfl
  have h24 : Residue 17 720720001 24 67102116 := h12.sq (t:=18780268) rfl
  have h49 : Residue 17 720720001 49 84309352 := h24.bit (t:=106207400) rfl
  have h98 : Residue 17 720720001 98 419357452 := h49.sq (t:=9862452) rfl
  have h196 : Residue 17 720720001 196 597205378 := h98.sq (t:=244006926) rfl
  have h392 : Residue 17 720720001 392 572784600 := h196.sq (t:=494858284) rfl
  have h785 : Residue 17 720720001 785 120513427 := h392.bit (t:=7738646573) rfl
  have h1571 : Residue 17 720720001 1571 130860523 := h785.bit (t:=342573070) rfl
  have h3142 : Residue 17 720720001 3142 607593295 := h1571.sq (t:=23760234) rfl
  have h6284 : Residue 17 720720001 6284 246173677 := h3142.sq (t:=512223348) rfl
  have h12568 : Residue 17 720720001 12568 305695693 := h6284.sq (t:=84084636) rfl
  have h25136 : Residue 17 720720001 25136 489488444 := h12568.sq (t:=129661805) rfl
  have h50273 : Residue 17 720720001 50273 503853747 := h25136.bit (t:=5651545565) rfl
  have h100546 : Residue 17 720720001 100546 711376978 := h50273.sq (t:=352243031) rfl
  have h201093 : Residue 17 720720001 201093 695015990 := h100546.bit (t:=11936636238) rfl
  have h402187 : Residue 17 720720001 402187 535793871 := h201093.bit (t:=11393887829) rfl
  have h804375 : Residue 17 720720001 804375 388968870 := h402187.bit (t:=6771390027) rfl
  have h1608750 : Residue 17 720720001 1608750 303472406 := h804375.sq (t:=209924494) rfl
  have h3217500 : Residue 17 720720001 3217500 378446201 := h1608750.sq (t:=127782635) rfl
  have h6435000 : Residue 17 720720001 6435000 164372334 := h3217500.sq (t:=198720067) rfl
  have h12870000 : Residue 17 720720001 12870000 714959678 := h6435000.sq (t:=37487878) rfl
  have h25740000 : Residue 17 720720001 25740000 92938290 := h12870000.sq (t:=709245394) rfl
  have h51480000 : Residue 17 720720001 51480000 679979522 := h25740000.sq (t:=11984578) rfl
  have h102960000 : Residue 17 720720001 102960000 178526485 := h51480000.sq (t:=641541999) rfl
  have f7 : Tests 17 720720001 720720000 7 := Tests.leaf prime_7.arith (t:=102960000) rfl
    (h102960000.miss (by decide) (by decide) (by decide))
  have h15 : Residue 17 720720001 15 54199843 := h7.bit (t:=3971615950) rfl
  have h31 : Residue 17 720720001 31 190807782 := h15.bit (t:=69291251) rfl
  have h62 : Residue 17 720720001 62 623483916 := h31.sq (t:=50515608) rfl
  have h124 : Residue 17 720720001 124 82288599 := h62.sq (t:=539366457) rfl
  have h249 : Residue 17 720720001 249 21066741 := h124.bit (t:=159720876) rfl
  have h499 : Residue 17 720720001 499 476550056 := h249.bit (t:=10468321) rfl
  have h999 : Residue 17 720720001 999 332767754 := h499.bit (t:=5356725558) rfl
  have h1999 : Residue 17 720720001 1999 584807021 := h999.bit (t:=2611949751) rfl
  have h3999 : Residue 17 720720001 3999 585250090 := h1999.bit (t:=8066915407) rfl
  have h7998 : Residue 17 720720001 7998 518404362 := h3999.sq (t:=475243738) rfl
  have h15996 : Residue 17 720720001 15996 280465645 := h7998.sq (t:=372881399) rfl
  have h31992 : Residue 17 720720001 31992 603809 := h15996.sq (t:=109142216) rfl
  have h63984 : Residue 17 720720001 63984 621707976 := h31992.sq (t:=505) rfl
  have h127968 : Residue 17 720720001 127968 614118421 := h63984.sq (t:=536298155) rfl
  have h255937 : Residue 17 720720001 255937 593912616 := h127968.bit (t:=8895832481) rfl
  have h511875 : Residue 17 720720001 511875 410339784 := h255937.bit (t:=8320078968) rfl
  have h1023750 : Residue 17 720720001 1023750 532500924 := h511875.sq (t:=233625732) rfl
  have h2047500 : Residue 17 720720001 2047500 107817721 := h1023750.sq (t:=393436055) rfl
  have h4095000 : Residue 17 720720001 4095000 137744608 := h2047500.sq (t:=16129233) rfl
  have h8190000 : Residue 17 720720001 8190000 304667800 := h4095000.sq (t:=26325864) rfl
  have h16380000 : Residue 17 720720001 16380000 329888697 := h8190000.sq (t:=128791303) rfl
  have h32760000 : Residue 17 720720001 32760000 183120817 := h16380000.sq (t:=150996992) rfl
  have h65520000 : Residue 17 720720001 65520000 78460081 := h32760000.sq (t:=46527408) rfl
  have f11 : Tests 17 720720001 720720000 11 := Tests.leaf prime_11.arith (t:=65520000) rfl
    (h65520000.miss (by decide) (by decide) (by decide))
  have h13 : Residue 17 720720001 13 536363322 := h6.bit (t:=13742615) rfl
  have h26 : Residue 17 720720001 26 653791498 := h13.sq (t:=399164186) rfl
  have h52 : Residue 17 720720001 52 518565802 := h26.sq (t:=593078202) rfl
  have h105 : Residue 17 720720001 105 494621928 := h52.bit (t:=6342932540) rfl
  have h211 : Residue 17 720720001 211 140004402 := h105.bit (t:=5770707726) rfl
  have h422 : Residue 17 720720001 422 261540867 := h211.sq (t:=27196737) rfl
  have h845 : Residue 17 720720001 845 390466595 := h422.bit (t:=1613472118) rfl
  have h1691 : Residue 17 720720001 1691 703906418 := h845.bit (t:=3596252007) rfl
  have h3383 : Residue 17 720720001 3383 58756001 := h1691.bit (t:=11687246307) rfl
  have h6767 : Residue 17 720720001 6767 428593573 := h3383.bit (t:=81430444) rfl
  have h13535 : Residue 17 720720001 13535 347357583 := h6767.bit (t:=4332850010) rfl
  have h27070 : Residue 17 720720001 27070 507149732 := h13535.sq (t:=167412157) rfl
  have h54140 : Residue 17 720720001 54140 484885288 := h27070.sq (t:=356866536) rfl
  have h108281 : Residue 17 720720001 108281 518499109 := h54140.bit (t:=5545750939) rfl
  have h216562 : Residue 17 720720001 216562 268136169 := h108281.sq (t:=373017712) rfl
  have h433125 : Residue 17 720720001 433125 669349236 := h216562.bit (t:=1695872301) rfl
  have h866250 : Residue 17 720720001 866250 294143671 := h433125.sq (t:=621640025) rfl
  have h1732500 : Residue 17 720720001 1732500 364668929 := h866250.sq (t:=120047312) rfl
  have h3465000 : Residue 17 720720001 3465000 216692351 := h1732500.sq (t:=184514690) rfl
  have h6930000 : Residue 17 720720001 6930000 250756276 := h3465000.sq (t:=65150925) rfl
  have h13860000 : Residue 17 720720001 13860000 132303879 := h6930000.sq (t:=87244297) rfl
  have h27720000 : Residue 17 720720001 27720000 184799378 := h13860000.sq (t:=24287263) rfl
  have h55440000 : Residue 17 720720001 55440000 248682588 := h27720000.sq (t:=47384296) rfl
  have f13 : Tests 17 720720001 720720000 13 := Tests.leaf prime_13.arith (t:=55440000) rfl
    (h55440000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h720720000 ((((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f3))).pair (((f3.pair f5).pair (f5.pair f5)).pair ((f5.pair f7).pair (f11.pair f13))))

theorem prime_720720001 : Prime 720720001 := lucas (a:=17) (k:=720720000) (by decide) rfl ord_17_720720001_720720000

theorem hit_519437319841440001 : Preimage 720719999 519437319841440001 :=
  square_pin prime_720720001 rfl rfl (by decide)

theorem collision15 : Pack (Preimage 720719999) 15 := by
  have chain : Pack (Above 720719999 0) 15 := by
    refine insert_above (y:=41785680907657) (by decide) hit_41785680907657 ?_
    refine insert_above (y:=72660178288751) (by decide) hit_72660178288751 ?_
    refine insert_above (y:=129893236236761) (by decide) hit_129893236236761 ?_
    refine insert_above (y:=157454388440101) (by decide) hit_157454388440101 ?_
    refine insert_above (y:=181686385946861) (by decide) hit_181686385946861 ?_
    refine insert_above (y:=206209158014521) (by decide) hit_206209158014521 ?_
    refine insert_above (y:=324852671545001) (by decide) hit_324852671545001 ?_
    refine insert_above (y:=476112242761093) (by decide) hit_476112242761093 ?_
    refine insert_above (y:=693507978684271) (by decide) hit_693507978684271 ?_
    refine insert_above (y:=1578823781808331) (by decide) hit_1578823781808331 ?_
    refine insert_above (y:=3351072250680157) (by decide) hit_3351072250680157 ?_
    refine insert_above (y:=4679243879310113) (by decide) hit_4679243879310113 ?_
    refine insert_above (y:=6744831859920079) (by decide) hit_6744831859920079 ?_
    refine insert_above (y:=7526542198032071) (by decide) hit_7526542198032071 ?_
    refine insert_above (y:=519437319841440001) (by decide) hit_519437319841440001 ?_
    exact .nil
  exact chain.mono (fun _ h => h.1)


end Spectrum.Records
