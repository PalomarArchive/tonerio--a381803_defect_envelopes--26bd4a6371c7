module

public import Defect.OuterWitnesses

@[expose] public section

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Spectrum.Records
open Arithmetic (Order Tests Residue certifyOrder)

def Inner (d n : Nat) := Repeated n ∧ defect n=d ∧ n*n < 4*((d+2)*(d+2)*(d+2))

theorem inner_pin {p q a b k n d : Nat} (hp : Prime p) (hq : Prime q) (ne : p≠q)
    (ep : p=a+1) (eq : q=b+1) (f : Arithmetic.Order q (p*p) (p*a)) (o : Arithmetic.Order p q k)
    (e : n=q*sq p) (bill : d+1+k=p*b) (near : n*n < 4*((d+2)*(d+2)*(d+2))) : Inner d n := by
  have r : Ray n p q := ⟨hp,hq,ne,e,(full_iff hp hq ne).mpr ⟨a,ep,f⟩⟩
  have cost := ray_formula r eq o
  refine ⟨?_,Nat.succ.inj (Grid.cancel (cost.trans bill.symm)),near⟩
  rw [e]
  exact ⟨Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hp.pos),p,hp,Nat.dvd_mul_left _ _⟩

theorem ord_71_241_240 : Order 71 241 240 := by
  have h0 := Residue.one 71 241
  have h1 : Residue 71 241 1 71 := h0.bit (t:=0) rfl
  have h3 : Residue 71 241 3 26 := h1.bit (t:=1485) rfl
  have h7 : Residue 71 241 7 37 := h3.bit (t:=199) rfl
  have h15 : Residue 71 241 15 76 := h7.bit (t:=403) rfl
  have h30 : Residue 71 241 30 233 := h15.sq (t:=23) rfl
  have h60 : Residue 71 241 60 64 := h30.sq (t:=225) rfl
  have h120 : Residue 71 241 120 240 := h60.sq (t:=16) rfl
  have h240 : Residue 71 241 240 1 := h120.sq (t:=239) rfl
  have f2 : Tests 71 241 240 2 := Tests.leaf primeTwo.arith (t:=120) rfl
    (h120.miss (by decide) (by decide) (by decide))
  have h2 : Residue 71 241 2 221 := h1.sq (t:=20) rfl
  have h5 : Residue 71 241 5 203 := h2.bit (t:=14388) rfl
  have h10 : Residue 71 241 10 239 := h5.sq (t:=170) rfl
  have h20 : Residue 71 241 20 4 := h10.sq (t:=237) rfl
  have h40 : Residue 71 241 40 16 := h20.sq (t:=0) rfl
  have h80 : Residue 71 241 80 15 := h40.sq (t:=1) rfl
  have f3 : Tests 71 241 240 3 := Tests.leaf primeThree.arith (t:=80) rfl
    (h80.miss (by decide) (by decide) (by decide))
  have h6 : Residue 71 241 6 194 := h3.sq (t:=2) rfl
  have h12 : Residue 71 241 12 40 := h6.sq (t:=156) rfl
  have h24 : Residue 71 241 24 154 := h12.sq (t:=6) rfl
  have h48 : Residue 71 241 48 98 := h24.sq (t:=98) rfl
  have f5 : Tests 71 241 240 5 := Tests.leaf five_prime.arith (t:=48) rfl
    (h48.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h240 ((f2.pair (f2.pair f2)).pair (f2.pair (f3.pair f5)))

theorem prime_241 : Prime 241 := lucas (a:=71) (k:=240) (by decide) rfl ord_71_241_240

theorem ord_241_71_70 : Order 241 71 70 := by
  have h0 := Residue.one 241 71
  have h1 : Residue 241 71 1 28 := h0.bit (t:=3) rfl
  have h2 : Residue 241 71 2 3 := h1.sq (t:=11) rfl
  have h4 : Residue 241 71 4 9 := h2.sq (t:=0) rfl
  have h8 : Residue 241 71 8 10 := h4.sq (t:=1) rfl
  have h17 : Residue 241 71 17 31 := h8.bit (t:=339) rfl
  have h35 : Residue 241 71 35 70 := h17.bit (t:=3261) rfl
  have h70 : Residue 241 71 70 1 := h35.sq (t:=69) rfl
  have f2 : Tests 241 71 70 2 := Tests.leaf primeTwo.arith (t:=35) rfl
    (h35.miss (by decide) (by decide) (by decide))
  have h3 : Residue 241 71 3 13 := h1.bit (t:=2661) rfl
  have h7 : Residue 241 71 7 46 := h3.bit (t:=573) rfl
  have h14 : Residue 241 71 14 57 := h7.sq (t:=29) rfl
  have f5 : Tests 241 71 70 5 := Tests.leaf five_prime.arith (t:=14) rfl
    (h14.miss (by decide) (by decide) (by decide))
  have h5 : Residue 241 71 5 39 := h2.bit (t:=30) rfl
  have h10 : Residue 241 71 10 30 := h5.sq (t:=21) rfl
  have f7 : Tests 241 71 70 7 := Tests.leaf prime_7.arith (t:=10) rfl
    (h10.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h70 (f2.pair (f5.pair f7))

theorem ord_71_58081_57840 : Order 71 58081 57840 := by
  have h0 := Residue.one 71 58081
  have h1 : Residue 71 58081 1 71 := h0.bit (t:=0) rfl
  have h3 : Residue 71 58081 3 9425 := h1.bit (t:=6) rfl
  have h7 : Residue 71 58081 7 16666 := h3.bit (t:=108589) rfl
  have h14 : Residue 71 58081 14 12214 := h7.sq (t:=4782) rfl
  have h28 : Residue 71 58081 28 29788 := h14.sq (t:=2568) rfl
  have h56 : Residue 71 58081 56 21507 := h28.sq (t:=15277) rfl
  have h112 : Residue 71 58081 112 52046 := h56.sq (t:=7963) rfl
  have h225 : Residue 71 58081 225 24693 := h112.bit (t:=3311303) rfl
  have h451 : Residue 71 58081 451 6709 := h225.bit (t:=745370) rfl
  have h903 : Residue 71 58081 903 25569 := h451.bit (t:=55022) rfl
  have h1807 : Residue 71 58081 1807 8398 := h903.bit (t:=799193) rfl
  have h3615 : Residue 71 58081 3615 37431 := h1807.bit (t:=86213) rfl
  have h7230 : Residue 71 58081 7230 49879 := h3615.sq (t:=24122) rfl
  have h14460 : Residue 71 58081 14460 15006 := h7230.sq (t:=42835) rfl
  have h28920 : Residue 71 58081 28920 58080 := h14460.sq (t:=3876) rfl
  have h57840 : Residue 71 58081 57840 1 := h28920.sq (t:=58079) rfl
  have f2 : Tests 71 58081 57840 2 := Tests.leaf primeTwo.arith (t:=28920) rfl
    (h28920.miss (by decide) (by decide) (by decide))
  have h2 : Residue 71 58081 2 5041 := h1.sq (t:=0) rfl
  have h4 : Residue 71 58081 4 30284 := h2.sq (t:=437) rfl
  have h9 : Residue 71 58081 9 28180 := h4.bit (t:=1121116) rfl
  have h18 : Residue 71 58081 18 28968 := h9.sq (t:=13672) rfl
  have h37 : Residue 71 58081 37 39228 := h18.bit (t:=1025796) rfl
  have h75 : Residue 71 58081 75 24144 := h37.bit (t:=1881120) rfl
  have h150 : Residue 71 58081 150 31820 := h75.sq (t:=10036) rfl
  have h301 : Residue 71 58081 301 16594 := h150.bit (t:=1237726) rfl
  have h602 : Residue 71 58081 602 56896 := h301.sq (t:=4740) rfl
  have h1205 : Residue 71 58081 1205 32979 := h602.bit (t:=3957197) rfl
  have h2410 : Residue 71 58081 2410 47716 := h1205.sq (t:=18725) rfl
  have h4820 : Residue 71 58081 4820 41456 := h2410.sq (t:=39200) rfl
  have h9640 : Residue 71 58081 9640 41227 := h4820.sq (t:=29589) rfl
  have h19280 : Residue 71 58081 19280 41226 := h9640.sq (t:=29263) rfl
  have f3 : Tests 71 58081 57840 3 := Tests.leaf primeThree.arith (t:=19280) rfl
    (h19280.miss (by decide) (by decide) (by decide))
  have h5 : Residue 71 58081 5 1167 := h2.bit (t:=31064) rfl
  have h11 : Residue 71 58081 11 47335 := h5.bit (t:=1664) rfl
  have h22 : Residue 71 58081 22 11488 := h11.sq (t:=38577) rfl
  have h45 : Residue 71 58081 45 14575 := h22.bit (t:=161329) rfl
  have h90 : Residue 71 58081 90 28408 := h45.sq (t:=3657) rfl
  have h180 : Residue 71 58081 180 37050 := h90.sq (t:=13894) rfl
  have h361 : Residue 71 58081 361 42827 := h180.bit (t:=1678033) rfl
  have h723 : Residue 71 58081 723 40996 := h361.bit (t:=2242123) rfl
  have h1446 : Residue 71 58081 1446 40200 := h723.sq (t:=28936) rfl
  have h2892 : Residue 71 58081 2892 52337 := h1446.sq (t:=27823) rfl
  have h5784 : Residue 71 58081 5784 3528 := h2892.sq (t:=47161) rfl
  have h11568 : Residue 71 58081 11568 17450 := h5784.sq (t:=214) rfl
  have f5 : Tests 71 58081 57840 5 := Tests.leaf five_prime.arith (t:=11568) rfl
    (h11568.miss (by decide) (by decide) (by decide))
  have h15 : Residue 71 58081 15 54060 := h7.bit (t:=339536) rfl
  have h30 : Residue 71 58081 30 21923 := h15.sq (t:=50317) rfl
  have h60 : Residue 71 58081 60 55735 := h30.sq (t:=8274) rfl
  have h120 : Residue 71 58081 120 44102 := h60.sq (t:=53483) rfl
  have h240 : Residue 71 58081 240 27957 := h120.sq (t:=33487) rfl
  have f241 : Tests 71 58081 57840 241 := Tests.leaf prime_241.arith (t:=240) rfl
    (h240.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h57840 ((f2.pair (f2.pair f2)).pair ((f2.pair f3).pair (f5.pair f241)))

theorem inner_4123751 : Inner 16799 4123751 :=
  inner_pin (a:=240) (b:=70) (k:=70) prime_241 prime_71 (by decide) rfl rfl
    ord_71_58081_57840 ord_241_71_70 rfl rfl (by decide)

theorem ord_241_5041_4970 : Order 241 5041 4970 := by
  have h0 := Residue.one 241 5041
  have h1 : Residue 241 5041 1 241 := h0.bit (t:=0) rfl
  have h2 : Residue 241 5041 2 2630 := h1.sq (t:=11) rfl
  have h4 : Residue 241 5041 4 648 := h2.sq (t:=1372) rfl
  have h9 : Residue 241 5041 9 3830 := h4.bit (t:=20074) rfl
  have h19 : Residue 241 5041 19 2010 := h9.bit (t:=701290) rfl
  have h38 : Residue 241 5041 38 2259 := h19.sq (t:=801) rfl
  have h77 : Residue 241 5041 77 4874 := h38.bit (t:=243967) rfl
  have h155 : Residue 241 5041 155 1596 := h77.bit (t:=1135720) rfl
  have h310 : Residue 241 5041 310 1511 := h155.sq (t:=505) rfl
  have h621 : Residue 241 5041 621 1970 := h310.bit (t:=109151) rfl
  have h1242 : Residue 241 5041 1242 4371 := h621.sq (t:=769) rfl
  have h2485 : Residue 241 5041 2485 5040 := h1242.bit (t:=913401) rfl
  have h4970 : Residue 241 5041 4970 1 := h2485.sq (t:=5039) rfl
  have f2 : Tests 241 5041 4970 2 := Tests.leaf primeTwo.arith (t:=2485) rfl
    (h2485.miss (by decide) (by decide) (by decide))
  have h3 : Residue 241 5041 3 3705 := h1.bit (t:=2776) rfl
  have h7 : Residue 241 5041 7 1324 := h3.bit (t:=656261) rfl
  have h15 : Residue 241 5041 15 1170 := h7.bit (t:=83806) rfl
  have h31 : Residue 241 5041 31 1696 := h15.bit (t:=65444) rfl
  have h62 : Residue 241 5041 62 3046 := h31.sq (t:=570) rfl
  have h124 : Residue 241 5041 124 2676 := h62.sq (t:=1840) rfl
  have h248 : Residue 241 5041 248 2756 := h124.sq (t:=1420) rfl
  have h497 : Residue 241 5041 497 969 := h248.bit (t:=363127) rfl
  have h994 : Residue 241 5041 994 1335 := h497.sq (t:=186) rfl
  have f5 : Tests 241 5041 4970 5 := Tests.leaf five_prime.arith (t:=994) rfl
    (h994.miss (by decide) (by decide) (by decide))
  have h5 : Residue 241 5041 5 4938 := h2.bit (t:=330682) rfl
  have h11 : Residue 241 5041 11 982 := h5.bit (t:=1165742) rfl
  have h22 : Residue 241 5041 22 1493 := h11.sq (t:=191) rfl
  have h44 : Residue 241 5041 44 927 := h22.sq (t:=442) rfl
  have h88 : Residue 241 5041 88 2359 := h44.sq (t:=170) rfl
  have h177 : Residue 241 5041 177 3476 := h88.bit (t:=266045) rfl
  have h355 : Residue 241 5041 355 2453 := h177.bit (t:=577643) rfl
  have h710 : Residue 241 5041 710 3296 := h355.sq (t:=1193) rfl
  have f7 : Tests 241 5041 4970 7 := Tests.leaf prime_7.arith (t:=710) rfl
    (h710.miss (by decide) (by decide) (by decide))
  have h8 : Residue 241 5041 8 1501 := h4.sq (t:=83) rfl
  have h17 : Residue 241 5041 17 2090 := h8.bit (t:=107711) rfl
  have h35 : Residue 241 5041 35 70 := h17.bit (t:=208830) rfl
  have h70 : Residue 241 5041 70 4900 := h35.sq (t:=0) rfl
  have f71 : Tests 241 5041 4970 71 := Tests.leaf prime_71.arith (t:=70) rfl
    (h70.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h4970 ((f2.pair f5).pair (f7.pair f71))

theorem inner_1214881 : Inner 16799 1214881 :=
  inner_pin (a:=70) (b:=240) (k:=240) prime_71 prime_241 (by decide) rfl rfl
    ord_241_5041_4970 ord_71_241_240 rfl rfl (by decide)

theorem ord_421_1681_1640 : Order 421 1681 1640 := by
  have h0 := Residue.one 421 1681
  have h1 : Residue 421 1681 1 421 := h0.bit (t:=0) rfl
  have h3 : Residue 421 1681 3 552 := h1.bit (t:=44389) rfl
  have h6 : Residue 421 1681 6 443 := h3.sq (t:=181) rfl
  have h12 : Residue 421 1681 12 1253 := h6.sq (t:=116) rfl
  have h25 : Residue 421 1681 25 1227 := h12.bit (t:=393202) rfl
  have h51 : Residue 421 1681 51 1616 := h25.bit (t:=377053) rfl
  have h102 : Residue 421 1681 102 863 := h51.sq (t:=1553) rfl
  have h205 : Residue 421 1681 205 905 := h102.bit (t:=186524) rfl
  have h410 : Residue 421 1681 410 378 := h205.sq (t:=487) rfl
  have h820 : Residue 421 1681 820 1680 := h410.sq (t:=84) rfl
  have h1640 : Residue 421 1681 1640 1 := h820.sq (t:=1679) rfl
  have f2 : Tests 421 1681 1640 2 := Tests.leaf primeTwo.arith (t:=820) rfl
    (h820.miss (by decide) (by decide) (by decide))
  have h2 : Residue 421 1681 2 736 := h1.sq (t:=105) rfl
  have h5 : Residue 421 1681 5 1151 := h2.bit (t:=135665) rfl
  have h10 : Residue 421 1681 10 173 := h5.sq (t:=788) rfl
  have h20 : Residue 421 1681 20 1352 := h10.sq (t:=17) rfl
  have h41 : Residue 421 1681 41 913 := h20.bit (t:=457791) rfl
  have h82 : Residue 421 1681 82 1474 := h41.sq (t:=495) rfl
  have h164 : Residue 421 1681 164 824 := h82.sq (t:=1292) rfl
  have h328 : Residue 421 1681 328 1533 := h164.sq (t:=403) rfl
  have f5 : Tests 421 1681 1640 5 := Tests.leaf five_prime.arith (t:=328) rfl
    (h328.miss (by decide) (by decide) (by decide))
  have h40 : Residue 421 1681 40 657 := h20.sq (t:=1087) rfl
  have f41 : Tests 421 1681 1640 41 := Tests.leaf prime_41.arith (t:=40) rfl
    (h40.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1640 ((f2.pair f2).pair (f2.pair (f5.pair f41)))

theorem inner_707701 : Inner 16799 707701 :=
  inner_pin (a:=40) (b:=420) (k:=420) prime_41 prime_421 (by decide) rfl rfl
    ord_421_1681_1640 ord_41_421_420 rfl rfl (by decide)

theorem ord_601_841_812 : Order 601 841 812 := by
  have h0 := Residue.one 601 841
  have h1 : Residue 601 841 1 601 := h0.bit (t:=0) rfl
  have h3 : Residue 601 841 3 358 := h1.bit (t:=258123) rfl
  have h6 : Residue 601 841 6 332 := h3.sq (t:=152) rfl
  have h12 : Residue 601 841 12 53 := h6.sq (t:=131) rfl
  have h25 : Residue 601 841 25 322 := h12.bit (t:=2007) rfl
  have h50 : Residue 601 841 50 241 := h25.sq (t:=123) rfl
  have h101 : Residue 601 841 101 135 := h50.bit (t:=41506) rfl
  have h203 : Residue 601 841 203 41 := h101.bit (t:=13024) rfl
  have h406 : Residue 601 841 406 840 := h203.sq (t:=1) rfl
  have h812 : Residue 601 841 812 1 := h406.sq (t:=839) rfl
  have f2 : Tests 601 841 812 2 := Tests.leaf primeTwo.arith (t:=406) rfl
    (h406.miss (by decide) (by decide) (by decide))
  have h7 : Residue 601 841 7 215 := h3.bit (t:=91589) rfl
  have h14 : Residue 601 841 14 811 := h7.sq (t:=54) rfl
  have h29 : Residue 601 841 29 137 := h14.bit (t:=470024) rfl
  have h58 : Residue 601 841 58 267 := h29.sq (t:=22) rfl
  have h116 : Residue 601 841 116 645 := h58.sq (t:=84) rfl
  have f7 : Tests 601 841 812 7 := Tests.leaf prime_7.arith (t:=116) rfl
    (h116.miss (by decide) (by decide) (by decide))
  have h28 : Residue 601 841 28 59 := h14.sq (t:=782) rfl
  have f29 : Tests 601 841 812 29 := Tests.leaf prime_29.arith (t:=28) rfl
    (h28.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h812 ((f2.pair f2).pair (f7.pair f29))

theorem inner_505441 : Inner 16799 505441 :=
  inner_pin (a:=28) (b:=600) (k:=600) prime_29 prime_601 (by decide) rfl rfl
    ord_601_841_812 ord_29_601_600 rfl rfl (by decide)

theorem ord_1051_289_272 : Order 1051 289 272 := by
  have h0 := Residue.one 1051 289
  have h1 : Residue 1051 289 1 184 := h0.bit (t:=3) rfl
  have h2 : Residue 1051 289 2 43 := h1.sq (t:=117) rfl
  have h4 : Residue 1051 289 4 115 := h2.sq (t:=6) rfl
  have h8 : Residue 1051 289 8 220 := h4.sq (t:=45) rfl
  have h17 : Residue 1051 289 17 65 := h8.bit (t:=176015) rfl
  have h34 : Residue 1051 289 34 179 := h17.sq (t:=14) rfl
  have h68 : Residue 1051 289 68 251 := h34.sq (t:=110) rfl
  have h136 : Residue 1051 289 136 288 := h68.sq (t:=217) rfl
  have h272 : Residue 1051 289 272 1 := h136.sq (t:=287) rfl
  have f2 : Tests 1051 289 272 2 := Tests.leaf primeTwo.arith (t:=136) rfl
    (h136.miss (by decide) (by decide) (by decide))
  have h16 : Residue 1051 289 16 137 := h8.sq (t:=167) rfl
  have f17 : Tests 1051 289 272 17 := Tests.leaf prime_17.arith (t:=16) rfl
    (h16.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h272 ((f2.pair f2).pair (f2.pair (f2.pair f17)))

theorem inner_303739 : Inner 16799 303739 :=
  inner_pin (a:=16) (b:=1050) (k:=1050) prime_17 prime_1051 (by decide) rfl rfl
    ord_1051_289_272 ord_17_1051_1050 rfl rfl (by decide)

theorem ord_3_281_280 : Order 3 281 280 := by
  have h0 := Residue.one 3 281
  have h1 : Residue 3 281 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 281 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 281 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 281 8 98 := h4.sq (t:=23) rfl
  have h17 : Residue 3 281 17 150 := h8.bit (t:=102) rfl
  have h35 : Residue 3 281 35 60 := h17.bit (t:=240) rfl
  have h70 : Residue 3 281 70 228 := h35.sq (t:=12) rfl
  have h140 : Residue 3 281 140 280 := h70.sq (t:=184) rfl
  have h280 : Residue 3 281 280 1 := h140.sq (t:=279) rfl
  have f2 : Tests 3 281 280 2 := Tests.leaf primeTwo.arith (t:=140) rfl
    (h140.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 281 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 281 7 220 := h3.bit (t:=7) rfl
  have h14 : Residue 3 281 14 68 := h7.sq (t:=172) rfl
  have h28 : Residue 3 281 28 128 := h14.sq (t:=16) rfl
  have h56 : Residue 3 281 56 86 := h28.sq (t:=58) rfl
  have f5 : Tests 3 281 280 5 := Tests.leaf five_prime.arith (t:=56) rfl
    (h56.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 281 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 281 10 39 := h5.sq (t:=210) rfl
  have h20 : Residue 3 281 20 116 := h10.sq (t:=5) rfl
  have h40 : Residue 3 281 40 249 := h20.sq (t:=47) rfl
  have f7 : Tests 3 281 280 7 := Tests.leaf prime_7.arith (t:=40) rfl
    (h40.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h280 ((f2.pair f2).pair (f2.pair (f5.pair f7)))

theorem prime_281 : Prime 281 := lucas (a:=3) (k:=280) (by decide) rfl ord_3_281_280

theorem ord_1280161_563_562 : Order 1280161 563 562 := by
  have h0 := Residue.one 1280161 563
  have h1 : Residue 1280161 563 1 462 := h0.bit (t:=2273) rfl
  have h2 : Residue 1280161 563 2 67 := h1.sq (t:=379) rfl
  have h4 : Residue 1280161 563 4 548 := h2.sq (t:=7) rfl
  have h8 : Residue 1280161 563 8 225 := h4.sq (t:=533) rfl
  have h17 : Residue 1280161 563 17 41 := h8.bit (t:=115112168) rfl
  have h35 : Residue 1280161 563 35 245 := h17.bit (t:=3822292) rfl
  have h70 : Residue 1280161 563 70 347 := h35.sq (t:=106) rfl
  have h140 : Residue 1280161 563 140 490 := h70.sq (t:=213) rfl
  have h281 : Residue 1280161 563 281 562 := h140.bit (t:=545944326) rfl
  have h562 : Residue 1280161 563 562 1 := h281.sq (t:=561) rfl
  have f2 : Tests 1280161 563 562 2 := Tests.leaf primeTwo.arith (t:=281) rfl
    (h281.miss (by decide) (by decide) (by decide))
  have f281 : Tests 1280161 563 562 281 := Tests.leaf prime_281.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h562 (f2.pair f281)

theorem prime_563 : Prime 563 := lucas (a:=1280161) (k:=562) (by decide) rfl ord_1280161_563_562

theorem ord_3_127_126 : Order 3 127 126 := by
  have h0 := Residue.one 3 127
  have h1 : Residue 3 127 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 127 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 127 7 28 := h3.bit (t:=17) rfl
  have h15 : Residue 3 127 15 66 := h7.bit (t:=18) rfl
  have h31 : Residue 3 127 31 114 := h15.bit (t:=102) rfl
  have h63 : Residue 3 127 63 126 := h31.bit (t:=306) rfl
  have h126 : Residue 3 127 126 1 := h63.sq (t:=125) rfl
  have f2 : Tests 3 127 126 2 := Tests.leaf primeTwo.arith (t:=63) rfl
    (h63.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 127 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 127 5 116 := h2.bit (t:=1) rfl
  have h10 : Residue 3 127 10 121 := h5.sq (t:=105) rfl
  have h21 : Residue 3 127 21 108 := h10.bit (t:=345) rfl
  have h42 : Residue 3 127 42 107 := h21.sq (t:=91) rfl
  have f3 : Tests 3 127 126 3 := Tests.leaf primeThree.arith (t:=42) rfl
    (h42.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 127 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 127 9 125 := h4.bit (t:=154) rfl
  have h18 : Residue 3 127 18 4 := h9.sq (t:=123) rfl
  have f7 : Tests 3 127 126 7 := Tests.leaf prime_7.arith (t:=18) rfl
    (h18.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h126 ((f2.pair f3).pair (f3.pair f7))

theorem prime_127 : Prime 127 := lucas (a:=3) (k:=126) (by decide) rfl ord_3_127_126

theorem ord_17_1280161_1280160 : Order 17 1280161 1280160 := by
  have h0 := Residue.one 17 1280161
  have h1 : Residue 17 1280161 1 17 := h0.bit (t:=0) rfl
  have h2 : Residue 17 1280161 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 1280161 4 83521 := h2.sq (t:=0) rfl
  have h9 : Residue 17 1280161 9 162262 := h4.bit (t:=92635) rfl
  have h19 : Residue 17 1280161 19 611391 := h9.bit (t:=349637) rfl
  have h39 : Residue 17 1280161 39 6204 := h19.bit (t:=4963893) rfl
  have h78 : Residue 17 1280161 78 84786 := h39.sq (t:=30) rfl
  have h156 : Residue 17 1280161 156 561781 := h78.sq (t:=5615) rfl
  have h312 : Residue 17 1280161 312 1080792 := h156.sq (t:=246529) rfl
  have h625 : Residue 17 1280161 625 907141 := h312.bit (t:=15512027) rfl
  have h1250 : Residue 17 1280161 1250 660988 := h625.sq (t:=642813) rfl
  have h2500 : Residue 17 1280161 2500 268615 := h1250.sq (t:=341289) rfl
  have h5000 : Residue 17 1280161 5000 303782 := h2500.sq (t:=56363) rfl
  have h10001 : Residue 17 1280161 10001 176662 := h5000.bit (t:=1225486) rfl
  have h20002 : Residue 17 1280161 20002 417225 := h10001.sq (t:=24379) rfl
  have h40005 : Residue 17 1280161 40005 532560 := h20002.bit (t:=2311665) rfl
  have h80010 : Residue 17 1280161 80010 484050 := h40005.sq (t:=221550) rfl
  have h160020 : Residue 17 1280161 160020 375153 := h80010.sq (t:=183027) rfl
  have h320040 : Residue 17 1280161 320040 153230 := h160020.sq (t:=109939) rfl
  have h640080 : Residue 17 1280161 640080 1280160 := h320040.sq (t:=18340) rfl
  have h1280160 : Residue 17 1280161 1280160 1 := h640080.sq (t:=1280159) rfl
  have f2 : Tests 17 1280161 1280160 2 := Tests.leaf primeTwo.arith (t:=640080) rfl
    (h640080.miss (by decide) (by decide) (by decide))
  have h3 : Residue 17 1280161 3 4913 := h1.bit (t:=0) rfl
  have h6 : Residue 17 1280161 6 1094671 := h3.sq (t:=18) rfl
  have h13 : Residue 17 1280161 13 500156 := h6.bit (t:=15912981) rfl
  have h26 : Residue 17 1280161 26 1043487 := h13.sq (t:=195409) rfl
  have h52 : Residue 17 1280161 52 1137721 := h26.sq (t:=850568) rfl
  have h104 : Residue 17 1280161 104 1162072 := h52.sq (t:=1011129) rfl
  have h208 : Residue 17 1280161 208 218148 := h104.sq (t:=1054876) rfl
  have h416 : Residue 17 1280161 416 1125051 := h208.sq (t:=37173) rfl
  have h833 : Residue 17 1280161 833 1147166 := h416.bit (t:=16808491) rfl
  have h1666 : Residue 17 1280161 1666 965649 := h833.sq (t:=1027987) rfl
  have h3333 : Residue 17 1280161 3333 1001102 := h1666.bit (t:=12382915) rfl
  have h6667 : Residue 17 1280161 6667 1277925 := h3333.bit (t:=13308863) rfl
  have h13335 : Residue 17 1280161 13335 504206 := h6667.bit (t:=21686779) rfl
  have h26670 : Residue 17 1280161 26670 357929 := h13335.sq (t:=198587) rfl
  have h53340 : Residue 17 1280161 53340 1056966 := h26670.sq (t:=100075) rfl
  have h106680 : Residue 17 1280161 106680 1103032 := h53340.sq (t:=872684) rfl
  have h213360 : Residue 17 1280161 213360 496853 := h106680.sq (t:=950411) rfl
  have h426720 : Residue 17 1280161 426720 496852 := h213360.sq (t:=192837) rfl
  have f3 : Tests 17 1280161 1280160 3 := Tests.leaf primeThree.arith (t:=426720) rfl
    (h426720.miss (by decide) (by decide) (by decide))
  have h7 : Residue 17 1280161 7 687153 := h3.bit (t:=320) rfl
  have h15 : Residue 17 1280161 15 1167052 := h7.bit (t:=6270341) rfl
  have h31 : Residue 17 1280161 31 307043 := h15.bit (t:=18086925) rfl
  have h62 : Residue 17 1280161 62 507326 := h31.sq (t:=73643) rfl
  have h125 : Residue 17 1280161 125 1073919 := h62.bit (t:=3417893) rfl
  have h250 : Residue 17 1280161 250 1133178 := h125.sq (t:=900903) rfl
  have h500 : Residue 17 1280161 500 5253 := h250.sq (t:=1003071) rfl
  have h1000 : Residue 17 1280161 1000 710628 := h500.sq (t:=21) rfl
  have h2000 : Residue 17 1280161 2000 643909 := h1000.sq (t:=394475) rfl
  have h4000 : Residue 17 1280161 4000 255601 := h2000.sq (t:=323880) rfl
  have h8001 : Residue 17 1280161 8001 1010198 := h4000.bit (t:=867579) rfl
  have h16002 : Residue 17 1280161 16002 455639 := h8001.sq (t:=797165) rfl
  have h32004 : Residue 17 1280161 32004 628629 := h16002.sq (t:=162172) rfl
  have h64008 : Residue 17 1280161 64008 240390 := h32004.sq (t:=308691) rfl
  have h128016 : Residue 17 1280161 128016 884560 := h64008.sq (t:=45140) rfl
  have h256032 : Residue 17 1280161 256032 468951 := h128016.sq (t:=611209) rfl
  have f5 : Tests 17 1280161 1280160 5 := Tests.leaf five_prime.arith (t:=256032) rfl
    (h256032.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 1280161 5 139696 := h2.bit (t:=1) rfl
  have h11 : Residue 17 1280161 11 807922 := h5.bit (t:=259150) rfl
  have h22 : Residue 17 1280161 22 506277 := h11.sq (t:=509887) rfl
  have h44 : Residue 17 1280161 44 4987 := h22.sq (t:=200222) rfl
  have h89 : Residue 17 1280161 89 339743 := h44.bit (t:=330) rfl
  have h178 : Residue 17 1280161 178 869645 := h89.sq (t:=90164) rfl
  have h357 : Residue 17 1280161 357 941393 := h178.bit (t:=10043112) rfl
  have h714 : Residue 17 1280161 714 1164657 := h357.sq (t:=692272) rfl
  have h1428 : Residue 17 1280161 1428 616235 := h714.sq (t:=1059574) rfl
  have h2857 : Residue 17 1280161 2857 798204 := h1428.bit (t:=5042861) rfl
  have h5715 : Residue 17 1280161 5715 804579 := h2857.bit (t:=8460813) rfl
  have h11430 : Residue 17 1280161 11430 673405 := h5715.sq (t:=505676) rfl
  have h22860 : Residue 17 1280161 22860 302673 := h11430.sq (t:=354232) rfl
  have h45720 : Residue 17 1280161 45720 63447 := h22860.sq (t:=71562) rfl
  have h91440 : Residue 17 1280161 91440 695625 := h45720.sq (t:=3144) rfl
  have h182880 : Residue 17 1280161 182880 963591 := h91440.sq (t:=377994) rfl
  have f7 : Tests 17 1280161 1280160 7 := Tests.leaf prime_7.arith (t:=182880) rfl
    (h182880.miss (by decide) (by decide) (by decide))
  have h157 : Residue 17 1280161 157 589150 := h78.bit (t:=95462) rfl
  have h315 : Residue 17 1280161 315 1103429 := h157.bit (t:=4609311) rfl
  have h630 : Residue 17 1280161 630 831746 := h315.sq (t:=951095) rfl
  have h1260 : Residue 17 1280161 1260 1123955 := h630.sq (t:=540401) rfl
  have h2520 : Residue 17 1280161 2520 445776 := h1260.sq (t:=986809) rfl
  have h5040 : Residue 17 1280161 5040 690629 := h2520.sq (t:=155227) rfl
  have h10080 : Residue 17 1280161 10080 909617 := h5040.sq (t:=372584) rfl
  have f127 : Tests 17 1280161 1280160 127 := Tests.leaf prime_127.arith (t:=10080) rfl
    (h10080.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1280160 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f3.pair f3).pair (f5.pair (f7.pair f127))))

theorem prime_1280161 : Prime 1280161 := lucas (a:=17) (k:=1280160) (by decide) rfl ord_17_1280161_1280160

theorem ord_563_1280161_10080 : Order 563 1280161 10080 := by
  have h0 := Residue.one 563 1280161
  have h1 : Residue 563 1280161 1 563 := h0.bit (t:=0) rfl
  have h2 : Residue 563 1280161 2 316969 := h1.sq (t:=0) rfl
  have h4 : Residue 563 1280161 4 1031520 := h2.sq (t:=78481) rfl
  have h9 : Residue 563 1280161 9 64770 := h4.bit (t:=467949630) rfl
  have h19 : Residue 563 1280161 19 921081 := h9.bit (t:=1844979) rfl
  have h39 : Residue 563 1280161 39 355643 := h19.bit (t:=373112200) rfl
  have h78 : Residue 563 1280161 78 756488 := h39.sq (t:=98801) rfl
  have h157 : Residue 563 1280161 157 39225 := h78.bit (t:=251679527) rfl
  have h315 : Residue 563 1280161 315 969937 := h157.bit (t:=676658) rfl
  have h630 : Residue 563 1280161 630 266679 := h315.sq (t:=734890) rfl
  have h1260 : Residue 563 1280161 1260 905008 := h630.sq (t:=55553) rfl
  have h2520 : Residue 563 1280161 2520 153230 := h1260.sq (t:=639794) rfl
  have h5040 : Residue 563 1280161 5040 1280160 := h2520.sq (t:=18340) rfl
  have h10080 : Residue 563 1280161 10080 1 := h5040.sq (t:=1280159) rfl
  have f2 : Tests 563 1280161 10080 2 := Tests.leaf primeTwo.arith (t:=5040) rfl
    (h5040.miss (by decide) (by decide) (by decide))
  have h3 : Residue 563 1280161 3 511168 := h1.bit (t:=139) rfl
  have h6 : Residue 563 1280161 6 342675 := h3.sq (t:=204109) rfl
  have h13 : Residue 563 1280161 13 1227971 := h6.bit (t:=51642664) rfl
  have h26 : Residue 563 1280161 26 893653 := h13.sq (t:=1177908) rfl
  have h52 : Residue 563 1280161 52 46169 := h26.sq (t:=623840) rfl
  have h105 : Residue 563 1280161 105 915681 := h52.bit (t:=937442) rfl
  have h210 : Residue 563 1280161 210 803108 := h105.sq (t:=654973) rfl
  have h420 : Residue 563 1280161 420 223195 := h210.sq (t:=503829) rfl
  have h840 : Residue 563 1280161 840 1103032 := h420.sq (t:=38913) rfl
  have h1680 : Residue 563 1280161 1680 496853 := h840.sq (t:=950411) rfl
  have h3360 : Residue 563 1280161 3360 496852 := h1680.sq (t:=192837) rfl
  have f3 : Tests 563 1280161 10080 3 := Tests.leaf primeThree.arith (t:=3360) rfl
    (h3360.miss (by decide) (by decide) (by decide))
  have h7 : Residue 563 1280161 7 901875 := h3.bit (t:=114913517) rfl
  have h15 : Residue 563 1280161 15 908493 := h7.bit (t:=357714462) rfl
  have h31 : Residue 563 1280161 31 905173 := h15.bit (t:=362983574) rfl
  have h63 : Residue 563 1280161 63 433382 := h31.bit (t:=360335445) rfl
  have h126 : Residue 563 1280161 126 1136809 := h63.sq (t:=146715) rfl
  have h252 : Residue 563 1280161 252 651532 := h126.sq (t:=1009509) rfl
  have h504 : Residue 563 1280161 504 240390 := h252.sq (t:=331594) rfl
  have h1008 : Residue 563 1280161 1008 884560 := h504.sq (t:=45140) rfl
  have h2016 : Residue 563 1280161 2016 468951 := h1008.sq (t:=611209) rfl
  have f5 : Tests 563 1280161 10080 5 := Tests.leaf five_prime.arith (t:=2016) rfl
    (h2016.miss (by decide) (by decide) (by decide))
  have h5 : Residue 563 1280161 5 832827 := h2.bit (t:=44185256) rfl
  have h11 : Residue 563 1280161 11 140173 := h5.bit (t:=305037614) rfl
  have h22 : Residue 563 1280161 22 558901 := h11.sq (t:=15348) rfl
  have h45 : Residue 563 1280161 45 1198147 := h22.bit (t:=137376856) rfl
  have h90 : Residue 563 1280161 90 330302 := h45.sq (t:=1121387) rfl
  have h180 : Residue 563 1280161 180 250301 := h90.sq (t:=85223) rfl
  have h360 : Residue 563 1280161 360 791422 := h180.sq (t:=48939) rfl
  have h720 : Residue 563 1280161 720 569131 := h360.sq (t:=489273) rfl
  have h1440 : Residue 563 1280161 1440 1198619 := h720.sq (t:=253022) rfl
  have f7 : Tests 563 1280161 10080 7 := Tests.leaf prime_7.arith (t:=1440) rfl
    (h1440.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h10080 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f3).pair (f3.pair (f5.pair f7))))

theorem ord_1280161_316969_316406 : Order 1280161 316969 316406 := by
  have h0 := Residue.one 1280161 316969
  have h1 : Residue 1280161 316969 1 12285 := h0.bit (t:=4) rfl
  have h2 : Residue 1280161 316969 2 43981 := h1.sq (t:=476) rfl
  have h4 : Residue 1280161 316969 4 183523 := h2.sq (t:=6102) rfl
  have h9 : Residue 1280161 316969 9 67918 := h4.bit (t:=136028153379) rfl
  have h19 : Residue 1280161 316969 19 200923 := h9.bit (t:=18630202689) rfl
  have h38 : Residue 1280161 316969 38 246151 := h19.sq (t:=127362) rfl
  have h77 : Residue 1280161 316969 77 15593 := h38.bit (t:=244709602472) rfl
  have h154 : Residue 1280161 316969 154 26426 := h77.sq (t:=767) rfl
  have h308 : Residue 1280161 316969 308 50769 := h154.sq (t:=2203) rfl
  have h617 : Residue 1280161 316969 617 8298 := h308.bit (t:=10409863167) rfl
  have h1235 : Residue 1280161 316969 1235 206863 := h617.bit (t:=278095949) rfl
  have h2471 : Residue 1280161 316969 2471 12300 := h1235.bit (t:=172827735661) rfl
  have h4943 : Residue 1280161 316969 4943 154367 := h2471.bit (t:=611023657) rfl
  have h9887 : Residue 1280161 316969 9887 270329 := h4943.bit (t:=96240247400) rfl
  have h19775 : Residue 1280161 316969 19775 126114 := h9887.bit (t:=295143401623) rfl
  have h39550 : Residue 1280161 316969 39550 187483 := h19775.sq (t:=50177) rfl
  have h79101 : Residue 1280161 316969 79101 224710 := h39550.bit (t:=141961830651) rfl
  have h158203 : Residue 1280161 316969 158203 316968 := h79101.bit (t:=203935392028) rfl
  have h316406 : Residue 1280161 316969 316406 1 := h158203.sq (t:=316967) rfl
  have f2 : Tests 1280161 316969 316406 2 := Tests.leaf primeTwo.arith (t:=158203) rfl
    (h158203.miss (by decide) (by decide) (by decide))
  have h8 : Residue 1280161 316969 8 199527 := h4.sq (t:=106258) rfl
  have h17 : Residue 1280161 316969 17 99129 := h8.bit (t:=160787079960) rfl
  have h35 : Residue 1280161 316969 35 34025 := h17.bit (t:=39687089704) rfl
  have h70 : Residue 1280161 316969 70 129837 := h35.sq (t:=3652) rfl
  have h140 : Residue 1280161 316969 140 284242 := h70.sq (t:=53183) rfl
  have h281 : Residue 1280161 316969 281 131178 := h140.bit (t:=326305431754) rfl
  have h563 : Residue 1280161 316969 563 202016 := h281.bit (t:=69497600932) rfl
  have h1126 : Residue 1280161 316969 1126 71568 := h563.sq (t:=128752) rfl
  have f281 : Tests 1280161 316969 316406 281 := Tests.leaf prime_281.arith (t:=1126) rfl
    (h1126.miss (by decide) (by decide) (by decide))
  have h562 : Residue 1280161 316969 562 54612 := h281.sq (t:=54288) rfl
  have f563 : Tests 1280161 316969 316406 563 := Tests.leaf prime_563.arith (t:=562) rfl
    (h562.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h316406 (f2.pair (f281.pair f563))

theorem inner_405771352009 : Inner 720719999 405771352009 :=
  inner_pin (a:=562) (b:=1280160) (k:=10080) prime_563 prime_1280161 (by decide) rfl rfl
    ord_1280161_316969_316406 ord_563_1280161_10080 rfl rfl (by decide)

theorem ord_25741_28001_28000 : Order 25741 28001 28000 := by
  have h0 := Residue.one 25741 28001
  have h1 : Residue 25741 28001 1 25741 := h0.bit (t:=0) rfl
  have h3 : Residue 25741 28001 3 12242 := h1.bit (t:=609119779) rfl
  have h6 : Residue 25741 28001 6 5212 := h3.sq (t:=5352) rfl
  have h13 : Residue 25741 28001 13 7081 := h6.bit (t:=24972423) rfl
  have h27 : Residue 25741 28001 27 27056 := h13.bit (t:=46093645) rfl
  have h54 : Residue 25741 28001 54 24994 := h27.sq (t:=26142) rfl
  have h109 : Residue 25741 28001 109 15057 := h54.bit (t:=574279619) rfl
  have h218 : Residue 25741 28001 218 17153 := h109.sq (t:=8096) rfl
  have h437 : Residue 25741 28001 437 11006 := h218.bit (t:=270478063) rfl
  have h875 : Residue 25741 28001 875 11377 := h437.bit (t:=111355299) rfl
  have h1750 : Residue 25741 28001 1750 15507 := h875.sq (t:=4622) rfl
  have h3500 : Residue 25741 28001 3500 22462 := h1750.sq (t:=8587) rfl
  have h7000 : Residue 25741 28001 7000 19426 := h3500.sq (t:=18018) rfl
  have h14000 : Residue 25741 28001 14000 28000 := h7000.sq (t:=13476) rfl
  have h28000 : Residue 25741 28001 28000 1 := h14000.sq (t:=27999) rfl
  have f2 : Tests 25741 28001 28000 2 := Tests.leaf primeTwo.arith (t:=14000) rfl
    (h14000.miss (by decide) (by decide) (by decide))
  have h2 : Residue 25741 28001 2 11418 := h1.sq (t:=23663) rfl
  have h5 : Residue 25741 28001 5 26165 := h2.bit (t:=119848319) rfl
  have h10 : Residue 25741 28001 10 10776 := h5.sq (t:=24449) rfl
  have h21 : Residue 25741 28001 21 6624 := h10.bit (t:=106749792) rfl
  have h43 : Residue 25741 28001 43 11645 := h21.bit (t:=40335971) rfl
  have h87 : Residue 25741 28001 87 12453 := h43.bit (t:=124661072) rfl
  have h175 : Residue 25741 28001 175 24160 := h87.bit (t:=142560709) rfl
  have h350 : Residue 25741 28001 350 24755 := h175.sq (t:=20845) rfl
  have h700 : Residue 25741 28001 700 8140 := h350.sq (t:=21885) rfl
  have h1400 : Residue 25741 28001 1400 9234 := h700.sq (t:=2366) rfl
  have h2800 : Residue 25741 28001 2800 3711 := h1400.sq (t:=3045) rfl
  have h5600 : Residue 25741 28001 5600 23030 := h2800.sq (t:=491) rfl
  have f5 : Tests 25741 28001 28000 5 := Tests.leaf five_prime.arith (t:=5600) rfl
    (h5600.miss (by decide) (by decide) (by decide))
  have h7 : Residue 25741 28001 7 9301 := h3.bit (t:=137770623) rfl
  have h15 : Residue 25741 28001 15 11971 := h7.bit (t:=79526370) rfl
  have h31 : Residue 25741 28001 31 5675 := h15.bit (t:=131738506) rfl
  have h62 : Residue 25741 28001 62 4475 := h31.sq (t:=1150) rfl
  have h125 : Residue 25741 28001 125 19797 := h62.bit (t:=18409328) rfl
  have h250 : Residue 25741 28001 250 19213 := h125.sq (t:=13996) rfl
  have h500 : Residue 25741 28001 500 2186 := h250.sq (t:=13183) rfl
  have h1000 : Residue 25741 28001 1000 18426 := h500.sq (t:=170) rfl
  have h2000 : Residue 25741 28001 2000 5351 := h1000.sq (t:=12125) rfl
  have h4000 : Residue 25741 28001 4000 16179 := h2000.sq (t:=1022) rfl
  have f7 : Tests 25741 28001 28000 7 := Tests.leaf prime_7.arith (t:=4000) rfl
    (h4000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h28000 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f5).pair (f5.pair (f5.pair f7))))

theorem prime_28001 : Prime 28001 := lucas (a:=25741) (k:=28000) (by decide) rfl ord_25741_28001_28000

theorem ord_28001_25741_25740 : Order 28001 25741 25740 := by
  have h0 := Residue.one 28001 25741
  have h1 : Residue 28001 25741 1 2260 := h0.bit (t:=1) rfl
  have h3 : Residue 28001 25741 3 10665 := h1.bit (t:=5556035) rfl
  have h6 : Residue 28001 25741 6 18487 := h3.sq (t:=4418) rfl
  have h12 : Residue 28001 25741 12 5912 := h6.sq (t:=13277) rfl
  have h25 : Residue 28001 25741 25 23819 := h12.bit (t:=38020425) rfl
  have h50 : Residue 28001 25741 50 13121 := h25.sq (t:=22040) rfl
  have h100 : Residue 28001 25741 100 4833 := h50.sq (t:=6688) rfl
  have h201 : Residue 28001 25741 201 10052 := h100.bit (t:=25408657) rfl
  have h402 : Residue 28001 25741 402 9279 := h201.sq (t:=3925) rfl
  have h804 : Residue 28001 25741 804 21937 := h402.sq (t:=3344) rfl
  have h1608 : Residue 28001 25741 1608 3974 := h804.sq (t:=18695) rfl
  have h3217 : Residue 28001 25741 3217 6800 := h1608.bit (t:=17179236) rfl
  have h6435 : Residue 28001 25741 6435 14876 := h3217.bit (t:=50299764) rfl
  have h12870 : Residue 28001 25741 12870 25740 := h6435.sq (t:=8596) rfl
  have h25740 : Residue 28001 25741 25740 1 := h12870.sq (t:=25739) rfl
  have f2 : Tests 28001 25741 25740 2 := Tests.leaf primeTwo.arith (t:=12870) rfl
    (h12870.miss (by decide) (by decide) (by decide))
  have h2 : Residue 28001 25741 2 10882 := h1.sq (t:=198) rfl
  have h4 : Residue 28001 25741 4 9324 := h2.sq (t:=4600) rfl
  have h8 : Residue 28001 25741 8 9619 := h4.sq (t:=3377) rfl
  have h16 : Residue 28001 25741 16 12007 := h8.sq (t:=3594) rfl
  have h33 : Residue 28001 25741 33 20061 := h16.bit (t:=156825668) rfl
  have h67 : Residue 28001 25741 67 19817 := h33.bit (t:=437777344) rfl
  have h134 : Residue 28001 25741 134 8793 := h67.sq (t:=15256) rfl
  have h268 : Residue 28001 25741 268 16626 := h134.sq (t:=3003) rfl
  have h536 : Residue 28001 25741 536 17018 := h268.sq (t:=10738) rfl
  have h1072 : Residue 28001 25741 1072 333 := h536.sq (t:=11251) rfl
  have h2145 : Residue 28001 25741 2145 20505 := h1072.bit (t:=120624) rfl
  have h4290 : Residue 28001 25741 4290 1531 := h2145.sq (t:=16334) rfl
  have h8580 : Residue 28001 25741 8580 1530 := h4290.sq (t:=91) rfl
  have f3 : Tests 28001 25741 25740 3 := Tests.leaf primeThree.arith (t:=8580) rfl
    (h8580.miss (by decide) (by decide) (by decide))
  have h5 : Residue 28001 25741 5 16102 := h2.bit (t:=128814742) rfl
  have h10 : Residue 28001 25741 10 11052 := h5.sq (t:=10072) rfl
  have h20 : Residue 28001 25741 20 5659 := h10.sq (t:=4745) rfl
  have h40 : Residue 28001 25741 40 2477 := h20.sq (t:=1244) rfl
  have h80 : Residue 28001 25741 80 9171 := h40.sq (t:=238) rfl
  have h160 : Residue 28001 25741 160 11394 := h80.sq (t:=3267) rfl
  have h321 : Residue 28001 25741 321 13462 := h160.bit (t:=141221414) rfl
  have h643 : Residue 28001 25741 643 24988 := h321.bit (t:=197136616) rfl
  have h1287 : Residue 28001 25741 1287 1878 := h643.bit (t:=679221026) rfl
  have h2574 : Residue 28001 25741 2574 367 := h1287.sq (t:=137) rfl
  have h5148 : Residue 28001 25741 5148 5984 := h2574.sq (t:=5) rfl
  have f5 : Tests 28001 25741 25740 5 := Tests.leaf five_prime.arith (t:=5148) rfl
    (h5148.miss (by decide) (by decide) (by decide))
  have h9 : Residue 28001 25741 9 13536 := h4.bit (t:=94569840) rfl
  have h18 : Residue 28001 25741 18 24599 := h9.sq (t:=7117) rfl
  have h36 : Residue 28001 25741 36 17114 := h18.sq (t:=23507) rfl
  have h73 : Residue 28001 25741 73 10967 := h36.bit (t:=318603969) rfl
  have h146 : Residue 28001 25741 146 13137 := h73.sq (t:=4672) rfl
  have h292 : Residue 28001 25741 292 13105 := h146.sq (t:=6704) rfl
  have h585 : Residue 28001 25741 585 417 := h292.bit (t:=186819488) rfl
  have h1170 : Residue 28001 25741 1170 19443 := h585.sq (t:=6) rfl
  have h2340 : Residue 28001 25741 2340 23664 := h1170.sq (t:=14685) rfl
  have f11 : Tests 28001 25741 25740 11 := Tests.leaf prime_11.arith (t:=2340) rfl
    (h2340.miss (by decide) (by decide) (by decide))
  have h7 : Residue 28001 25741 7 2977 := h3.bit (t:=123728528) rfl
  have h15 : Residue 28001 25741 15 11771 := h7.bit (t:=9640638) rfl
  have h30 : Residue 28001 25741 30 18379 := h15.sq (t:=5382) rfl
  have h61 : Residue 28001 25741 61 3890 := h30.bit (t:=367444611) rfl
  have h123 : Residue 28001 25741 123 5817 := h61.bit (t:=16460663) rfl
  have h247 : Residue 28001 25741 247 23808 := h123.bit (t:=36808341) rfl
  have h495 : Residue 28001 25741 495 1385 := h247.bit (t:=616586419) rfl
  have h990 : Residue 28001 25741 990 13391 := h495.sq (t:=74) rfl
  have h1980 : Residue 28001 25741 1980 7075 := h990.sq (t:=6966) rfl
  have f13 : Tests 28001 25741 25740 13 := Tests.leaf prime_13.arith (t:=1980) rfl
    (h1980.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h25740 ((f2.pair (f2.pair f3)).pair ((f3.pair f5).pair (f11.pair f13)))

theorem prime_25741 : Prime 25741 := lucas (a:=28001) (k:=25740) (by decide) rfl ord_28001_25741_25740

theorem ord_25741_784056001_784028000 : Order 25741 784056001 784028000 := by
  have h0 := Residue.one 25741 784056001
  have h1 : Residue 25741 784056001 1 25741 := h0.bit (t:=0) rfl
  have h2 : Residue 25741 784056001 2 662599081 := h1.sq (t:=0) rfl
  have h5 : Residue 25741 784056001 5 6746405 := h2.bit (t:=14413849722296) rfl
  have h11 : Residue 25741 784056001 11 302697920 := h5.bit (t:=1494249605) rfl
  have h23 : Residue 25741 784056001 23 31391252 := h11.bit (t:=3008134183148) rfl
  have h46 : Residue 25741 784056001 46 495454693 := h23.sq (t:=1256811) rfl
  have h93 : Residue 25741 784056001 93 764510021 := h46.bit (t:=8059094055488) rfl
  have h186 : Residue 25741 784056001 186 718721133 := h93.sq (t:=745451308) rfl
  have h373 : Residue 25741 784056001 373 503709010 := h186.bit (t:=16958957865539) rfl
  have h747 : Residue 25741 784056001 747 624951016 := h373.bit (t:=8329861299084) rfl
  have h1495 : Residue 25741 784056001 1495 70310717 := h747.bit (t:=12822428566979) rfl
  have h2990 : Residue 25741 784056001 2990 741956932 := h1495.sq (t:=6305157) rfl
  have h5981 : Residue 25741 784056001 5981 584786157 := h2990.bit (t:=18073227896227) rfl
  have h11963 : Residue 25741 784056001 11963 232379891 := h5981.bit (t:=11227226866018) rfl
  have h23926 : Residue 25741 784056001 23926 119394722 := h11963.sq (t:=68873159) rfl
  have h47853 : Residue 25741 784056001 47853 172607437 := h23926.bit (t:=468002948007) rfl
  have h95706 : Residue 25741 784056001 95706 574941991 := h47853.sq (t:=37998978) rfl
  have h191413 : Residue 25741 784056001 191413 92094187 := h95706.bit (t:=10852414890834) rfl
  have h382826 : Residue 25741 784056001 382826 93701707 := h191413.sq (t:=10817262) rfl
  have h765652 : Residue 25741 784056001 765652 256763657 := h382826.sq (t:=11198192) rfl
  have h1531304 : Residue 25741 784056001 1531304 119744360 := h765652.sq (t:=84085289) rfl
  have h3062609 : Residue 25741 784056001 3062609 385412930 := h1531304.bit (t:=470747980670) rfl
  have h6125218 : Residue 25741 784056001 6125218 12234159 := h3062609.sq (t:=189454741) rfl
  have h12250437 : Residue 25741 784056001 12250437 400571300 := h6125218.bit (t:=4913902921) rfl
  have h24500875 : Residue 25741 784056001 24500875 48313102 := h12250437.bit (t:=5267905688898) rfl
  have h49001750 : Residue 25741 784056001 49001750 724429378 := h24500875.sq (t:=2977026) rfl
  have h98003500 : Residue 25741 784056001 98003500 87553588 := h49001750.sq (t:=669337296) rfl
  have h196007000 : Residue 25741 784056001 196007000 712000853 := h98003500.sq (t:=9776891) rfl
  have h392014000 : Residue 25741 784056001 392014000 784056000 := h196007000.sq (t:=646567609) rfl
  have h784028000 : Residue 25741 784056001 784028000 1 := h392014000.sq (t:=784055999) rfl
  have f2 : Tests 25741 784056001 784028000 2 := Tests.leaf primeTwo.arith (t:=392014000) rfl
    (h392014000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 25741 784056001 4 269535694 := h2.sq (t:=559956867) rfl
  have h9 : Residue 25741 784056001 9 163152852 := h4.bit (t:=2385123675424) rfl
  have h18 : Residue 25741 784056001 18 558975711 := h9.sq (t:=33950193) rfl
  have h37 : Residue 25741 784056001 37 245605815 := h18.bit (t:=10258035684246) rfl
  have h74 : Residue 25741 784056001 74 758942119 := h37.sq (t:=76936106) rfl
  have h149 : Residue 25741 784056001 149 119877466 := h74.bit (t:=18910179116835) rfl
  have h299 : Residue 25741 784056001 299 10597742 := h149.bit (t:=471795114854) rfl
  have h598 : Residue 25741 784056001 598 33635319 := h299.sq (t:=143245) rfl
  have h1196 : Residue 25741 784056001 1196 678988836 := h598.sq (t:=1442925) rfl
  have h2392 : Residue 25741 784056001 2392 535617735 := h1196.sq (t:=588001161) rfl
  have h4785 : Residue 25741 784056001 4785 463358752 := h2392.bit (t:=9418640674973) rfl
  have h9570 : Residue 25741 784056001 9570 163027323 := h4785.sq (t:=273834181) rfl
  have h19141 : Residue 25741 784056001 19141 536167 := h9570.bit (t:=872567686622) rfl
  have h38282 : Residue 25741 784056001 38282 510555523 := h19141.sq (t:=366) rfl
  have h76565 : Residue 25741 784056001 76565 720859323 := h38282.bit (t:=8557842484666) rfl
  have h153130 : Residue 25741 784056001 153130 356677890 := h76565.sq (t:=662756439) rfl
  have h306260 : Residue 25741 784056001 306260 93842408 := h153130.sq (t:=162257692) rfl
  have h612521 : Residue 25741 784056001 612521 646287895 := h306260.bit (t:=289118989929) rfl
  have h1225043 : Residue 25741 784056001 1225043 305663225 := h612521.bit (t:=13712933651300) rfl
  have h2450087 : Residue 25741 784056001 2450087 734649784 := h1225043.bit (t:=3067359742341) rfl
  have h4900175 : Residue 25741 784056001 4900175 497545928 := h2450087.bit (t:=17718993218168) rfl
  have h9800350 : Residue 25741 784056001 9800350 110432698 := h4900175.sq (t:=315732486) rfl
  have h19600700 : Residue 25741 784056001 19600700 471628983 := h9800350.sq (t:=15554221) rfl
  have h39201400 : Residue 25741 784056001 39201400 577221848 := h19600700.sq (t:=283696441) rfl
  have h78402800 : Residue 25741 784056001 78402800 22432512 := h39201400.sq (t:=424950592) rfl
  have h156805600 : Residue 25741 784056001 156805600 260460331 := h78402800.sq (t:=641813) rfl
  have f5 : Tests 25741 784056001 784028000 5 := Tests.leaf five_prime.arith (t:=156805600) rfl
    (h156805600.miss (by decide) (by decide) (by decide))
  have h3 : Residue 25741 784056001 3 392754268 := h1.bit (t:=21753) rfl
  have h6 : Residue 25741 784056001 6 382834884 := h3.sq (t:=196740940) rfl
  have h13 : Residue 25741 784056001 13 475828074 := h6.bit (t:=4811730990822) rfl
  have h26 : Residue 25741 784056001 26 449770833 := h13.sq (t:=288770643) rfl
  have h53 : Residue 25741 784056001 53 562246118 := h26.bit (t:=6641419434631) rfl
  have h106 : Residue 25741 784056001 106 365883549 := h53.sq (t:=403186375) rfl
  have h213 : Residue 25741 784056001 213 160587022 := h106.bit (t:=4395052806119) rfl
  have h427 : Residue 25741 784056001 427 411058428 := h213.bit (t:=846640852216) rfl
  have h854 : Residue 25741 784056001 854 723900855 := h427.sq (t:=215506329) rfl
  have h1709 : Residue 25741 784056001 1709 685482159 := h854.bit (t:=17204280336366) rfl
  have h3418 : Residue 25741 784056001 3418 226527969 := h1709.sq (t:=599301312) rfl
  have h6836 : Residue 25741 784056001 6836 64136931 := h3418.sq (t:=65448030) rfl
  have h13672 : Residue 25741 784056001 13672 29132266 := h6836.sq (t:=5246495) rfl
  have h27344 : Residue 25741 784056001 27344 48908322 := h13672.sq (t:=1082434) rfl
  have h54689 : Residue 25741 784056001 54689 424540306 := h27344.bit (t:=78531493538) rfl
  have h109378 : Residue 25741 784056001 109378 409427149 := h54689.sq (t:=229874487) rfl
  have h218757 : Residue 25741 784056001 218757 154787507 := h109378.bit (t:=5503406670434) rfl
  have h437515 : Residue 25741 784056001 437515 699381978 := h218757.bit (t:=786593118331) rfl
  have h875031 : Residue 25741 784056001 875031 474479558 := h437515.bit (t:=16058582435086) rfl
  have h1750062 : Residue 25741 784056001 1750062 438267177 := h875031.sq (t:=287136187) rfl
  have h3500125 : Residue 25741 784056001 3500125 509133979 := h1750062.bit (t:=6306032783810) rfl
  have h7000250 : Residue 25741 784056001 7000250 179057607 := h3500125.sq (t:=330610834) rfl
  have h14000500 : Residue 25741 784056001 14000500 7058438 := h7000250.sq (t:=40892011) rfl
  have h28001000 : Residue 25741 784056001 28001000 276528301 := h14000500.sq (t:=63543) rfl
  have h56002000 : Residue 25741 784056001 56002000 689641980 := h28001000.sq (t:=97528621) rfl
  have h112004000 : Residue 25741 784056001 112004000 200699346 := h56002000.sq (t:=606597054) rfl
  have f7 : Tests 25741 784056001 784028000 7 := Tests.leaf prime_7.arith (t:=112004000) rfl
    (h112004000.miss (by decide) (by decide) (by decide))
  have h27 : Residue 25741 784056001 27 180101487 := h13.bit (t:=7433245136229) rfl
  have h54 : Residue 25741 784056001 54 671656980 := h27.sq (t:=41370189) rfl
  have h109 : Residue 25741 784056001 109 598816442 := h54.bit (t:=14810625351958) rfl
  have h218 : Residue 25741 784056001 218 27654140 := h109.sq (t:=457341224) rfl
  have h437 : Residue 25741 784056001 437 548102580 := h218.bit (t:=25107221020) rfl
  have h875 : Residue 25741 784056001 875 447775368 := h437.bit (t:=9862840825032) rfl
  have h1750 : Residue 25741 784056001 1750 527610349 := h875.sq (t:=255725075) rfl
  have h3500 : Residue 25741 784056001 3500 602211968 := h1750.sq (t:=355041833) rfl
  have h7000 : Residue 25741 784056001 7000 197650484 := h3500.sq (t:=462542540) rfl
  have h14000 : Residue 25741 784056001 14000 478817099 := h7000.sq (t:=49825157) rfl
  have h28000 : Residue 25741 784056001 28000 610477803 := h14000.sq (t:=292409998) rfl
  have f28001 : Tests 25741 784056001 784028000 28001 := Tests.leaf prime_28001.arith (t:=28000) rfl
    (h28000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h784028000 (((f2.pair f2).pair (f2.pair (f2.pair f2))).pair ((f5.pair f5).pair (f5.pair (f7.pair f28001))))

theorem inner_20182385521741 : Inner 720719999 20182385521741 :=
  inner_pin (a:=28000) (b:=25740) (k:=25740) prime_28001 prime_25741 (by decide) rfl rfl
    ord_25741_784056001_784028000 ord_28001_25741_25740 rfl rfl (by decide)

theorem ord_28001_662599081_662573340 : Order 28001 662599081 662573340 := by
  have h0 := Residue.one 28001 662599081
  have h1 : Residue 28001 662599081 1 28001 := h0.bit (t:=0) rfl
  have h2 : Residue 28001 662599081 2 121456920 := h1.sq (t:=1) rfl
  have h4 : Residue 28001 662599081 4 162254847 := h2.sq (t:=22263513) rfl
  have h9 : Residue 28001 662599081 9 294310389 := h4.bit (t:=1112546241420) rfl
  have h19 : Residue 28001 662599081 19 333287648 := h9.bit (t:=3660445102033) rfl
  have h39 : Residue 28001 662599081 39 436738926 := h19.bit (t:=4694195247938) rfl
  have h78 : Residue 28001 662599081 78 111671832 := h39.sq (t:=287867724) rfl
  have h157 : Residue 28001 662599081 157 270733282 := h78.bit (t:=526999246382) rfl
  have h315 : Residue 28001 662599081 315 387383390 := h157.bit (t:=3097462153014) rfl
  have h631 : Residue 28001 662599081 631 361938336 := h315.bit (t:=6341685538244) rfl
  have h1263 : Residue 28001 662599081 1263 186165168 := h631.bit (t:=5535946484688) rfl
  have h2527 : Residue 28001 662599081 2527 230581153 := h1263.bit (t:=1464601806791) rfl
  have h5055 : Residue 28001 662599081 5055 218047106 := h2527.bit (t:=2246830576263) rfl
  have h10110 : Residue 28001 662599081 10110 466263664 := h5055.sq (t:=71754612) rfl
  have h20220 : Residue 28001 662599081 20220 585228620 := h10110.sq (t:=328104596) rfl
  have h40440 : Residue 28001 662599081 40440 447569797 := h20220.sq (t:=516892563) rfl
  have h80880 : Residue 28001 662599081 80880 541754020 := h40440.sq (t:=302322669) rfl
  have h161761 : Residue 28001 662599081 161761 31497513 := h80880.bit (t:=12403007251727) rfl
  have h323522 : Residue 28001 662599081 323522 286180894 := h161761.sq (t:=1497275) rfl
  have h647044 : Residue 28001 662599081 647044 203970269 := h323522.sq (t:=123603407) rfl
  have h1294088 : Residue 28001 662599081 1294088 548535137 := h647044.sq (t:=62788904) rfl
  have h2588177 : Residue 28001 662599081 2588177 445348472 := h1294088.bit (t:=12715446542337) rfl
  have h5176354 : Residue 28001 662599081 5176354 62481531 := h2588177.sq (t:=299329213) rfl
  have h10352708 : Residue 28001 662599081 10352708 32124220 := h5176354.sq (t:=5891861) rfl
  have h20705416 : Residue 28001 662599081 20705416 571904950 := h10352708.sq (t:=1557450) rfl
  have h41410833 : Residue 28001 662599081 41410833 147891898 := h20705416.bit (t:=13821985193242) rfl
  have h82821667 : Residue 28001 662599081 82821667 507271087 := h41410833.bit (t:=924296859757) rfl
  have h165643335 : Residue 28001 662599081 165643335 98911798 := h82821667.bit (t:=10874340593491) rfl
  have h331286670 : Residue 28001 662599081 331286670 662599080 := h165643335.sq (t:=14765404) rfl
  have h662573340 : Residue 28001 662599081 662573340 1 := h331286670.sq (t:=662599079) rfl
  have f2 : Tests 28001 662599081 662573340 2 := Tests.leaf primeTwo.arith (t:=331286670) rfl
    (h331286670.miss (by decide) (by decide) (by decide))
  have h3 : Residue 28001 662599081 3 456733228 := h1.bit (t:=33133) rfl
  have h6 : Residue 28001 662599081 6 474322153 := h3.sq (t:=314828751) rfl
  have h13 : Residue 28001 662599081 13 629317509 := h6.bit (t:=9507569957900) rfl
  have h26 : Residue 28001 662599081 26 126677970 := h13.sq (t:=597707631) rfl
  have h52 : Residue 28001 662599081 52 504932851 := h26.sq (t:=24218729) rfl
  have h105 : Residue 28001 662599081 105 257467405 := h52.bit (t:=10774322383516) rfl
  have h210 : Residue 28001 662599081 210 642826939 := h105.sq (t:=100044606) rfl
  have h421 : Residue 28001 662599081 421 89309868 := h210.bit (t:=17462678135813) rfl
  have h842 : Residue 28001 662599081 842 77339518 := h421.sq (t:=12037826) rfl
  have h1685 : Residue 28001 662599081 1685 564928415 := h842.bit (t:=252770061789) rfl
  have h3370 : Residue 28001 662599081 3370 97292895 := h1685.sq (t:=481654930) rfl
  have h6740 : Residue 28001 662599081 6740 381338000 := h3370.sq (t:=14286025) rfl
  have h13480 : Residue 28001 662599081 13480 628624464 := h6740.sq (t:=219467056) rfl
  have h26960 : Residue 28001 662599081 26960 497231449 := h13480.sq (t:=596391887) rfl
  have h53920 : Residue 28001 662599081 53920 379989491 := h26960.sq (t:=373135310) rfl
  have h107840 : Residue 28001 662599081 107840 512529104 := h53920.sq (t:=217917617) rfl
  have h215681 : Residue 28001 662599081 215681 603204907 := h107840.bit (t:=11100940531789) rfl
  have h431362 : Residue 28001 662599081 431362 336884491 := h215681.sq (t:=549134718) rfl
  have h862725 : Residue 28001 662599081 862725 552028638 := h431362.bit (t:=4796061555203) rfl
  have h1725451 : Residue 28001 662599081 1725451 463787118 := h862725.bit (t:=12877926126246) rfl
  have h3450902 : Residue 28001 662599081 3450902 52061147 := h1725451.sq (t:=324628417) rfl
  have h6901805 : Residue 28001 662599081 6901805 441692147 := h3450902.bit (t:=114538153302) rfl
  have h13803611 : Residue 28001 662599081 13803611 475793677 := h6901805.bit (t:=8244457206172) rfl
  have h27607222 : Residue 28001 662599081 27607222 628800815 := h13803611.sq (t:=341653994) rfl
  have h55214445 : Residue 28001 662599081 55214445 44397989 := h27607222.bit (t:=16708940181756) rfl
  have h110428890 : Residue 28001 662599081 110428890 181398358 := h55214445.sq (t:=2974923) rfl
  have h220857780 : Residue 28001 662599081 220857780 181398357 := h110428890.sq (t:=49661047) rfl
  have f3 : Tests 28001 662599081 662573340 3 := Tests.leaf primeThree.arith (t:=220857780) rfl
    (h220857780.miss (by decide) (by decide) (by decide))
  have h7 : Residue 28001 662599081 7 358626589 := h3.bit (t:=8815519876795) rfl
  have h15 : Residue 28001 662599081 15 567034519 := h7.bit (t:=5435101807042) rfl
  have h31 : Residue 28001 662599081 31 274441108 := h15.bit (t:=13587567304213) rfl
  have h63 : Residue 28001 662599081 63 238168508 := h31.bit (t:=3182885681076) rfl
  have h126 : Residue 28001 662599081 126 208530336 := h63.sq (t:=85608688) rfl
  have h252 : Residue 28001 662599081 252 279594445 := h126.sq (t:=65627771) rfl
  have h505 : Residue 28001 662599081 505 190577489 := h252.bit (t:=3303541672056) rfl
  have h1011 : Residue 28001 662599081 1011 61621155 := h505.bit (t:=1534849911086) rfl
  have h2022 : Residue 28001 662599081 2022 251061110 := h1011.sq (t:=5730715) rfl
  have h4044 : Residue 28001 662599081 4044 633801608 := h2022.sq (t:=95127932) rfl
  have h8088 : Residue 28001 662599081 8088 18585911 := h4044.sq (t:=606255713) rfl
  have h16176 : Residue 28001 662599081 16176 658405867 := h8088.sq (t:=521334) rfl
  have h32352 : Residue 28001 662599081 32352 314436380 := h16176.sq (t:=654239189) rfl
  have h64704 : Residue 28001 662599081 64704 356603463 := h32352.sq (t:=149215777) rfl
  have h129408 : Residue 28001 662599081 129408 283491668 := h64704.sq (t:=191920021) rfl
  have h258817 : Residue 28001 662599081 258817 17785572 := h129408.bit (t:=3396278617292) rfl
  have h517635 : Residue 28001 662599081 517635 108993741 := h258817.bit (t:=13367752203) rfl
  have h1035270 : Residue 28001 662599081 1035270 19382717 := h517635.sq (t:=17928844) rfl
  have h2070541 : Residue 28001 662599081 2070541 400450383 := h1035270.bit (t:=15876399626) rfl
  have h4141083 : Residue 28001 662599081 4141083 310067631 := h2070541.bit (t:=6776729319618) rfl
  have h8282166 : Residue 28001 662599081 8282166 493999799 := h4141083.sq (t:=145098202) rfl
  have h16564333 : Residue 28001 662599081 16564333 289844413 := h8282166.bit (t:=10312791960148) rfl
  have h33128667 : Residue 28001 662599081 33128667 221709111 := h16564333.bit (t:=3550198034018) rfl
  have h66257334 : Residue 28001 662599081 66257334 511448296 := h33128667.sq (t:=74185025) rfl
  have h132514668 : Residue 28001 662599081 132514668 371834729 := h66257334.sq (t:=394777727) rfl
  have f5 : Tests 28001 662599081 662573340 5 := Tests.leaf five_prime.arith (t:=132514668) rfl
    (h132514668.miss (by decide) (by decide) (by decide))
  have h14 : Residue 28001 662599081 14 359609395 := h7.sq (t:=194103846) rfl
  have h28 : Residue 28001 662599081 28 315138769 := h14.sq (t:=195169176) rfl
  have h57 : Residue 28001 662599081 57 280228646 := h28.bit (t:=4196878348515) rfl
  have h114 : Residue 28001 662599081 114 292305309 := h57.sq (t:=118515247) rfl
  have h229 : Residue 28001 662599081 229 209278141 := h114.bit (t:=3610739184140) rfl
  have h459 : Residue 28001 662599081 459 74905361 := h229.bit (t:=1850846704920) rfl
  have h919 : Residue 28001 662599081 919 454500486 := h459.bit (t:=237109260035) rfl
  have h1838 : Residue 28001 662599081 1838 260814644 := h919.sq (t:=311758192) rfl
  have h3676 : Residue 28001 662599081 3676 266761774 := h1838.sq (t:=102662802) rfl
  have h7352 : Residue 28001 662599081 7352 137227674 := h3676.sq (t:=107398042) rfl
  have h14705 : Residue 28001 662599081 14705 339773360 := h7352.bit (t:=795803998036) rfl
  have h29411 : Residue 28001 662599081 29411 351413215 := h14705.bit (t:=4878669094585) rfl
  have h58822 : Residue 28001 662599081 58822 590950496 := h29411.sq (t:=186374009) rfl
  have h117644 : Residue 28001 662599081 117644 222500675 := h58822.sq (t:=527049461) rfl
  have h235288 : Residue 28001 662599081 235288 194778411 := h117644.sq (t:=74715694) rfl
  have h470577 : Residue 28001 662599081 470577 270159082 := h235288.bit (t:=1603261447319) rfl
  have h941155 : Residue 28001 662599081 941155 176507028 := h470577.bit (t:=3084337230416) rfl
  have h1882310 : Residue 28001 662599081 1882310 646231728 := h941155.sq (t:=47018976) rfl
  have h3764621 : Residue 28001 662599081 3764621 29190634 := h1882310.bit (t:=17648153229350) rfl
  have h7529242 : Residue 28001 662599081 7529242 634142171 := h3764621.sq (t:=1285985) rfl
  have h15058485 : Residue 28001 662599081 15058485 244797327 := h7529242.bit (t:=16994014426394) rfl
  have h30116970 : Residue 28001 662599081 30116970 80279881 := h15058485.sq (t:=90440408) rfl
  have h60233940 : Residue 28001 662599081 60233940 543750807 := h30116970.sq (t:=9726634) rfl
  have f11 : Tests 28001 662599081 662573340 11 := Tests.leaf prime_11.arith (t:=60233940) rfl
    (h60233940.miss (by decide) (by decide) (by decide))
  have h12 : Residue 28001 662599081 12 235639026 := h6.sq (t:=339543943) rfl
  have h24 : Residue 28001 662599081 24 594355156 := h12.sq (t:=83799920) rfl
  have h48 : Residue 28001 662599081 48 610412171 := h24.sq (t:=533139965) rfl
  have h97 : Residue 28001 662599081 97 520464513 := h48.bit (t:=15745957729688) rfl
  have h194 : Residue 28001 662599081 194 252286844 := h97.sq (t:=408819325) rfl
  have h388 : Residue 28001 662599081 388 151765666 := h194.sq (t:=96059070) rfl
  have h777 : Residue 28001 662599081 777 333211553 := h388.bit (t:=973351665963) rfl
  have h1555 : Residue 28001 662599081 1555 160675117 := h777.bit (t:=4692051970132) rfl
  have h3110 : Residue 28001 662599081 3110 383068105 := h1555.sq (t:=38962464) rfl
  have h6221 : Residue 28001 662599081 6221 647385438 := h3110.bit (t:=6201185158427) rfl
  have h12443 : Residue 28001 662599081 12443 359923674 := h6221.bit (t:=17711223564570) rfl
  have h24886 : Residue 28001 662599081 24886 646370097 := h12443.sq (t:=195510459) rfl
  have h49772 : Residue 28001 662599081 49772 99970161 := h24886.sq (t:=630538608) rfl
  have h99545 : Residue 28001 662599081 99545 451572567 := h49772.bit (t:=422341244634) rfl
  have h199090 : Residue 28001 662599081 199090 653263089 := h99545.sq (t:=307754400) rfl
  have h398181 : Residue 28001 662599081 398181 184654738 := h199090.bit (t:=18034285998743) rfl
  have h796362 : Residue 28001 662599081 796362 366620809 := h398181.sq (t:=51460035) rfl
  have h1592724 : Residue 28001 662599081 1592724 598161447 := h796362.sq (t:=202853914) rfl
  have h3185448 : Residue 28001 662599081 3185448 392274649 := h1592724.sq (t:=539990360) rfl
  have h6370897 : Residue 28001 662599081 6370897 485271265 := h3185448.bit (t:=6502841929456) rfl
  have h12741795 : Residue 28001 662599081 12741795 289098556 := h6370897.bit (t:=9951575990749) rfl
  have h25483590 : Residue 28001 662599081 25483590 381392047 := h12741795.sq (t:=126136569) rfl
  have h50967180 : Residue 28001 662599081 50967180 297650258 := h25483590.sq (t:=219529271) rfl
  have f13 : Tests 28001 662599081 662573340 13 := Tests.leaf prime_13.arith (t:=50967180) rfl
    (h50967180.miss (by decide) (by decide) (by decide))
  have h25 : Residue 28001 662599081 25 37605679 := h12.bit (t:=2346481585037) rfl
  have h50 : Residue 28001 662599081 50 549274579 := h25.sq (t:=2134302) rfl
  have h100 : Residue 28001 662599081 100 373532484 := h50.sq (t:=455331997) rfl
  have h201 : Residue 28001 662599081 201 172371788 := h100.bit (t:=5896298536228) rfl
  have h402 : Residue 28001 662599081 402 530788699 := h201.sq (t:=44841645) rfl
  have h804 : Residue 28001 662599081 804 92638055 := h402.sq (t:=425199266) rfl
  have h1608 : Residue 28001 662599081 1608 200629328 := h804.sq (t:=12951737) rfl
  have h3217 : Residue 28001 662599081 3217 523887632 := h1608.bit (t:=1701028340592) rfl
  have h6435 : Residue 28001 662599081 6435 143057613 := h3217.bit (t:=11598424606331) rfl
  have h12870 : Residue 28001 662599081 12870 154909337 := h6435.sq (t:=30886672) rfl
  have h25740 : Residue 28001 662599081 25740 352780406 := h12870.sq (t:=36216323) rfl
  have f25741 : Tests 28001 662599081 662573340 25741 := Tests.leaf prime_25741.arith (t:=25740) rfl
    (h25740.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h662573340 (((f2.pair f2).pair (f3.pair f3)).pair ((f5.pair f11).pair (f13.pair f25741)))

theorem inner_18553436867081 : Inner 720719999 18553436867081 :=
  inner_pin (a:=25740) (b:=28000) (k:=28000) prime_25741 prime_28001 (by decide) rfl rfl
    ord_28001_662599081_662573340 ord_25741_28001_28000 rfl rfl (by decide)

theorem ord_100801_51136801_51129650 : Order 100801 51136801 51129650 := by
  have h0 := Residue.one 100801 51136801
  have h1 : Residue 100801 51136801 1 100801 := h0.bit (t:=0) rfl
  have h3 : Residue 100801 51136801 3 18322923 := h1.bit (t:=20029078) rfl
  have h6 : Residue 100801 51136801 6 44922609 := h3.sq (t:=6565320) rfl
  have h12 : Residue 100801 51136801 12 22390510 := h6.sq (t:=39463571) rfl
  have h24 : Residue 100801 51136801 24 19553101 := h12.sq (t:=9803799) rfl
  have h48 : Residue 100801 51136801 48 28544512 := h24.sq (t:=7476489) rfl
  have h97 : Residue 100801 51136801 97 10345934 := h48.bit (t:=1606114599410) rfl
  have h195 : Residue 100801 51136801 195 44637998 := h97.bit (t:=210994284758) rfl
  have h390 : Residue 100801 51136801 390 45118899 := h195.sq (t:=38965105) rfl
  have h780 : Residue 100801 51136801 780 10876603 := h390.sq (t:=39809198) rfl
  have h1560 : Residue 100801 51136801 1560 3744597 := h780.sq (t:=2313412) rfl
  have h3120 : Residue 100801 51136801 3120 40174204 := h1560.sq (t:=274205) rfl
  have h6241 : Residue 100801 51136801 6241 28436180 := h3120.bit (t:=3181455445436) rfl
  have h12482 : Residue 100801 51136801 12482 19318794 := h6241.sq (t:=15812806) rfl
  have h24965 : Residue 100801 51136801 24965 13184075 := h12482.bit (t:=735683994361) rfl
  have h49931 : Residue 100801 51136801 49931 11412990 := h24965.bit (t:=342634124635) rfl
  have h99862 : Residue 100801 51136801 99862 16454487 := h49931.sq (t:=2547213) rfl
  have h199725 : Residue 100801 51136801 199725 38004042 := h99862.bit (t:=533703410727) rfl
  have h399450 : Residue 100801 51136801 399450 14535376 := h199725.sq (t:=28243988) rfl
  have h798900 : Residue 100801 51136801 798900 41628970 := h399450.sq (t:=4131606) rfl
  have h1597801 : Residue 100801 51136801 1597801 6078279 := h798900.bit (t:=3416037389821) rfl
  have h3195603 : Residue 100801 51136801 3195603 11758327 := h1597801.bit (t:=72827021114) rfl
  have h6391206 : Residue 100801 51136801 6391206 42932836 := h3195603.sq (t:=2703693) rfl
  have h12782412 : Residue 100801 51136801 12782412 11528249 := h6391206.sq (t:=36045047) rfl
  have h25564825 : Residue 100801 51136801 25564825 51136800 := h12782412.bit (t:=261973873201) rfl
  have h51129650 : Residue 100801 51136801 51129650 1 := h25564825.sq (t:=51136799) rfl
  have f2 : Tests 100801 51136801 51129650 2 := Tests.leaf primeTwo.arith (t:=25564825) rfl
    (h25564825.miss (by decide) (by decide) (by decide))
  have h2 : Residue 100801 51136801 2 35755003 := h1.sq (t:=198) rfl
  have h4 : Residue 100801 51136801 4 9982805 := h2.sq (t:=25000004) rfl
  have h9 : Residue 100801 51136801 9 11182603 := h4.bit (t:=196442955822) rfl
  have h19 : Residue 100801 51136801 19 28861116 := h9.bit (t:=246500099293) rfl
  have h39 : Residue 100801 51136801 39 49060273 := h19.bit (t:=1641940915583) rfl
  have h78 : Residue 100801 51136801 78 11200862 := h39.sq (t:=47068067) rfl
  have h156 : Residue 100801 51136801 156 26285639 := h78.sq (t:=2453405) rfl
  have h312 : Residue 100801 51136801 312 33200423 := h156.sq (t:=13511498) rfl
  have h624 : Residue 100801 51136801 624 23519649 := h312.sq (t:=21555280) rfl
  have h1248 : Residue 100801 51136801 1248 10161671 := h624.sq (t:=10817530) rfl
  have h2496 : Residue 100801 51136801 2496 37988961 := h1248.sq (t:=2019280) rfl
  have h4993 : Residue 100801 51136801 4993 31621474 := h2496.bit (t:=2844763165247) rfl
  have h9986 : Residue 100801 51136801 9986 14685299 := h4993.sq (t:=19553777) rfl
  have h19972 : Residue 100801 51136801 19972 3145325 := h9986.sq (t:=4217276) rfl
  have h39945 : Residue 100801 51136801 39945 15025839 := h19972.bit (t:=19501244986) rfl
  have h79890 : Residue 100801 51136801 79890 8907587 := h39945.sq (t:=4415134) rfl
  have h159780 : Residue 100801 51136801 159780 18447745 := h79890.sq (t:=1551624) rfl
  have h319560 : Residue 100801 51136801 319560 49669950 := h159780.sq (t:=6655075) rfl
  have h639120 : Residue 100801 51136801 639120 19817325 := h319560.sq (t:=48245175) rfl
  have h1278241 : Residue 100801 51136801 1278241 33883154 := h639120.bit (t:=774143279671) rfl
  have h2556482 : Residue 100801 51136801 2556482 50091199 := h1278241.sq (t:=22450917) rfl
  have h5112965 : Residue 100801 51136801 5112965 18633338 := h2556482.bit (t:=4946000306663) rfl
  have h10225930 : Residue 100801 51136801 10225930 48428589 := h5112965.sq (t:=6789655) rfl
  have f5 : Tests 100801 51136801 51129650 5 := Tests.leaf five_prime.arith (t:=10225930) rfl
    (h10225930.miss (by decide) (by decide) (by decide))
  have h8 : Residue 100801 51136801 8 26280006 := h4.sq (t:=1948819) rfl
  have h17 : Residue 100801 51136801 17 25216703 := h8.bit (t:=1361388897733) rfl
  have h35 : Residue 100801 51136801 35 33548215 := h17.bit (t:=1253452529994) rfl
  have h70 : Residue 100801 51136801 70 41140174 := h35.sq (t:=22009251) rfl
  have h141 : Residue 100801 51136801 141 27705629 := h70.bit (t:=3336287995847) rfl
  have h283 : Residue 100801 51136801 283 6637650 := h141.bit (t:=1513098891991) rfl
  have h567 : Residue 100801 51136801 567 11489719 := h283.bit (t:=86848031981) rfl
  have h1134 : Residue 100801 51136801 1134 2246983 := h567.sq (t:=2581578) rfl
  have h2269 : Residue 100801 51136801 2269 48466332 := h1134.bit (t:=9952469557) rfl
  have h4539 : Residue 100801 51136801 4539 49183830 := h2269.bit (t:=4630326230394) rfl
  have h9078 : Residue 100801 51136801 9078 6287455 := h4539.sq (t:=47305445) rfl
  have h18156 : Residue 100801 51136801 18156 19311960 := h9078.sq (t:=773065) rfl
  have h36313 : Residue 100801 51136801 36313 46636223 := h18156.bit (t:=735163591777) rfl
  have h72627 : Residue 100801 51136801 72627 28131834 := h36313.bit (t:=4287242261095) rfl
  have h145254 : Residue 100801 51136801 145254 48459421 := h72627.sq (t:=15476135) rfl
  have h290509 : Residue 100801 51136801 290509 37445819 := h145254.bit (t:=4629005812622) rfl
  have h581018 : Residue 100801 51136801 581018 21322804 := h290509.sq (t:=27420357) rfl
  have h1162037 : Residue 100801 51136801 1162037 39133316 := h581018.bit (t:=896230901900) rfl
  have h2324075 : Residue 100801 51136801 2324075 21502456 := h1162037.bit (t:=3018732178200) rfl
  have h4648150 : Residue 100801 51136801 4648150 28907993 := h2324075.sq (t:=9041543) rfl
  have f11 : Tests 100801 51136801 51129650 11 := Tests.leaf prime_11.arith (t:=4648150) rfl
    (h4648150.miss (by decide) (by decide) (by decide))
  have h7 : Residue 100801 51136801 7 29044458 := h3.bit (t:=661790909871) rfl
  have h15 : Residue 100801 51136801 15 30649945 := h7.bit (t:=1662868235819) rfl
  have h30 : Residue 100801 51136801 30 42688320 := h15.sq (t:=18370705) rfl
  have h60 : Residue 100801 51136801 60 33234760 := h30.sq (t:=35635640) rfl
  have h120 : Residue 100801 51136801 120 46842511 := h60.sq (t:=21599889) rfl
  have h240 : Residue 100801 51136801 240 24564281 := h120.sq (t:=42908840) rfl
  have h480 : Residue 100801 51136801 480 30017564 := h240.sq (t:=11799797) rfl
  have h960 : Residue 100801 51136801 960 38535233 := h480.sq (t:=17620463) rfl
  have h1920 : Residue 100801 51136801 1920 10148438 := h960.sq (t:=29039051) rfl
  have h3840 : Residue 100801 51136801 3840 49342620 := h1920.sq (t:=2014024) rfl
  have h7681 : Residue 100801 51136801 7681 8044422 := h3840.bit (t:=4799275669578) rfl
  have h15363 : Residue 100801 51136801 15363 34371475 := h7681.bit (t:=127561898609) rfl
  have h30726 : Residue 100801 51136801 30726 18939323 := h15363.sq (t:=23102702) rfl
  have h61453 : Residue 100801 51136801 61453 9404179 := h30726.bit (t:=707066377350) rfl
  have h122907 : Residue 100801 51136801 122907 34133057 := h61453.bit (t:=174330372584) rfl
  have h245815 : Residue 100801 51136801 245815 16524520 := h122907.bit (t:=2296580412729) rfl
  have h491631 : Residue 100801 51136801 491631 38719273 := h245815.bit (t:=538256137527) rfl
  have h983262 : Residue 100801 51136801 983262 6693041 := h491631.sq (t:=29317088) rfl
  have h1966525 : Residue 100801 51136801 1966525 29773428 := h983262.bit (t:=88303568653) rfl
  have h3933050 : Residue 100801 51136801 3933050 7031373 := h1966525.sq (t:=17335011) rfl
  have f13 : Tests 100801 51136801 51129650 13 := Tests.leaf prime_13.arith (t:=3933050) rfl
    (h3933050.miss (by decide) (by decide) (by decide))
  have h13 : Residue 100801 51136801 13 11949574 := h6.bit (t:=3977967464507) rfl
  have h27 : Residue 100801 51136801 27 13453715 := h13.bit (t:=281472603761) rfl
  have h55 : Residue 100801 51136801 55 44800309 := h27.bit (t:=356792512116) rfl
  have h111 : Residue 100801 51136801 111 39001451 := h55.bit (t:=3956337234830) rfl
  have h223 : Residue 100801 51136801 223 21626138 := h111.bit (t:=2998422401663) rfl
  have h446 : Residue 100801 51136801 446 26548388 := h223.sq (t:=9145856) rfl
  have h893 : Residue 100801 51136801 893 46287982 := h446.bit (t:=1389336984162) rfl
  have h1787 : Residue 100801 51136801 1787 6342100 := h893.bit (t:=4223454106224) rfl
  have h3575 : Residue 100801 51136801 3575 44214632 := h1787.bit (t:=79286172968) rfl
  have h7150 : Residue 100801 51136801 7150 13844337 := h3575.sq (t:=38229487) rfl
  have f7151 : Tests 100801 51136801 51129650 7151 := Tests.leaf prime_7151.arith (t:=7150) rfl
    (h7150.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h51129650 ((f2.pair (f5.pair f5)).pair (f11.pair (f13.pair f7151)))

theorem inner_5154640677601 : Inner 720719999 5154640677601 :=
  inner_pin (a:=7150) (b:=100800) (k:=100800) prime_7151 prime_100801 (by decide) rfl rfl
    ord_100801_51136801_51129650 ord_7151_100801_100800 rfl rfl (by decide)

theorem ord_180181_16008001_16004000 : Order 180181 16008001 16004000 := by
  have h0 := Residue.one 180181 16008001
  have h1 : Residue 180181 16008001 1 180181 := h0.bit (t:=0) rfl
  have h3 : Residue 180181 16008001 3 3859792 := h1.bit (t:=365417949) rfl
  have h7 : Residue 180181 16008001 7 3575 := h3.bit (t:=167687115209) rfl
  have h15 : Residue 180181 16008001 15 10817271 := h7.bit (t:=143854) rfl
  have h30 : Residue 180181 16008001 30 3145762 := h15.sq (t:=7309679) rfl
  have h61 : Residue 180181 16008001 61 1670374 := h30.bit (t:=111384206190) rfl
  have h122 : Residue 180181 16008001 122 2749579 := h61.sq (t:=174297) rfl
  have h244 : Residue 180181 16008001 244 6004966 := h122.sq (t:=472275) rfl
  have h488 : Residue 180181 16008001 488 9616557 := h244.sq (t:=2252599) rfl
  have h976 : Residue 180181 16008001 976 10789253 := h488.sq (t:=5776996) rfl
  have h1953 : Residue 180181 16008001 1953 15963609 := h976.bit (t:=1310251436020) rfl
  have h3907 : Residue 180181 16008001 3907 12856175 := h1953.bit (t:=2868362619286) rfl
  have h7814 : Residue 180181 16008001 7814 1993711 := h3907.sq (t:=10324914) rfl
  have h15628 : Residue 180181 16008001 15628 855215 := h7814.sq (t:=248306) rfl
  have h31257 : Residue 180181 16008001 31257 5911690 := h15628.bit (t:=8232325035) rfl
  have h62515 : Residue 180181 16008001 62515 8857929 := h31257.bit (t:=393364528171) rfl
  have h125031 : Residue 180181 16008001 125031 10358428 := h62515.bit (t:=883153673993) rfl
  have h250062 : Residue 180181 16008001 250062 10232472 := h125031.sq (t:=6702712) rfl
  have h500125 : Residue 180181 16008001 500125 7095719 := h250062.bit (t:=1178509316185) rfl
  have h1000250 : Residue 180181 16008001 1000250 14957708 := h500125.sq (t:=3145253) rfl
  have h2000500 : Residue 180181 16008001 2000500 4036939 := h1000250.sq (t:=13976325) rfl
  have h4001000 : Residue 180181 16008001 4001000 11111676 := h2000500.sq (t:=1018045) rfl
  have h8002000 : Residue 180181 16008001 8002000 16008000 := h4001000.sq (t:=7712976) rfl
  have h16004000 : Residue 180181 16008001 16004000 1 := h8002000.sq (t:=16007999) rfl
  have f2 : Tests 180181 16008001 16004000 2 := Tests.leaf primeTwo.arith (t:=8002000) rfl
    (h8002000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 180181 16008001 6 4080605 := h3.sq (t:=930659) rfl
  have h12 : Residue 180181 16008001 12 6621837 := h6.sq (t:=1040188) rfl
  have h24 : Residue 180181 16008001 24 9115394 := h12.sq (t:=2739175) rfl
  have h48 : Residue 180181 16008001 48 14152682 := h24.sq (t:=5190554) rfl
  have h97 : Residue 180181 16008001 97 7564727 := h48.bit (t:=2254495574717) rfl
  have h195 : Residue 180181 16008001 195 4144837 := h97.bit (t:=644107578912) rfl
  have h390 : Residue 180181 16008001 390 15147377 := h195.sq (t:=1073192) rfl
  have h781 : Residue 180181 16008001 781 15168321 := h390.bit (t:=2582538231028) rfl
  have h1562 : Residue 180181 16008001 1562 6106356 := h781.sq (t:=14372685) rfl
  have h3125 : Residue 180181 16008001 3125 15274801 := h1562.bit (t:=419697256415) rfl
  have h6251 : Residue 180181 16008001 6251 240207 := h3125.bit (t:=2626171065574) rfl
  have h12503 : Residue 180181 16008001 12503 13353427 := h6251.bit (t:=649446242) rfl
  have h25006 : Residue 180181 16008001 25006 9065274 := h12503.sq (t:=11139055) rfl
  have h50012 : Residue 180181 16008001 50012 6505444 := h25006.sq (t:=5133632) rfl
  have h100025 : Residue 180181 16008001 100025 7793686 := h50012.bit (t:=476349567930) rfl
  have h200050 : Residue 180181 16008001 200050 14088148 := h100025.sq (t:=3794448) rfl
  have h400100 : Residue 180181 16008001 400100 9319360 := h200050.sq (t:=12398544) rfl
  have h800200 : Residue 180181 16008001 800200 5856159 := h400100.sq (t:=5425441) rfl
  have h1600400 : Residue 180181 16008001 1600400 1362940 := h800200.sq (t:=2142341) rfl
  have h3200800 : Residue 180181 16008001 3200800 4991558 := h1600400.sq (t:=116042) rfl
  have f5 : Tests 180181 16008001 16004000 5 := Tests.leaf five_prime.arith (t:=3200800) rfl
    (h3200800.miss (by decide) (by decide) (by decide))
  have h31 : Residue 180181 16008001 31 11251515 := h15.bit (t:=1317065307306) rfl
  have h62 : Residue 180181 16008001 62 3230893 := h31.sq (t:=7908332) rfl
  have h125 : Residue 180181 16008001 125 10620600 := h62.bit (t:=117494365669) rfl
  have h250 : Residue 180181 16008001 250 14937703 := h125.sq (t:=7046297) rfl
  have h500 : Residue 180181 16008001 500 5257244 := h250.sq (t:=13938965) rfl
  have h1000 : Residue 180181 16008001 1000 348986 := h500.sq (t:=1726550) rfl
  have h2000 : Residue 180181 16008001 2000 2356588 := h1000.sq (t:=7608) rfl
  have h4000 : Residue 180181 16008001 4000 11294824 := h2000.sq (t:=346920) rfl
  have f4001 : Tests 180181 16008001 16004000 4001 := Tests.leaf prime_4001.arith (t:=4000) rfl
    (h4000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h16004000 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f5).pair (f5.pair (f5.pair f4001))))

theorem inner_2884337628181 : Inner 720719999 2884337628181 :=
  inner_pin (a:=4000) (b:=180180) (k:=180180) prime_4001 prime_180181 (by decide) rfl rfl
    ord_180181_16008001_16004000 ord_4001_180181_180180 rfl rfl (by decide)

theorem ord_218401_10896601_10893300 : Order 218401 10896601 10893300 := by
  have h0 := Residue.one 218401 10896601
  have h1 : Residue 218401 10896601 1 218401 := h0.bit (t:=0) rfl
  have h2 : Residue 218401 10896601 2 4574224 := h1.sq (t:=4377) rfl
  have h5 : Residue 218401 10896601 5 9561848 := h2.bit (t:=419371033928) rfl
  have h10 : Residue 218401 10896601 10 3997312 := h5.sq (t:=8390592) rfl
  have h20 : Residue 218401 10896601 20 10830570 := h10.sq (t:=1466374) rfl
  have h41 : Residue 218401 10896601 41 8030048 := h20.bit (t:=2351073471652) rfl
  have h83 : Residue 218401 10896601 83 5705786 := h41.bit (t:=1292408651318) rfl
  have h166 : Residue 218401 10896601 166 1138076 := h83.sq (t:=2987720) rfl
  have h332 : Residue 218401 10896601 332 3400512 := h166.sq (t:=118864) rfl
  have h664 : Residue 218401 10896601 664 8880944 := h332.sq (t:=1061200) rfl
  have h1329 : Residue 218401 10896601 1329 7186176 := h664.bit (t:=1580817871360) rfl
  have h2659 : Residue 218401 10896601 2659 6593079 := h1329.bit (t:=1035045098097) rfl
  have h5318 : Residue 218401 10896601 5318 2680844 := h2659.sq (t:=3989197) rfl
  have h10637 : Residue 218401 10896601 10637 1206659 := h5318.bit (t:=144047809877) rfl
  have h21275 : Residue 218401 10896601 21275 1104776 := h10637.bit (t:=29183184905) rfl
  have h42551 : Residue 218401 10896601 42551 9489649 := h21275.bit (t:=24463130727) rfl
  have h85103 : Residue 218401 10896601 85103 2463582 := h42551.bit (t:=1804944582619) rfl
  have h170207 : Residue 218401 10896601 170207 9834788 := h85103.bit (t:=121645939936) rfl
  have h340415 : Residue 218401 10896601 340415 3355122 := h170207.bit (t:=1938623974222) rfl
  have h680831 : Residue 218401 10896601 680831 8387865 := h340415.bit (t:=225621357219) rfl
  have h1361662 : Residue 218401 10896601 1361662 10339308 := h680831.sq (t:=6456717) rfl
  have h2723325 : Residue 218401 10896601 2723325 3339400 := h1361662.bit (t:=2142626734664) rfl
  have h5446650 : Residue 218401 10896601 5446650 10896600 := h2723325.sq (t:=1023400) rfl
  have h10893300 : Residue 218401 10896601 10893300 1 := h5446650.sq (t:=10896599) rfl
  have f2 : Tests 218401 10896601 10893300 2 := Tests.leaf primeTwo.arith (t:=5446650) rfl
    (h5446650.miss (by decide) (by decide) (by decide))
  have h3 : Residue 218401 10896601 3 3819543 := h1.bit (t:=956032858) rfl
  have h6 : Residue 218401 10896601 6 5376600 := h3.sq (t:=1338849) rfl
  have h13 : Residue 218401 10896601 13 1818054 := h6.bit (t:=579400718346) rfl
  have h27 : Residue 218401 10896601 27 6171735 := h13.bit (t:=66248664981) rfl
  have h55 : Residue 218401 10896601 55 974885 := h27.bit (t:=763445631340) rfl
  have h110 : Residue 218401 10896601 110 10120606 := h55.sq (t:=87219) rfl
  have h221 : Residue 218401 10896601 221 1307440 := h110.bit (t:=2052941668596) rfl
  have h443 : Residue 218401 10896601 443 4265303 := h221.bit (t:=34261558097) rfl
  have h886 : Residue 218401 10896601 886 8101224 := h443.sq (t:=1669585) rfl
  have h1772 : Residue 218401 10896601 1772 5649413 := h886.sq (t:=6022963) rfl
  have h3545 : Residue 218401 10896601 3545 9947784 := h1772.bit (t:=639690975385) rfl
  have h7091 : Residue 218401 10896601 7091 340782 := h3545.bit (t:=1983427211874) rfl
  have h14183 : Residue 218401 10896601 14183 3225060 := h7091.bit (t:=2327645664) rfl
  have h28367 : Residue 218401 10896601 28367 887437 := h14183.bit (t:=208467890363) rfl
  have h56735 : Residue 218401 10896601 56735 360779 := h28367.bit (t:=15784783790) rfl
  have h113471 : Residue 218401 10896601 113471 2850870 := h56735.bit (t:=2608831771) rfl
  have h226943 : Residue 218401 10896601 226943 8024135 := h113471.bit (t:=162898993765) rfl
  have h453887 : Residue 218401 10896601 453887 9350422 := h226943.bit (t:=1290505998003) rfl
  have h907775 : Residue 218401 10896601 907775 4544555 := h453887.bit (t:=1752370757729) rfl
  have h1815550 : Residue 218401 10896601 1815550 9373266 := h907775.sq (t:=1895359) rfl
  have h3631100 : Residue 218401 10896601 3631100 9373265 := h1815550.sq (t:=8062891) rfl
  have f3 : Tests 218401 10896601 10893300 3 := Tests.leaf primeThree.arith (t:=3631100) rfl
    (h3631100.miss (by decide) (by decide) (by decide))
  have h4 : Residue 218401 10896601 4 2721188 := h2.sq (t:=1920188) rfl
  have h8 : Residue 218401 10896601 8 2645587 := h4.sq (t:=679557) rfl
  have h16 : Residue 218401 10896601 16 4027047 := h8.sq (t:=642322) rfl
  have h33 : Residue 218401 10896601 33 10826144 := h16.bit (t:=325040120665) rfl
  have h66 : Residue 218401 10896601 66 6235394 := h33.sq (t:=10756142) rfl
  have h132 : Residue 218401 10896601 132 8996939 := h66.sq (t:=3568097) rfl
  have h265 : Residue 218401 10896601 265 5033250 := h132.bit (t:=1622382024271) rfl
  have h531 : Residue 218401 10896601 531 4636435 := h265.bit (t:=507762447065) rfl
  have h1063 : Residue 218401 10896601 1063 8525161 := h531.bit (t:=430855781664) rfl
  have h2127 : Residue 218401 10896601 2127 3003299 := h1063.bit (t:=1456695413822) rfl
  have h4255 : Residue 218401 10896601 4255 778766 := h2127.bit (t:=180784302035) rfl
  have h8510 : Residue 218401 10896601 8510 4360899 := h4255.sq (t:=55657) rfl
  have h17020 : Residue 218401 10896601 17020 5537138 := h8510.sq (t:=1745263) rfl
  have h34041 : Residue 218401 10896601 34041 9686960 := h17020.bit (t:=614517519284) rfl
  have h68083 : Residue 218401 10896601 68083 4169530 := h34041.bit (t:=1880782550070) rfl
  have h136166 : Residue 218401 10896601 136166 9252051 := h68083.sq (t:=1595449) rfl
  have h272332 : Residue 218401 10896601 272332 8334300 := h136166.sq (t:=7855701) rfl
  have h544665 : Residue 218401 10896601 544665 7067927 := h272332.bit (t:=1392200650273) rfl
  have h1089330 : Residue 218401 10896601 1089330 4930218 := h544665.sq (t:=4584511) rfl
  have h2178660 : Residue 218401 10896601 2178660 1676824 := h1089330.sq (t:=2230700) rfl
  have f5 : Tests 218401 10896601 10893300 5 := Tests.leaf five_prime.arith (t:=2178660) rfl
    (h2178660.miss (by decide) (by decide) (by decide))
  have h7 : Residue 218401 10896601 7 4403037 := h3.bit (t:=292406068212) rfl
  have h15 : Residue 218401 10896601 15 9322906 := h7.bit (t:=388569084263) rfl
  have h30 : Residue 218401 10896601 30 1857351 := h15.sq (t:=7976485) rfl
  have h60 : Residue 218401 10896601 60 8723212 := h30.sq (t:=316589) rfl
  have h120 : Residue 218401 10896601 120 8591427 := h60.sq (t:=6983317) rfl
  have h241 : Residue 218401 10896601 241 2199083 := h120.bit (t:=1479429187246) rfl
  have h483 : Residue 218401 10896601 483 1601201 := h241.bit (t:=96927456488) rfl
  have h967 : Residue 218401 10896601 967 5168164 := h483.bit (t:=51387238437) rfl
  have h1934 : Residue 218401 10896601 1934 7310681 := h967.sq (t:=2451215) rfl
  have h3868 : Residue 218401 10896601 3868 4924724 := h1934.sq (t:=4904837) rfl
  have h7736 : Residue 218401 10896601 7736 3835845 := h3868.sq (t:=2225731) rfl
  have h15473 : Residue 218401 10896601 15473 5316309 := h7736.bit (t:=294907402116) rfl
  have h30946 : Residue 218401 10896601 30946 6263524 := h15473.sq (t:=2593757) rfl
  have h61893 : Residue 218401 10896601 61893 6480570 := h30946.bit (t:=786323156806) rfl
  have h123787 : Residue 218401 10896601 123787 1111040 := h61893.bit (t:=841763297860) rfl
  have h247575 : Residue 218401 10896601 247575 7108267 := h123787.bit (t:=24741325533) rfl
  have h495150 : Residue 218401 10896601 495150 8079097 := h247575.sq (t:=4636992) rfl
  have h990300 : Residue 218401 10896601 990300 2409102 := h495150.sq (t:=5990107) rfl
  have f11 : Tests 218401 10896601 10893300 11 := Tests.leaf prime_11.arith (t:=990300) rfl
    (h990300.miss (by decide) (by decide) (by decide))
  have h12 : Residue 218401 10896601 12 5938479 := h6.sq (t:=2652921) rfl
  have h25 : Residue 218401 10896601 25 3366455 := h12.bit (t:=706828453786) rfl
  have h51 : Residue 218401 10896601 51 10214832 := h25.bit (t:=227148148393) rfl
  have h103 : Residue 218401 10896601 103 2120810 := h51.bit (t:=2091346676614) rfl
  have h206 : Residue 218401 10896601 206 1474926 := h103.sq (t:=412774) rfl
  have h412 : Residue 218401 10896601 412 9281836 := h206.sq (t:=199640) rfl
  have h825 : Residue 218401 10896601 825 6003307 := h412.bit (t:=1726757516589) rfl
  have h1650 : Residue 218401 10896601 1650 4373824 := h825.sq (t:=3307425) rfl
  have h3300 : Residue 218401 10896601 3300 2148952 := h1650.sq (t:=1755624) rfl
  have f3301 : Tests 218401 10896601 10893300 3301 := Tests.leaf prime_3301.arith (t:=3300) rfl
    (h3300.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h10893300 ((f2.pair (f2.pair f3)).pair ((f5.pair f5).pair (f11.pair f3301)))

theorem inner_2379828555001 : Inner 720719999 2379828555001 :=
  inner_pin (a:=3300) (b:=218400) (k:=218400) prime_3301 prime_218401 (by decide) rfl rfl
    ord_218401_10896601_10893300 ord_3301_218401_218400 rfl rfl (by decide)

theorem ord_252001_8185321_8182460 : Order 252001 8185321 8182460 := by
  have h0 := Residue.one 252001 8185321
  have h1 : Residue 252001 8185321 1 252001 := h0.bit (t:=0) rfl
  have h3 : Residue 252001 8185321 3 704662 := h1.bit (t:=1955109459) rfl
  have h7 : Residue 252001 8185321 7 2806815 := h3.bit (t:=15287210749) rfl
  have h15 : Residue 252001 8185321 15 6247506 := h7.bit (t:=242546005239) rfl
  have h31 : Residue 252001 8185321 31 4942348 := h15.bit (t:=1201655316728) rfl
  have h62 : Residue 252001 8185321 62 5118484 := h31.sq (t:=2984220) rfl
  have h124 : Residue 252001 8185321 124 6939062 := h62.sq (t:=3200714) rfl
  have h249 : Residue 252001 8185321 249 4257682 := h124.bit (t:=1482409141122) rfl
  have h499 : Residue 252001 8185321 499 5799639 := h249.bit (t:=558101245285) rfl
  have h998 : Residue 252001 8185321 998 3910157 := h499.sq (t:=4109284) rfl
  have h1997 : Residue 252001 8185321 1997 5896677 := h998.bit (t:=470711641732) rfl
  have h3995 : Residue 252001 8185321 3995 6491395 := h1997.bit (t:=1070486579654) rfl
  have h7990 : Residue 252001 8185321 7990 4646284 := h3995.sq (t:=5148021) rfl
  have h15981 : Residue 252001 8185321 15981 5408938 := h7990.bit (t:=664627111158) rfl
  have h31962 : Residue 252001 8185321 31962 5699927 := h15981.sq (t:=3574277) rfl
  have h63925 : Residue 252001 8185321 63925 493583 := h31962.bit (t:=1000242113426) rfl
  have h127850 : Residue 252001 8185321 127850 4468966 := h63925.sq (t:=29763) rfl
  have h255701 : Residue 252001 8185321 255701 3326316 := h127850.bit (t:=614866242040) rfl
  have h511403 : Residue 252001 8185321 511403 5825536 := h255701.bit (t:=340638363920) rfl
  have h1022807 : Residue 252001 8185321 1022807 3129706 := h511403.bit (t:=1044812426790) rfl
  have h2045615 : Residue 252001 8185321 2045615 7500340 := h1022807.bit (t:=301559929776) rfl
  have h4091230 : Residue 252001 8185321 4091230 8185320 := h2045615.sq (t:=6872680) rfl
  have h8182460 : Residue 252001 8185321 8182460 1 := h4091230.sq (t:=8185319) rfl
  have f2 : Tests 252001 8185321 8182460 2 := Tests.leaf primeTwo.arith (t:=4091230) rfl
    (h4091230.miss (by decide) (by decide) (by decide))
  have h6 : Residue 252001 8185321 6 2406421 := h3.sq (t:=60663) rfl
  have h12 : Residue 252001 8185321 12 1166692 := h6.sq (t:=707469) rfl
  have h24 : Residue 252001 8185321 24 452490 := h12.sq (t:=166294) rfl
  have h49 : Residue 252001 8185321 49 1157358 := h24.bit (t:=6303540102) rfl
  have h99 : Residue 252001 8185321 99 2473536 := h49.bit (t:=41238416868) rfl
  have h199 : Residue 252001 8185321 199 3726165 := h99.bit (t:=188366218611) rfl
  have h399 : Residue 252001 8185321 399 3857428 := h199.bit (t:=427455306557) rfl
  have h799 : Residue 252001 8185321 799 4545087 := h399.bit (t:=458102018857) rfl
  have h1598 : Residue 252001 8185321 1598 5554646 := h799.sq (t:=2523763) rfl
  have h3196 : Residue 252001 8185321 3196 7609755 := h1598.sq (t:=3769441) rfl
  have h6392 : Residue 252001 8185321 6392 8094165 := h3196.sq (t:=7074660) rfl
  have h12785 : Residue 252001 8185321 12785 7107021 := h6392.bit (t:=2017022092524) rfl
  have h25570 : Residue 252001 8185321 25570 6041950 := h12785.sq (t:=6170771) rfl
  have h51140 : Residue 252001 8185321 51140 3276428 := h25570.sq (t:=4459832) rfl
  have h102280 : Residue 252001 8185321 102280 5615573 := h51140.sq (t:=1311491) rfl
  have h204561 : Residue 252001 8185321 204561 4022206 := h102280.bit (t:=970855740963) rfl
  have h409123 : Residue 252001 8185321 409123 4831174 := h204561.bit (t:=498075486222) rfl
  have h818246 : Residue 252001 8185321 818246 4019801 := h409123.sq (t:=2851475) rfl
  have h1636492 : Residue 252001 8185321 1636492 2372402 := h818246.sq (t:=1974119) rfl
  have f5 : Tests 252001 8185321 8182460 5 := Tests.leaf five_prime.arith (t:=1636492) rfl
    (h1636492.miss (by decide) (by decide) (by decide))
  have h2 : Residue 252001 8185321 2 2783683 := h1.sq (t:=7758) rfl
  have h5 : Residue 252001 8185321 5 749743 := h2.bit (t:=238564656426) rfl
  have h11 : Residue 252001 8185321 11 5215625 := h5.bit (t:=17305788344) rfl
  have h22 : Residue 252001 8185321 22 298028 := h11.sq (t:=3323357) rfl
  have h45 : Residue 252001 8185321 45 6213582 := h22.bit (t:=2734517362) rfl
  have h90 : Residue 252001 8185321 90 5510035 := h45.sq (t:=4716809) rfl
  have h181 : Residue 252001 8185321 181 1040846 := h90.bit (t:=934706501699) rfl
  have h363 : Residue 252001 8185321 363 327589 := h181.bit (t:=33353353287) rfl
  have h726 : Residue 252001 8185321 726 4994611 := h363.sq (t:=13110) rfl
  have h1452 : Residue 252001 8185321 1452 6345214 := h726.sq (t:=3047667) rfl
  have h2905 : Residue 252001 8185321 2905 2219626 := h1452.bit (t:=1239535861770) rfl
  have h5811 : Residue 252001 8185321 5811 2050074 := h2905.bit (t:=151679243962) rfl
  have h11622 : Residue 252001 8185321 11622 1226100 := h5811.sq (t:=513456) rfl
  have h23245 : Residue 252001 8185321 23245 8139230 := h11622.bit (t:=46282662370) rfl
  have h46491 : Residue 252001 8185321 46491 6139390 := h23245.bit (t:=2039544524310) rfl
  have h92982 : Residue 252001 8185321 92982 7833139 := h46491.sq (t:=4604841) rfl
  have h185965 : Residue 252001 8185321 185965 352977 := h92982.bit (t:=1889027215864) rfl
  have h371930 : Residue 252001 8185321 371930 3991588 := h185965.sq (t:=15221) rfl
  have h743860 : Residue 252001 8185321 743860 6508639 := h371930.sq (t:=1946505) rfl
  have f11 : Tests 252001 8185321 8182460 11 := Tests.leaf prime_11.arith (t:=743860) rfl
    (h743860.miss (by decide) (by decide) (by decide))
  have h4 : Residue 252001 8185321 4 3174888 := h2.sq (t:=946681) rfl
  have h9 : Residue 252001 8185321 9 1409737 := h4.bit (t:=310329718367) rfl
  have h19 : Residue 252001 8185321 19 3604152 := h9.bit (t:=61184687377) rfl
  have h38 : Residue 252001 8185321 38 3659808 := h19.sq (t:=1586976) rfl
  have h76 : Residue 252001 8185321 76 5428057 := h38.sq (t:=1636367) rfl
  have h153 : Residue 252001 8185321 153 6324454 := h76.bit (t:=907100377395) rfl
  have h307 : Residue 252001 8185321 307 4199865 := h153.bit (t:=1231438209331) rfl
  have h614 : Residue 252001 8185321 614 6753127 := h307.sq (t:=2154938) rfl
  have h1229 : Residue 252001 8185321 1229 6309410 := h614.bit (t:=1404029985239) rfl
  have h2458 : Residue 252001 8185321 2458 690280 := h1229.sq (t:=4863420) rfl
  have h4917 : Residue 252001 8185321 4917 5957074 := h2458.bit (t:=14669561406) rfl
  have h9834 : Residue 252001 8185321 9834 8124866 := h4917.sq (t:=4335410) rfl
  have h19669 : Residue 252001 8185321 19669 5031095 := h9834.bit (t:=2032352156741) rfl
  have h39338 : Residue 252001 8185321 39338 6763391 := h19669.sq (t:=3092354) rfl
  have h78677 : Residue 252001 8185321 78677 4677058 := h39338.bit (t:=1408301166663) rfl
  have h157355 : Residue 252001 8185321 157355 3002160 := h78677.bit (t:=673460393524) rfl
  have h314710 : Residue 252001 8185321 314710 1303327 := h157355.sq (t:=1101113) rfl
  have h629420 : Residue 252001 8185321 629420 2528404 := h314710.sq (t:=207525) rfl
  have f13 : Tests 252001 8185321 8182460 13 := Tests.leaf prime_13.arith (t:=629420) rfl
    (h629420.miss (by decide) (by decide) (by decide))
  have h44 : Residue 252001 8185321 44 1770613 := h22.sq (t:=10851) rfl
  have h89 : Residue 252001 8185321 89 36271 := h44.bit (t:=96519229338) rfl
  have h178 : Residue 252001 8185321 178 5934081 := h89.sq (t:=160) rfl
  have h357 : Residue 252001 8185321 357 1330593 := h178.bit (t:=1084110345408) rfl
  have h715 : Residue 252001 8185321 715 8003876 := h357.bit (t:=54507594613) rfl
  have h1430 : Residue 252001 8185321 1430 926963 := h715.sq (t:=7826453) rfl
  have h2860 : Residue 252001 8185321 2860 6331394 := h1430.sq (t:=104975) rfl
  have f2861 : Tests 252001 8185321 8182460 2861 := Tests.leaf prime_2861.arith (t:=2860) rfl
    (h2860.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h8182460 ((f2.pair (f2.pair f5)).pair (f11.pair (f13.pair f2861)))

theorem inner_2062709077321 : Inner 720719999 2062709077321 :=
  inner_pin (a:=2860) (b:=252000) (k:=252000) prime_2861 prime_252001 (by decide) rfl rfl
    ord_252001_8185321_8182460 ord_2861_252001_252000 rfl rfl (by decide)

theorem ord_286001_6355441_6352920 : Order 286001 6355441 6352920 := by
  have h0 := Residue.one 286001 6355441
  have h1 : Residue 286001 6355441 1 286001 := h0.bit (t:=0) rfl
  have h3 : Residue 286001 6355441 3 5572405 := h1.bit (t:=3680924956) rfl
  have h6 : Residue 286001 6355441 6 4206821 := h3.sq (t:=4885844) rfl
  have h12 : Residue 286001 6355441 12 983764 := h6.sq (t:=2784597) rfl
  have h24 : Residue 286001 6355441 24 4118539 := h12.sq (t:=152277) rfl
  have h48 : Residue 286001 6355441 48 2882130 := h24.sq (t:=2668951) rfl
  have h96 : Residue 286001 6355441 96 3907403 := h48.sq (t:=1307017) rfl
  have h193 : Residue 286001 6355441 193 2149816 := h96.bit (t:=687065705473) rfl
  have h387 : Residue 286001 6355441 387 4099586 := h193.bit (t:=207981373470) rfl
  have h775 : Residue 286001 6355441 775 1708413 := h387.bit (t:=756313518263) rfl
  have h1551 : Residue 286001 6355441 1551 6276950 := h775.bit (t:=131343200659) rfl
  have h3102 : Residue 286001 6355441 3102 2414752 := h1551.sq (t:=6199428) rfl
  have h6204 : Residue 286001 6355441 6204 5435619 := h3102.sq (t:=917485) rfl
  have h12408 : Residue 286001 6355441 12408 4428559 := h6204.sq (t:=4648922) rfl
  have h24816 : Residue 286001 6355441 24816 187960 := h12408.sq (t:=3085881) rfl
  have h49632 : Residue 286001 6355441 49632 5420522 := h24816.sq (t:=5558) rfl
  have h99264 : Residue 286001 6355441 99264 3380390 := h49632.sq (t:=4623134) rfl
  have h198528 : Residue 286001 6355441 198528 4477628 := h99264.sq (t:=1797992) rfl
  have h397057 : Residue 286001 6355441 397057 5273405 := h198528.bit (t:=902231279619) rfl
  have h794115 : Residue 286001 6355441 794115 5741522 := h397057.bit (t:=1251422944983) rfl
  have h1588230 : Residue 286001 6355441 1588230 6176379 := h794115.sq (t:=5186905) rfl
  have h3176460 : Residue 286001 6355441 3176460 6355440 := h1588230.sq (t:=6002361) rfl
  have h6352920 : Residue 286001 6355441 6352920 1 := h3176460.sq (t:=6355439) rfl
  have f2 : Tests 286001 6355441 6352920 2 := Tests.leaf primeTwo.arith (t:=3176460) rfl
    (h3176460.miss (by decide) (by decide) (by decide))
  have h2 : Residue 286001 6355441 2 2046331 := h1.sq (t:=12870) rfl
  have h4 : Residue 286001 6355441 4 3950922 := h2.sq (t:=658879) rfl
  have h8 : Residue 286001 6355441 8 1702195 := h4.sq (t:=2456129) rfl
  have h16 : Residue 286001 6355441 16 3199802 := h8.sq (t:=455903) rfl
  have h32 : Residue 286001 6355441 32 2990266 := h16.sq (t:=1611018) rfl
  have h64 : Residue 286001 6355441 64 4722862 := h32.sq (t:=1406934) rfl
  have h129 : Residue 286001 6355441 129 358981 := h64.bit (t:=1003765748143) rfl
  have h258 : Residue 286001 6355441 258 4436645 := h129.sq (t:=20276) rfl
  have h517 : Residue 286001 6355441 517 606003 := h258.bit (t:=885790911542) rfl
  have h1034 : Residue 286001 6355441 1034 3188706 := h517.sq (t:=57783) rfl
  have h2068 : Residue 286001 6355441 2068 4694412 := h1034.sq (t:=1599864) rfl
  have h4136 : Residue 286001 6355441 4136 6002803 := h2068.sq (t:=3467501) rfl
  have h8272 : Residue 286001 6355441 8272 3000438 := h4136.sq (t:=5669731) rfl
  have h16544 : Residue 286001 6355441 16544 6195642 := h8272.sq (t:=1416522) rfl
  have h33088 : Residue 286001 6355441 33088 5913904 := h16544.sq (t:=6039860) rfl
  have h66176 : Residue 286001 6355441 66176 1769694 := h33088.sq (t:=5503042) rfl
  have h132352 : Residue 286001 6355441 132352 1703979 := h66176.sq (t:=492777) rfl
  have h264705 : Residue 286001 6355441 264705 5567811 := h132352.bit (t:=130662311430) rfl
  have h529410 : Residue 286001 6355441 529410 65449 := h264705.sq (t:=4877792) rfl
  have h1058820 : Residue 286001 6355441 1058820 4367 := h529410.sq (t:=674) rfl
  have h2117640 : Residue 286001 6355441 2117640 4366 := h1058820.sq (t:=3) rfl
  have f3 : Tests 286001 6355441 6352920 3 := Tests.leaf primeThree.arith (t:=2117640) rfl
    (h2117640.miss (by decide) (by decide) (by decide))
  have h9 : Residue 286001 6355441 9 2691595 := h4.bit (t:=702455426729) rfl
  have h19 : Residue 286001 6355441 19 2545527 := h9.bit (t:=326017780178) rfl
  have h38 : Residue 286001 6355441 38 5125297 := h19.sq (t:=1019552) rfl
  have h77 : Residue 286001 6355441 77 3999635 := h38.bit (t:=1182115560414) rfl
  have h155 : Residue 286001 6355441 155 3417234 := h77.bit (t:=719884098551) rfl
  have h310 : Residue 286001 6355441 310 917356 := h155.sq (t:=1837400) rfl
  have h620 : Residue 286001 6355441 620 5377044 := h310.sq (t:=132412) rfl
  have h1240 : Residue 286001 6355441 1240 4166189 := h620.sq (t:=4549267) rfl
  have h2481 : Residue 286001 6355441 2481 3603541 := h1240.bit (t:=781087694980) rfl
  have h4963 : Residue 286001 6355441 4963 655276 := h2481.bit (t:=584360424205) rfl
  have h9926 : Residue 286001 6355441 9926 331334 := h4963.sq (t:=67562) rfl
  have h19852 : Residue 286001 6355441 19852 4687163 := h9926.sq (t:=17273) rfl
  have h39705 : Residue 286001 6355441 39705 5563792 := h19852.bit (t:=988648641097) rfl
  have h79411 : Residue 286001 6355441 79411 4811355 := h39705.bit (t:=1393040143349) rfl
  have h158823 : Residue 286001 6355441 158823 1795496 := h79411.bit (t:=1041733581169) rfl
  have h317646 : Residue 286001 6355441 317646 2083325 := h158823.sq (t:=507251) rfl
  have h635292 : Residue 286001 6355441 635292 4354228 := h317646.sq (t:=682917) rfl
  have h1270584 : Residue 286001 6355441 1270584 4102424 := h635292.sq (t:=2983160) rfl
  have f5 : Tests 286001 6355441 6352920 5 := Tests.leaf five_prime.arith (t:=1270584) rfl
    (h1270584.miss (by decide) (by decide) (by decide))
  have h13 : Residue 286001 6355441 13 2114694 := h6.bit (t:=796397570867) rfl
  have h27 : Residue 286001 6355441 27 2543990 := h13.bit (t:=201241213006) rfl
  have h55 : Residue 286001 6355441 55 944484 := h27.bit (t:=291241098176) rfl
  have h110 : Residue 286001 6355441 110 327496 := h55.sq (t:=140360) rfl
  have h221 : Residue 286001 6355441 221 4656555 := h110.bit (t:=4826517221) rfl
  have h443 : Residue 286001 6355441 443 4109325 := h221.bit (t:=975778700700) rfl
  have h886 : Residue 286001 6355441 886 5398923 := h443.sq (t:=2657022) rfl
  have h1772 : Residue 286001 6355441 1772 3753405 := h886.sq (t:=4586364) rfl
  have h3545 : Residue 286001 6355441 3545 2866901 := h1772.bit (t:=633975852964) rfl
  have h7090 : Residue 286001 6355441 7090 4469520 := h3545.sq (t:=1293241) rfl
  have h14180 : Residue 286001 6355441 14180 2571411 := h7090.sq (t:=3143229) rfl
  have h28361 : Residue 286001 6355441 28361 3935893 := h14180.bit (t:=297553357508) rfl
  have h56722 : Residue 286001 6355441 56722 6089651 := h28361.sq (t:=2437478) rfl
  have h113445 : Residue 286001 6355441 113445 5141100 := h56722.bit (t:=1668809132861) rfl
  have h226890 : Residue 286001 6355441 226890 2866256 := h113445.sq (t:=4158784) rfl
  have h453780 : Residue 286001 6355441 453780 5449917 := h226890.sq (t:=1292659) rfl
  have h907560 : Residue 286001 6355441 907560 1072197 := h453780.sq (t:=4673412) rfl
  have f7 : Tests 286001 6355441 6352920 7 := Tests.leaf prime_7.arith (t:=907560) rfl
    (h907560.miss (by decide) (by decide) (by decide))
  have h39 : Residue 286001 6355441 39 2088734 := h19.bit (t:=291593122195) rfl
  have h78 : Residue 286001 6355441 78 2850368 := h39.sq (t:=686468) rfl
  have h157 : Residue 286001 6355441 157 1823210 := h78.bit (t:=365614766454) rfl
  have h315 : Residue 286001 6355441 315 1798678 := h157.bit (t:=149587480942) rfl
  have h630 : Residue 286001 6355441 630 5306634 := h315.sq (t:=509050) rfl
  have h1260 : Residue 286001 6355441 1260 2750410 := h630.sq (t:=4430906) rfl
  have h2520 : Residue 286001 6355441 2520 854620 := h1260.sq (t:=1190280) rfl
  have f2521 : Tests 286001 6355441 6352920 2521 := Tests.leaf prime_2521.arith (t:=2520) rfl
    (h2520.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h6352920 (((f2.pair f2).pair (f2.pair f3)).pair ((f3.pair f5).pair (f7.pair f2521)))

theorem inner_1817662481441 : Inner 720719999 1817662481441 :=
  inner_pin (a:=2520) (b:=286000) (k:=286000) prime_2521 prime_286001 (by decide) rfl rfl
    ord_286001_6355441_6352920 ord_2521_286001_286000 rfl rfl (by decide)

theorem ord_5_73_72 : Order 5 73 72 := by
  have h0 := Residue.one 5 73
  have h1 : Residue 5 73 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 73 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 73 4 41 := h2.sq (t:=8) rfl
  have h9 : Residue 5 73 9 10 := h4.bit (t:=115) rfl
  have h18 : Residue 5 73 18 27 := h9.sq (t:=1) rfl
  have h36 : Residue 5 73 36 72 := h18.sq (t:=9) rfl
  have h72 : Residue 5 73 72 1 := h36.sq (t:=71) rfl
  have f2 : Tests 5 73 72 2 := Tests.leaf primeTwo.arith (t:=36) rfl
    (h36.miss (by decide) (by decide) (by decide))
  have h3 : Residue 5 73 3 52 := h1.bit (t:=1) rfl
  have h6 : Residue 5 73 6 3 := h3.sq (t:=37) rfl
  have h12 : Residue 5 73 12 9 := h6.sq (t:=0) rfl
  have h24 : Residue 5 73 24 8 := h12.sq (t:=1) rfl
  have f3 : Tests 5 73 72 3 := Tests.leaf primeThree.arith (t:=24) rfl
    (h24.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h72 ((f2.pair f2).pair (f2.pair (f3.pair f3)))

theorem prime_73 : Prime 73 := lucas (a:=5) (k:=72) (by decide) rfl ord_5_73_72

theorem ord_2_293_292 : Order 2 293 292 := by
  have h0 := Residue.one 2 293
  have h1 : Residue 2 293 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 293 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 293 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 293 9 219 := h4.bit (t:=1) rfl
  have h18 : Residue 2 293 18 202 := h9.sq (t:=163) rfl
  have h36 : Residue 2 293 36 77 := h18.sq (t:=139) rfl
  have h73 : Residue 2 293 73 138 := h36.bit (t:=40) rfl
  have h146 : Residue 2 293 146 292 := h73.sq (t:=64) rfl
  have h292 : Residue 2 293 292 1 := h146.sq (t:=291) rfl
  have f2 : Tests 2 293 292 2 := Tests.leaf primeTwo.arith (t:=146) rfl
    (h146.miss (by decide) (by decide) (by decide))
  have f73 : Tests 2 293 292 73 := Tests.leaf prime_73.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h292 (f2.pair (f2.pair f73))

theorem prime_293 : Prime 293 := lucas (a:=2) (k:=292) (by decide) rfl ord_2_293_292

theorem ord_1228501_587_586 : Order 1228501 587 586 := by
  have h0 := Residue.one 1228501 587
  have h1 : Residue 1228501 587 1 497 := h0.bit (t:=2092) rfl
  have h2 : Residue 1228501 587 2 469 := h1.sq (t:=420) rfl
  have h4 : Residue 1228501 587 4 423 := h2.sq (t:=374) rfl
  have h9 : Residue 1228501 587 9 148 := h4.bit (t:=374470963) rfl
  have h18 : Residue 1228501 587 18 185 := h9.sq (t:=37) rfl
  have h36 : Residue 1228501 587 36 179 := h18.sq (t:=58) rfl
  have h73 : Residue 1228501 587 73 241 := h36.bit (t:=67056900) rfl
  have h146 : Residue 1228501 587 146 555 := h73.sq (t:=98) rfl
  have h293 : Residue 1228501 587 293 586 := h146.bit (t:=644649097) rfl
  have h586 : Residue 1228501 587 586 1 := h293.sq (t:=585) rfl
  have f2 : Tests 1228501 587 586 2 := Tests.leaf primeTwo.arith (t:=293) rfl
    (h293.miss (by decide) (by decide) (by decide))
  have f293 : Tests 1228501 587 586 293 := Tests.leaf prime_293.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h586 (f2.pair f293)

theorem prime_587 : Prime 587 := lucas (a:=1228501) (k:=586) (by decide) rfl ord_1228501_587_586

theorem ord_2_1228501_1228500 : Order 2 1228501 1228500 := by
  have h0 := Residue.one 2 1228501
  have h1 : Residue 2 1228501 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 1228501 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 1228501 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 1228501 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 1228501 18 262144 := h9.sq (t:=0) rfl
  have h37 : Residue 2 1228501 37 404097 := h18.bit (t:=111875) rfl
  have h74 : Residue 2 1228501 74 803988 := h37.sq (t:=132921) rfl
  have h149 : Residue 2 1228501 149 36954 := h74.bit (t:=1052334) rfl
  have h299 : Residue 2 1228501 299 238509 := h149.bit (t:=2223) rfl
  have h599 : Residue 2 1228501 599 380051 := h299.bit (t:=92611) rfl
  have h1199 : Residue 2 1228501 1199 429056 := h599.bit (t:=235146) rfl
  have h2399 : Residue 2 1228501 2399 38075 := h1199.bit (t:=299697) rfl
  have h4798 : Residue 2 1228501 4798 74445 := h2399.sq (t:=1180) rfl
  have h9597 : Residue 2 1228501 9597 580028 := h4798.bit (t:=9022) rfl
  have h19195 : Residue 2 1228501 19195 221856 := h9597.bit (t:=547712) rfl
  have h38390 : Residue 2 1228501 38390 192171 := h19195.sq (t:=40065) rfl
  have h76781 : Residue 2 1228501 76781 677861 := h38390.bit (t:=60121) rfl
  have h153562 : Residue 2 1228501 153562 534792 := h76781.sq (t:=374029) rfl
  have h307125 : Residue 2 1228501 307125 158916 := h153562.bit (t:=465612) rfl
  have h614250 : Residue 2 1228501 614250 1228500 := h307125.sq (t:=20556) rfl
  have h1228500 : Residue 2 1228501 1228500 1 := h614250.sq (t:=1228499) rfl
  have f2 : Tests 2 1228501 1228500 2 := Tests.leaf primeTwo.arith (t:=614250) rfl
    (h614250.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 1228501 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 1228501 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 1228501 12 4096 := h6.sq (t:=0) rfl
  have h24 : Residue 2 1228501 24 806703 := h12.sq (t:=13) rfl
  have h49 : Residue 2 1228501 49 390465 := h24.bit (t:=1059453) rfl
  have h99 : Residue 2 1228501 99 827741 := h49.bit (t:=248209) rfl
  have h199 : Residue 2 1228501 199 998730 := h99.bit (t:=1115432) rfl
  have h399 : Residue 2 1228501 399 992433 := h199.bit (t:=1623867) rfl
  have h799 : Residue 2 1228501 799 448023 := h399.bit (t:=1603455) rfl
  have h1599 : Residue 2 1228501 1599 888779 := h799.bit (t:=326779) rfl
  have h3199 : Residue 2 1228501 3199 250179 := h1599.bit (t:=1286003) rfl
  have h6398 : Residue 2 1228501 6398 1091594 := h3199.sq (t:=50947) rfl
  have h12796 : Residue 2 1228501 12796 286892 := h6398.sq (t:=969944) rfl
  have h25593 : Residue 2 1228501 25593 1047833 := h12796.bit (t:=133995) rfl
  have h51187 : Residue 2 1228501 51187 537809 := h25593.bit (t:=1787469) rfl
  have h102375 : Residue 2 1228501 102375 490082 := h51187.bit (t:=470880) rfl
  have h204750 : Residue 2 1228501 204750 1050218 := h102375.sq (t:=195506) rfl
  have h409500 : Residue 2 1228501 409500 1050217 := h204750.sq (t:=897807) rfl
  have f3 : Tests 2 1228501 1228500 3 := Tests.leaf primeThree.arith (t:=409500) rfl
    (h409500.miss (by decide) (by decide) (by decide))
  have h7 : Residue 2 1228501 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 1228501 14 16384 := h7.sq (t:=0) rfl
  have h29 : Residue 2 1228501 29 15975 := h14.bit (t:=437) rfl
  have h59 : Residue 2 1228501 59 573335 := h29.bit (t:=415) rfl
  have h119 : Residue 2 1228501 119 1105306 := h59.bit (t:=535144) rfl
  have h239 : Residue 2 1228501 239 213342 := h119.bit (t:=1988930) rfl
  have h479 : Residue 2 1228501 479 150830 := h239.bit (t:=74098) rfl
  have h959 : Residue 2 1228501 959 614764 := h479.bit (t:=37036) rfl
  have h1919 : Residue 2 1228501 1919 1141615 := h959.bit (t:=615277) rfl
  have h3839 : Residue 2 1228501 3839 76702 := h1919.bit (t:=2121748) rfl
  have h7678 : Residue 2 1228501 7678 1134016 := h3839.sq (t:=4788) rfl
  have h15356 : Residue 2 1228501 15356 1126959 := h7678.sq (t:=1046797) rfl
  have h30712 : Residue 2 1228501 30712 1197372 := h15356.sq (t:=1033809) rfl
  have h61425 : Residue 2 1228501 61425 683205 := h30712.bit (t:=2334063) rfl
  have h122850 : Residue 2 1228501 122850 117075 := h61425.sq (t:=379950) rfl
  have h245700 : Residue 2 1228501 245700 169968 := h122850.sq (t:=11157) rfl
  have f5 : Tests 2 1228501 1228500 5 := Tests.leaf five_prime.arith (t:=245700) rfl
    (h245700.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 1228501 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 1228501 10 1024 := h5.sq (t:=0) rfl
  have h21 : Residue 2 1228501 21 868651 := h10.bit (t:=1) rfl
  have h42 : Residue 2 1228501 42 646094 := h21.sq (t:=614207) rfl
  have h85 : Residue 2 1228501 85 376084 := h42.bit (t:=679588) rfl
  have h171 : Residue 2 1228501 171 24349 := h85.bit (t:=230263) rfl
  have h342 : Residue 2 1228501 342 736319 := h171.sq (t:=482) rfl
  have h685 : Residue 2 1228501 685 1074377 := h342.bit (t:=882645) rfl
  have h1371 : Residue 2 1228501 1371 1052581 := h685.bit (t:=1879177) rfl
  have h2742 : Residue 2 1228501 2742 677709 := h1371.sq (t:=901852) rfl
  have h5484 : Residue 2 1228501 5484 876320 := h2742.sq (t:=373861) rfl
  have h10968 : Residue 2 1228501 10968 767300 := h5484.sq (t:=625100) rfl
  have h21937 : Residue 2 1228501 21937 27516 := h10968.bit (t:=958484) rfl
  have h43875 : Residue 2 1228501 43875 747280 := h21937.bit (t:=1232) rfl
  have h87750 : Residue 2 1228501 87750 1212341 := h43875.sq (t:=454559) rfl
  have h175500 : Residue 2 1228501 175500 703388 := h87750.sq (t:=1196393) rfl
  have f7 : Tests 2 1228501 1228500 7 := Tests.leaf prime_7.arith (t:=175500) rfl
    (h175500.miss (by decide) (by decide) (by decide))
  have h11 : Residue 2 1228501 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 1228501 23 1017602 := h11.bit (t:=6) rfl
  have h46 : Residue 2 1228501 46 509496 := h23.sq (t:=842908) rfl
  have h92 : Residue 2 1228501 92 227213 := h46.sq (t:=211303) rfl
  have h184 : Residue 2 1228501 184 449846 := h92.sq (t:=42023) rfl
  have h369 : Residue 2 1228501 369 563988 := h184.bit (t:=329444) rfl
  have h738 : Residue 2 1228501 738 213725 := h369.sq (t:=258919) rfl
  have h1476 : Residue 2 1228501 1476 251443 := h738.sq (t:=37182) rfl
  have h2953 : Residue 2 1228501 2953 13570 := h1476.bit (t:=102928) rfl
  have h5906 : Residue 2 1228501 5906 1098251 := h2953.sq (t:=149) rfl
  have h11812 : Residue 2 1228501 11812 692191 := h5906.sq (t:=981810) rfl
  have h23625 : Residue 2 1228501 23625 182441 := h11812.bit (t:=780021) rfl
  have h47250 : Residue 2 1228501 47250 940888 := h23625.sq (t:=27093) rfl
  have h94500 : Residue 2 1228501 94500 122934 := h47250.sq (t:=720610) rfl
  have f13 : Tests 2 1228501 1228500 13 := Tests.leaf prime_13.arith (t:=94500) rfl
    (h94500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1228500 (((f2.pair f2).pair (f3.pair (f3.pair f3))).pair ((f5.pair f5).pair (f5.pair (f7.pair f13))))

theorem prime_1228501 : Prime 1228501 := lucas (a:=2) (k:=1228500) (by decide) rfl ord_2_1228501_1228500

theorem ord_587_1228501_409500 : Order 587 1228501 409500 := by
  have h0 := Residue.one 587 1228501
  have h1 : Residue 587 1228501 1 587 := h0.bit (t:=0) rfl
  have h3 : Residue 587 1228501 3 787839 := h1.bit (t:=164) rfl
  have h6 : Residue 587 1228501 6 1216180 := h3.sq (t:=505241) rfl
  have h12 : Residue 587 1228501 12 701418 := h6.sq (t:=1203982) rfl
  have h24 : Residue 587 1228501 24 815747 := h12.sq (t:=400477) rfl
  have h49 : Residue 587 1228501 49 973501 := h24.bit (t:=317960782) rfl
  have h99 : Residue 587 1228501 99 281379 := h49.bit (t:=452830208) rfl
  have h199 : Residue 587 1228501 199 57930 := h99.bit (t:=37830837) rfl
  have h399 : Residue 587 1228501 399 625798 := h199.bit (t:=1603502) rfl
  have h799 : Residue 587 1228501 799 966330 := h399.bit (t:=187124618) rfl
  have h1599 : Residue 587 1228501 1599 339794 := h799.bit (t:=446183506) rfl
  have h3199 : Residue 587 1228501 3199 728074 := h1599.bit (t:=55168858) rfl
  have h6398 : Residue 587 1228501 6398 938982 := h3199.sq (t:=431494) rfl
  have h12796 : Residue 587 1228501 12796 628131 := h6398.sq (t:=717693) rfl
  have h25593 : Residue 587 1228501 25593 785572 := h12796.bit (t:=188522435) rfl
  have h51187 : Residue 587 1228501 51187 1114801 := h25593.bit (t:=294872707) rfl
  have h102375 : Residue 587 1228501 102375 158916 := h51187.bit (t:=593823371) rfl
  have h204750 : Residue 587 1228501 204750 1228500 := h102375.sq (t:=20556) rfl
  have h409500 : Residue 587 1228501 409500 1 := h204750.sq (t:=1228499) rfl
  have f2 : Tests 587 1228501 409500 2 := Tests.leaf primeTwo.arith (t:=204750) rfl
    (h204750.miss (by decide) (by decide) (by decide))
  have h2 : Residue 587 1228501 2 344569 := h1.sq (t:=0) rfl
  have h4 : Residue 587 1228501 4 545117 := h2.sq (t:=96644) rfl
  have h8 : Residue 587 1228501 8 264807 := h4.sq (t:=241882) rfl
  have h16 : Residue 587 1228501 16 1138670 := h8.sq (t:=57079) rfl
  have h33 : Residue 587 1228501 33 1155503 := h16.bit (t:=619524297) rfl
  have h66 : Residue 587 1228501 66 699167 := h33.sq (t:=1086842) rfl
  have h133 : Residue 587 1228501 133 793380 := h66.bit (t:=233573963) rfl
  have h266 : Residue 587 1228501 266 1081527 := h133.sq (t:=512373) rfl
  have h533 : Residue 587 1228501 533 1184294 := h266.bit (t:=558904129) rfl
  have h1066 : Residue 587 1228501 1066 942259 := h533.sq (t:=1141677) rfl
  have h2132 : Residue 587 1228501 2132 836870 := h1066.sq (t:=722711) rfl
  have h4265 : Residue 587 1228501 4265 8734 := h2132.bit (t:=334640566) rfl
  have h8531 : Residue 587 1228501 8531 344823 := h4265.bit (t:=36449) rfl
  have h17062 : Residue 587 1228501 17062 1203543 := h8531.sq (t:=96786) rfl
  have h34125 : Residue 587 1228501 34125 897335 := h17062.bit (t:=692127028) rfl
  have h68250 : Residue 587 1228501 68250 178284 := h34125.sq (t:=655441) rfl
  have h136500 : Residue 587 1228501 136500 178283 := h68250.sq (t:=25873) rfl
  have f3 : Tests 587 1228501 409500 3 := Tests.leaf primeThree.arith (t:=136500) rfl
    (h136500.miss (by decide) (by decide) (by decide))
  have h9 : Residue 587 1228501 9 650583 := h4.bit (t:=141984860) rfl
  have h19 : Residue 587 1228501 19 348900 := h9.bit (t:=202240443) rfl
  have h39 : Residue 587 1228501 39 145626 := h19.bit (t:=58165374) rfl
  have h79 : Residue 587 1228501 79 810657 := h39.bit (t:=10133055) rfl
  have h159 : Residue 587 1228501 159 325248 := h79.bit (t:=314005215) rfl
  have h319 : Residue 587 1228501 319 369759 := h159.bit (t:=50546589) rfl
  have h639 : Residue 587 1228501 639 50437 := h319.bit (t:=65328110) rfl
  have h1279 : Residue 587 1228501 1279 148786 := h639.bit (t:=1215517) rfl
  have h2559 : Residue 587 1228501 2559 1054163 := h1279.bit (t:=10577589) rfl
  have h5118 : Residue 587 1228501 5118 623504 := h2559.sq (t:=904565) rfl
  have h10237 : Residue 587 1228501 10237 620152 := h5118.bit (t:=185755240) rfl
  have h20475 : Residue 587 1228501 20475 683205 := h10237.bit (t:=183763343) rfl
  have h40950 : Residue 587 1228501 40950 117075 := h20475.sq (t:=379950) rfl
  have h81900 : Residue 587 1228501 81900 169968 := h40950.sq (t:=11157) rfl
  have f5 : Tests 587 1228501 409500 5 := Tests.leaf five_prime.arith (t:=81900) rfl
    (h81900.miss (by decide) (by decide) (by decide))
  have h7 : Residue 587 1228501 7 138579 := h3.bit (t:=296577048) rfl
  have h14 : Residue 587 1228501 14 211609 := h7.sq (t:=15632) rfl
  have h28 : Residue 587 1228501 28 735932 := h14.sq (t:=36449) rfl
  have h57 : Residue 587 1228501 57 966 := h28.bit (t:=258784322) rfl
  have h114 : Residue 587 1228501 114 933156 := h57.sq (t:=0) rfl
  have h228 : Residue 587 1228501 228 184021 := h114.sq (t:=708815) rfl
  have h457 : Residue 587 1228501 457 7165 := h228.bit (t:=16180702) rfl
  have h914 : Residue 587 1228501 914 968684 := h457.sq (t:=41) rfl
  have h1828 : Residue 587 1228501 1828 1200541 := h914.sq (t:=763815) rfl
  have h3656 : Residue 587 1228501 3656 434964 := h1828.sq (t:=1173217) rfl
  have h7312 : Residue 587 1228501 7312 841793 := h3656.sq (t:=154003) rfl
  have h14625 : Residue 587 1228501 14625 470081 := h7312.bit (t:=338589282) rfl
  have h29250 : Residue 587 1228501 29250 757687 := h14625.sq (t:=179874) rfl
  have h58500 : Residue 587 1228501 58500 16160 := h29250.sq (t:=467309) rfl
  have f7 : Tests 587 1228501 409500 7 := Tests.leaf prime_7.arith (t:=58500) rfl
    (h58500.miss (by decide) (by decide) (by decide))
  have h15 : Residue 587 1228501 15 135882 := h7.bit (t:=9176085) rfl
  have h30 : Residue 587 1228501 30 776395 := h15.sq (t:=15029) rfl
  have h61 : Residue 587 1228501 61 784594 := h30.bit (t:=288023581) rfl
  have h123 : Residue 587 1228501 123 948273 := h61.bit (t:=294138959) rfl
  have h246 : Residue 587 1228501 246 719563 := h123.sq (t:=731966) rfl
  have h492 : Residue 587 1228501 492 737004 := h246.sq (t:=421465) rfl
  have h984 : Residue 587 1228501 984 549872 := h492.sq (t:=442144) rfl
  have h1968 : Residue 587 1228501 1968 550264 := h984.sq (t:=246120) rfl
  have h3937 : Residue 587 1228501 3937 687289 := h1968.bit (t:=144678763) rfl
  have h7875 : Residue 587 1228501 7875 453727 := h3937.bit (t:=225705100) rfl
  have h15750 : Residue 587 1228501 15750 906953 := h7875.sq (t:=167576) rfl
  have h31500 : Residue 587 1228501 31500 15142 := h15750.sq (t:=669567) rfl
  have f13 : Tests 587 1228501 409500 13 := Tests.leaf prime_13.arith (t:=31500) rfl
    (h31500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h409500 (((f2.pair f2).pair (f3.pair f3)).pair ((f5.pair f5).pair (f5.pair (f7.pair f13))))

theorem ord_1228501_344569_343982 : Order 1228501 344569 343982 := by
  have h0 := Residue.one 1228501 344569
  have h1 : Residue 1228501 344569 1 194794 := h0.bit (t:=3) rfl
  have h2 : Residue 1228501 344569 2 75018 := h1.sq (t:=110122) rfl
  have h5 : Residue 1228501 344569 5 54089 := h2.bit (t:=20064589315) rfl
  have h10 : Residue 1228501 344569 10 229111 := h5.sq (t:=8490) rfl
  have h20 : Residue 1228501 344569 20 208861 := h10.sq (t:=152340) rfl
  have h41 : Residue 1228501 344569 41 251776 := h20.bit (t:=155529944805) rfl
  have h83 : Residue 1228501 344569 83 230287 := h41.bit (t:=226010164281) rfl
  have h167 : Residue 1228501 344569 167 279060 := h83.bit (t:=189076761961) rfl
  have h335 : Residue 1228501 344569 335 9271 := h167.bit (t:=277647963041) rfl
  have h671 : Residue 1228501 344569 671 209684 := h335.bit (t:=306444953) rfl
  have h1343 : Residue 1228501 344569 1343 82969 := h671.bit (t:=156758066223) rfl
  have h2687 : Residue 1228501 344569 2687 258779 := h1343.bit (t:=24543190778) rfl
  have h5374 : Residue 1228501 344569 5374 274829 := h2687.sq (t:=194348) rfl
  have h10749 : Residue 1228501 344569 10749 33008 := h5374.bit (t:=269292604757) rfl
  have h21498 : Residue 1228501 344569 21498 886 := h10749.sq (t:=3162) rfl
  have h42997 : Residue 1228501 344569 42997 24573 := h21498.bit (t:=2798767) rfl
  have h85995 : Residue 1228501 344569 85995 106866 := h42997.bit (t:=2152859427) rfl
  have h171991 : Residue 1228501 344569 171991 344568 := h85995.bit (t:=40717248252) rfl
  have h343982 : Residue 1228501 344569 343982 1 := h171991.sq (t:=344567) rfl
  have f2 : Tests 1228501 344569 343982 2 := Tests.leaf primeTwo.arith (t:=171991) rfl
    (h171991.miss (by decide) (by decide) (by decide))
  have h4 : Residue 1228501 344569 4 199416 := h2.sq (t:=16332) rfl
  have h9 : Residue 1228501 344569 9 168617 := h4.bit (t:=141781417231) rfl
  have h18 : Residue 1228501 344569 18 270792 := h9.sq (t:=82513) rfl
  have h36 : Residue 1228501 344569 36 233805 := h18.sq (t:=212811) rfl
  have h73 : Residue 1228501 344569 73 240911 := h36.bit (t:=194897783806) rfl
  have h146 : Residue 1228501 344569 146 285837 := h73.sq (t:=168436) rfl
  have h293 : Residue 1228501 344569 293 218363 := h146.bit (t:=291297127474) rfl
  have h587 : Residue 1228501 344569 587 219448 := h293.bit (t:=170003325309) rfl
  have h1174 : Residue 1228501 344569 1174 116695 := h587.sq (t:=139761) rfl
  have f293 : Tests 1228501 344569 343982 293 := Tests.leaf prime_293.arith (t:=1174) rfl
    (h1174.miss (by decide) (by decide) (by decide))
  have h586 : Residue 1228501 344569 586 252411 := h293.sq (t:=138382) rfl
  have f587 : Tests 1228501 344569 343982 587 := Tests.leaf prime_587.arith (t:=586) rfl
    (h586.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h343982 (f2.pair (f293.pair f587))

theorem inner_423303361069 : Inner 720719999 423303361069 :=
  inner_pin (a:=586) (b:=1228500) (k:=409500) prime_587 prime_1228501 (by decide) rfl rfl
    ord_1228501_344569_343982 ord_587_1228501_409500 rfl rfl (by decide)

theorem ord_450451_2563201_2561600 : Order 450451 2563201 2561600 := by
  have h0 := Residue.one 450451 2563201
  have h1 : Residue 450451 2563201 1 450451 := h0.bit (t:=0) rfl
  have h2 : Residue 450451 2563201 2 549040 := h1.sq (t:=79161) rfl
  have h4 : Residue 450451 2563201 4 2231196 := h2.sq (t:=117604) rfl
  have h9 : Residue 450451 2563201 9 2393258 := h4.bit (t:=874863578758) rfl
  have h19 : Residue 450451 2563201 19 652740 := h9.bit (t:=1006569878824) rfl
  have h39 : Residue 450451 2563201 39 375536 := h19.bit (t:=74876467264) rfl
  have h78 : Residue 450451 2563201 78 2531477 := h39.sq (t:=55019) rfl
  have h156 : Residue 450451 2563201 156 1637384 := h78.sq (t:=2500145) rfl
  have h312 : Residue 450451 2563201 312 139888 := h156.sq (t:=1045968) rfl
  have h625 : Residue 450451 2563201 625 2163724 := h312.bit (t:=3438949620) rfl
  have h1250 : Residue 450451 2563201 1250 2105671 := h625.sq (t:=1826505) rfl
  have h2501 : Residue 450451 2563201 2501 1800323 := h1250.bit (t:=779194580768) rfl
  have h5003 : Residue 450451 2563201 5003 1503821 := h2501.bit (t:=569594452958) rfl
  have h10006 : Residue 450451 2563201 10006 1242555 := h5003.sq (t:=882286) rfl
  have h20012 : Residue 450451 2563201 20012 1368876 := h10006.sq (t:=602349) rfl
  have h40025 : Residue 450451 2563201 40025 1146329 := h20012.bit (t:=329301045847) rfl
  have h80050 : Residue 450451 2563201 80050 1609174 := h40025.sq (t:=512667) rfl
  have h160100 : Residue 450451 2563201 160100 473639 := h80050.sq (t:=1010237) rfl
  have h320200 : Residue 450451 2563201 320200 2550801 := h160100.sq (t:=87520) rfl
  have h640400 : Residue 450451 2563201 640400 2531141 := h320200.sq (t:=2538460) rfl
  have h1280800 : Residue 450451 2563201 1280800 2563200 := h640400.sq (t:=2499481) rfl
  have h2561600 : Residue 450451 2563201 2561600 1 := h1280800.sq (t:=2563199) rfl
  have f2 : Tests 450451 2563201 2561600 2 := Tests.leaf primeTwo.arith (t:=1280800) rfl
    (h1280800.miss (by decide) (by decide) (by decide))
  have h3 : Residue 450451 2563201 3 42153 := h1.bit (t:=35658248098) rfl
  have h7 : Residue 450451 2563201 7 70695 := h3.bit (t:=312263964) rfl
  have h15 : Residue 450451 2563201 15 1498676 := h7.bit (t:=878298799) rfl
  have h31 : Residue 450451 2563201 31 362048 := h15.bit (t:=394712060528) rfl
  have h62 : Residue 450451 2563201 62 1781566 := h31.sq (t:=51138) rfl
  have h125 : Residue 450451 2563201 125 2404563 := h62.bit (t:=557787430393) rfl
  have h250 : Residue 450451 2563201 250 507626 := h125.sq (t:=2255743) rfl
  have h500 : Residue 450451 2563201 500 432944 := h250.sq (t:=100532) rfl
  have h1000 : Residue 450451 2563201 1000 1307609 := h500.sq (t:=73127) rfl
  have h2001 : Residue 450451 2563201 2001 1136324 := h1000.bit (t:=300483544607) rfl
  have h4002 : Residue 450451 2563201 4002 1786819 := h2001.sq (t:=503757) rfl
  have h8005 : Residue 450451 2563201 8005 1782066 := h4002.bit (t:=561081585145) rfl
  have h16010 : Residue 450451 2563201 16010 1890175 := h8005.sq (t:=1238981) rfl
  have h32020 : Residue 450451 2563201 32020 242358 := h16010.sq (t:=1393867) rfl
  have h64040 : Residue 450451 2563201 64040 1649249 := h32020.sq (t:=22915) rfl
  have h128080 : Residue 450451 2563201 128080 2063620 := h64040.sq (t:=1061181) rfl
  have h256160 : Residue 450451 2563201 256160 2294191 := h128080.sq (t:=1661409) rfl
  have h512320 : Residue 450451 2563201 512320 2089468 := h256160.sq (t:=2053413) rfl
  have f5 : Tests 450451 2563201 2561600 5 := Tests.leaf five_prime.arith (t:=512320) rfl
    (h512320.miss (by decide) (by decide) (by decide))
  have h6 : Residue 450451 2563201 6 577116 := h3.sq (t:=693) rfl
  have h12 : Residue 450451 2563201 12 539516 := h6.sq (t:=129940) rfl
  have h25 : Residue 450451 2563201 25 736473 := h12.bit (t:=51153287383) rfl
  have h50 : Residue 450451 2563201 50 1205722 := h25.sq (t:=211607) rfl
  have h100 : Residue 450451 2563201 100 2519717 := h50.sq (t:=567167) rfl
  have h200 : Residue 450451 2563201 200 1779119 := h100.sq (t:=2476970) rfl
  have h400 : Residue 450451 2563201 400 822874 := h200.sq (t:=1234887) rfl
  have h800 : Residue 450451 2563201 800 811706 := h400.sq (t:=264170) rfl
  have h1600 : Residue 450451 2563201 1600 939788 := h800.sq (t:=257048) rfl
  have f1601 : Tests 450451 2563201 2561600 1601 := Tests.leaf prime_1601.arith (t:=1600) rfl
    (h1600.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2561600 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f2).pair (f5.pair (f5.pair f1601))))

theorem inner_1154596453651 : Inner 720719999 1154596453651 :=
  inner_pin (a:=1600) (b:=450450) (k:=450450) prime_1601 prime_450451 (by decide) rfl rfl
    ord_450451_2563201_2561600 ord_1601_450451_450450 rfl rfl (by decide)

theorem ord_660001_1194649_1193556 : Order 660001 1194649 1193556 := by
  have h0 := Residue.one 660001 1194649
  have h1 : Residue 660001 1194649 1 660001 := h0.bit (t:=0) rfl
  have h2 : Residue 660001 1194649 2 39078 := h1.sq (t:=364627) rfl
  have h4 : Residue 660001 1194649 4 328662 := h2.sq (t:=1278) rfl
  have h9 : Residue 660001 1194649 9 137900 := h4.bit (t:=59676488056) rfl
  have h18 : Residue 660001 1194649 18 1181867 := h9.sq (t:=15917) rfl
  have h36 : Residue 660001 1194649 36 907260 := h18.sq (t:=1169221) rfl
  have h72 : Residue 660001 1194649 72 378706 := h36.sq (t:=689006) rfl
  have h145 : Residue 660001 1194649 145 119361 := h72.bit (t:=79233463675) rfl
  have h291 : Residue 660001 1194649 291 810960 := h145.bit (t:=7870986489) rfl
  have h582 : Residue 660001 1194649 582 652451 := h291.sq (t:=550501) rfl
  have h1165 : Residue 660001 1194649 1165 212473 := h582.bit (t:=235179829872) rfl
  have h2331 : Residue 660001 1194649 2331 584390 := h1165.bit (t:=24940879811) rfl
  have h4662 : Residue 660001 1194649 4662 946417 := h2331.sq (t:=285867) rfl
  have h9324 : Residue 660001 1194649 9324 325053 := h4662.sq (t:=749764) rfl
  have h18649 : Residue 660001 1194649 18649 899156 := h9324.bit (t:=58373082397) rfl
  have h37298 : Residue 660001 1194649 37298 412288 := h18649.sq (t:=676752) rfl
  have h74597 : Residue 660001 1194649 74597 291045 := h37298.bit (t:=93908663251) rfl
  have h149194 : Residue 660001 1194649 149194 604680 := h74597.sq (t:=70905) rfl
  have h298389 : Residue 660001 1194649 298389 371057 := h149194.bit (t:=202001911207) rfl
  have h596778 : Residue 660001 1194649 596778 1194648 := h298389.sq (t:=115249) rfl
  have h1193556 : Residue 660001 1194649 1193556 1 := h596778.sq (t:=1194647) rfl
  have f2 : Tests 660001 1194649 1193556 2 := Tests.leaf primeTwo.arith (t:=596778) rfl
    (h596778.miss (by decide) (by decide) (by decide))
  have h3 : Residue 660001 1194649 3 241817 := h1.bit (t:=240654206216) rfl
  have h6 : Residue 660001 1194649 6 976886 := h3.sq (t:=48947) rfl
  have h12 : Residue 660001 1194649 12 326763 := h6.sq (t:=798817) rfl
  have h24 : Residue 660001 1194649 24 1109145 := h12.sq (t:=89376) rfl
  have h48 : Residue 660001 1194649 48 876785 := h24.sq (t:=1029760) rfl
  have h97 : Residue 660001 1194649 97 1055202 := h48.bit (t:=424708049527) rfl
  have h194 : Residue 660001 1194649 194 164036 := h97.sq (t:=932032) rfl
  have h388 : Residue 660001 1194649 388 729869 := h194.sq (t:=22523) rfl
  have h777 : Residue 660001 1194649 777 511338 := h388.bit (t:=294302604727) rfl
  have h1554 : Residue 660001 1194649 1554 891508 := h777.sq (t:=218864) rfl
  have h3108 : Residue 660001 1194649 3108 870152 := h1554.sq (t:=665288) rfl
  have h6216 : Residue 660001 1194649 6216 745500 := h3108.sq (t:=633796) rfl
  have h12432 : Residue 660001 1194649 12432 420816 := h6216.sq (t:=465216) rfl
  have h24865 : Residue 660001 1194649 24865 854802 := h12432.bit (t:=97833762846) rfl
  have h49731 : Residue 660001 1194649 49731 890078 := h24865.bit (t:=403678229974) rfl
  have h99463 : Residue 660001 1194649 99463 827079 := h49731.bit (t:=437683730245) rfl
  have h198926 : Residue 660001 1194649 198926 70894 := h99463.sq (t:=572603) rfl
  have h397852 : Residue 660001 1194649 397852 70893 := h198926.sq (t:=4207) rfl
  have f3 : Tests 660001 1194649 1193556 3 := Tests.leaf primeThree.arith (t:=397852) rfl
    (h397852.miss (by decide) (by decide) (by decide))
  have h5 : Residue 660001 1194649 5 51136 := h2.bit (t:=843662852) rfl
  have h10 : Residue 660001 1194649 10 998484 := h5.sq (t:=2188) rfl
  have h20 : Residue 660001 1194649 20 1062935 := h10.sq (t:=834529) rfl
  have h41 : Residue 660001 1194649 41 648094 := h20.bit (t:=624191262219) rfl
  have h83 : Residue 660001 1194649 83 534191 := h41.bit (t:=232049304605) rfl
  have h166 : Residue 660001 1194649 166 191096 := h83.sq (t:=238865) rfl
  have h333 : Residue 660001 1194649 333 133544 := h166.bit (t:=20174717528) rfl
  have h666 : Residue 660001 1194649 666 279664 := h333.sq (t:=14928) rfl
  have h1332 : Residue 660001 1194649 1332 672164 := h666.sq (t:=65468) rfl
  have h2664 : Residue 660001 1194649 2664 137586 := h1332.sq (t:=378190) rfl
  have h5328 : Residue 660001 1194649 5328 693991 := h2664.sq (t:=15845) rfl
  have h10656 : Residue 660001 1194649 10656 763731 := h5328.sq (t:=403150) rfl
  have h21313 : Residue 660001 1194649 21313 594870 := h10656.bit (t:=322244198859) rfl
  have h42627 : Residue 660001 1194649 42627 145268 := h21313.bit (t:=195500739568) rfl
  have h85254 : Residue 660001 1194649 85254 511888 := h42627.sq (t:=17664) rfl
  have h170508 : Residue 660001 1194649 170508 986129 := h85254.sq (t:=219335) rfl
  have f7 : Tests 660001 1194649 1193556 7 := Tests.leaf prime_7.arith (t:=170508) rfl
    (h170508.miss (by decide) (by decide) (by decide))
  have h11 : Residue 660001 1194649 11 989210 := h5.bit (t:=1444633814) rfl
  have h22 : Residue 660001 1194649 22 622849 := h11.sq (t:=819099) rfl
  have h44 : Residue 660001 1194649 44 117733 := h22.sq (t:=324732) rfl
  have h89 : Residue 660001 1194649 89 716993 := h44.bit (t:=7657741304) rfl
  have h179 : Residue 660001 1194649 179 290518 := h89.bit (t:=284010306819) rfl
  have h358 : Residue 660001 1194649 358 1145772 := h179.sq (t:=70648) rfl
  have h717 : Residue 660001 1194649 717 928519 := h358.bit (t:=725271612785) rfl
  have h1434 : Residue 660001 1194649 1434 410935 := h717.sq (t:=721674) rfl
  have h2869 : Residue 660001 1194649 2869 119821 := h1434.bit (t:=93293316996) rfl
  have h5738 : Residue 660001 1194649 5738 975008 := h2869.sq (t:=12017) rfl
  have h11476 : Residue 660001 1194649 11476 1047612 := h5738.sq (t:=795748) rfl
  have h22953 : Residue 660001 1194649 22953 674024 := h11476.bit (t:=606324613480) rfl
  have h45906 : Residue 660001 1194649 45906 62962 := h22953.sq (t:=380286) rfl
  have h91812 : Residue 660001 1194649 91812 368062 := h45906.sq (t:=3318) rfl
  have f13 : Tests 660001 1194649 1193556 13 := Tests.leaf prime_13.arith (t:=91812) rfl
    (h91812.miss (by decide) (by decide) (by decide))
  have h8 : Residue 660001 1194649 8 936962 := h4.sq (t:=90418) rfl
  have h17 : Residue 660001 1194649 17 991854 := h8.bit (t:=485007243910) rfl
  have h34 : Residue 660001 1194649 34 20200 := h17.sq (t:=823484) rfl
  have h68 : Residue 660001 1194649 68 664691 := h34.sq (t:=341) rfl
  have h136 : Residue 660001 1194649 136 669758 := h68.sq (t:=369827) rfl
  have h273 : Residue 660001 1194649 273 695678 := h136.bit (t:=247822132214) rfl
  have h546 : Residue 660001 1194649 546 39347 := h273.sq (t:=405113) rfl
  have h1092 : Residue 660001 1194649 1092 1115954 := h546.sq (t:=1295) rfl
  have f1093 : Tests 660001 1194649 1193556 1093 := Tests.leaf prime_1093.arith (t:=1092) rfl
    (h1092.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1193556 ((f2.pair (f2.pair f3)).pair (f7.pair (f13.pair f1093)))

theorem inner_788469534649 : Inner 720719999 788469534649 :=
  inner_pin (a:=1092) (b:=660000) (k:=660000) prime_1093 prime_660001 (by decide) rfl rfl
    ord_660001_1194649_1193556 ord_1093_660001_660000 rfl rfl (by decide)

theorem ord_960961_564001_563250 : Order 960961 564001 563250 := by
  have h0 := Residue.one 960961 564001
  have h1 : Residue 960961 564001 1 396960 := h0.bit (t:=1) rfl
  have h2 : Residue 960961 564001 2 438209 := h1.sq (t:=279391) rfl
  have h4 : Residue 960961 564001 4 15208 := h2.sq (t:=340473) rfl
  have h8 : Residue 960961 564001 8 42854 := h4.sq (t:=410) rfl
  have h17 : Residue 960961 564001 17 482660 := h8.bit (t:=3129022016) rfl
  have h34 : Residue 960961 564001 34 62550 := h17.sq (t:=413050) rfl
  have h68 : Residue 960961 564001 68 27563 := h34.sq (t:=6937) rfl
  have h137 : Residue 960961 564001 137 134348 := h68.bit (t:=1294430861) rfl
  have h275 : Residue 960961 564001 275 119487 := h137.bit (t:=30753057457) rfl
  have h550 : Residue 960961 564001 550 21855 := h275.sq (t:=25314) rfl
  have h1100 : Residue 960961 564001 1100 496179 := h550.sq (t:=846) rfl
  have h2200 : Residue 960961 564001 2200 395529 := h1100.sq (t:=436512) rfl
  have h4400 : Residue 960961 564001 4400 28460 := h2200.sq (t:=277381) rfl
  have h8800 : Residue 960961 564001 8800 66164 := h4400.sq (t:=1436) rfl
  have h17601 : Residue 960961 564001 17601 355633 := h8800.bit (t:=7458807423) rfl
  have h35203 : Residue 960961 564001 35203 258097 := h17601.bit (t:=215491426032) rfl
  have h70406 : Residue 960961 564001 70406 467300 := h35203.sq (t:=118109) rfl
  have h140812 : Residue 960961 564001 140812 510822 := h70406.sq (t:=387178) rfl
  have h281625 : Residue 960961 564001 281625 564000 := h140812.bit (t:=444595512324) rfl
  have h563250 : Residue 960961 564001 563250 1 := h281625.sq (t:=563999) rfl
  have f2 : Tests 960961 564001 563250 2 := Tests.leaf primeTwo.arith (t:=281625) rfl
    (h281625.miss (by decide) (by decide) (by decide))
  have h5 : Residue 960961 564001 5 464977 := h2.bit (t:=327181300464) rfl
  have h11 : Residue 960961 564001 11 232448 := h5.bit (t:=368373881921) rfl
  have h22 : Residue 960961 564001 22 212903 := h11.sq (t:=95801) rfl
  have h45 : Residue 960961 564001 45 240621 := h22.bit (t:=77230607428) rfl
  have h91 : Residue 960961 564001 91 258860 := h45.bit (t:=98649058141) rfl
  have h183 : Residue 960961 564001 183 505606 := h91.bit (t:=114170993994) rfl
  have h366 : Residue 960961 564001 366 25979 := h183.sq (t:=453257) rfl
  have h733 : Residue 960961 564001 733 111538 := h366.bit (t:=1149928263) rfl
  have h1466 : Residue 960961 564001 1466 555387 := h733.sq (t:=22057) rfl
  have h2933 : Residue 960961 564001 2933 355382 := h1466.bit (t:=525553954627) rfl
  have h5867 : Residue 960961 564001 5867 332292 := h2933.bit (t:=215187352672) rfl
  have h11734 : Residue 960961 564001 11734 113488 := h5867.sq (t:=195776) rfl
  have h23468 : Residue 960961 564001 23468 563309 := h11734.sq (t:=22835) rfl
  have h46937 : Residue 960961 564001 46937 84402 := h23468.bit (t:=540653810839) rfl
  have h93875 : Residue 960961 564001 93875 66161 := h46937.bit (t:=12137559283) rfl
  have h187750 : Residue 960961 564001 187750 66160 := h93875.sq (t:=7761) rfl
  have f3 : Tests 960961 564001 563250 3 := Tests.leaf primeThree.arith (t:=187750) rfl
    (h187750.miss (by decide) (by decide) (by decide))
  have h3 : Residue 960961 564001 3 216 := h1.bit (t:=268484601384) rfl
  have h6 : Residue 960961 564001 6 46656 := h3.sq (t:=0) rfl
  have h13 : Residue 960961 564001 13 533029 := h6.bit (t:=3708863867) rfl
  have h27 : Residue 960961 564001 27 414709 := h13.bit (t:=484091619492) rfl
  have h55 : Residue 960961 564001 55 371684 := h27.bit (t:=293030488757) rfl
  have h110 : Residue 960961 564001 110 334912 := h55.sq (t:=244944) rfl
  have h220 : Residue 960961 564001 220 348869 := h110.sq (t:=198875) rfl
  have h440 : Residue 960961 564001 440 419365 := h220.sq (t:=215796) rfl
  have h880 : Residue 960961 564001 880 211405 := h440.sq (t:=311820) rfl
  have h1760 : Residue 960961 564001 1760 70784 := h880.sq (t:=79241) rfl
  have h3520 : Residue 960961 564001 3520 353773 := h1760.sq (t:=8883) rfl
  have h7040 : Residue 960961 564001 7040 129623 := h3520.sq (t:=221906) rfl
  have h14081 : Residue 960961 564001 14081 214765 := h7040.bit (t:=28627935204) rfl
  have h28162 : Residue 960961 564001 28162 3445 := h14081.sq (t:=81780) rfl
  have h56325 : Residue 960961 564001 56325 394946 := h28162.bit (t:=20221079) rfl
  have h112650 : Residue 960961 564001 112650 534353 := h56325.sq (t:=276563) rfl
  have f5 : Tests 960961 564001 563250 5 := Tests.leaf five_prime.arith (t:=112650) rfl
    (h112650.miss (by decide) (by decide) (by decide))
  have h23 : Residue 960961 564001 23 117033 := h11.bit (t:=92061387511) rfl
  have h46 : Residue 960961 564001 46 522805 := h23.sq (t:=24284) rfl
  have h93 : Residue 960961 564001 93 80615 := h46.bit (t:=465699051410) rfl
  have h187 : Residue 960961 564001 187 230415 := h93.bit (t:=11072803810) rfl
  have h375 : Residue 960961 564001 375 328186 := h187.bit (t:=90458084039) rfl
  have h750 : Residue 960961 564001 750 471629 := h375.sq (t:=190967) rfl
  have f751 : Tests 960961 564001 563250 751 := Tests.leaf prime_751.arith (t:=750) rfl
    (h750.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h563250 ((f2.pair (f3.pair f5)).pair (f5.pair (f5.pair f751)))

theorem inner_541982964961 : Inner 720719999 541982964961 :=
  inner_pin (a:=750) (b:=960960) (k:=960960) prime_751 prime_960961 (by decide) rfl rfl
    ord_960961_564001_563250 ord_751_960961_960960 rfl rfl (by decide)

theorem ord_2184001_109561_109230 : Order 2184001 109561 109230 := by
  have h0 := Residue.one 2184001 109561
  have h1 : Residue 2184001 109561 1 102342 := h0.bit (t:=19) rfl
  have h3 : Residue 2184001 109561 3 96463 := h1.bit (t:=208787572541) rfl
  have h6 : Residue 2184001 109561 6 94639 := h3.sq (t:=84930) rfl
  have h13 : Residue 2184001 109561 13 51885 := h6.bit (t:=178540657876) rfl
  have h26 : Residue 2184001 109561 26 29894 := h13.sq (t:=24571) rfl
  have h53 : Residue 2184001 109561 53 38606 := h26.bit (t:=17814141830) rfl
  have h106 : Residue 2184001 109561 106 64953 := h53.sq (t:=13603) rfl
  have h213 : Residue 2184001 109561 213 35907 := h106.bit (t:=84099860382) rfl
  have h426 : Residue 2184001 109561 426 108362 := h213.sq (t:=11767) rfl
  have h853 : Residue 2184001 109561 853 14545 := h426.bit (t:=234072756459) rfl
  have h1706 : Residue 2184001 109561 1706 104295 := h853.sq (t:=1930) rfl
  have h3413 : Residue 2184001 109561 3413 107343 := h1706.bit (t:=216832222962) rfl
  have h6826 : Residue 2184001 109561 6826 98840 := h3413.sq (t:=105169) rfl
  have h13653 : Residue 2184001 109561 13653 99075 := h6826.bit (t:=194743207525) rfl
  have h27307 : Residue 2184001 109561 27307 48516 := h13653.bit (t:=195670343469) rfl
  have h54615 : Residue 2184001 109561 54615 109560 := h27307.bit (t:=46920952536) rfl
  have h109230 : Residue 2184001 109561 109230 1 := h54615.sq (t:=109559) rfl
  have f2 : Tests 2184001 109561 109230 2 := Tests.leaf primeTwo.arith (t:=54615) rfl
    (h54615.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2184001 109561 2 72486 := h1.sq (t:=95598) rfl
  have h4 : Residue 2184001 109561 4 3319 := h2.sq (t:=47957) rfl
  have h8 : Residue 2184001 109561 8 59661 := h4.sq (t:=100) rfl
  have h17 : Residue 2184001 109561 17 85984 := h8.bit (t:=70954166417) rfl
  have h35 : Residue 2184001 109561 35 53079 := h17.bit (t:=147377822257) rfl
  have h71 : Residue 2184001 109561 71 85827 := h35.bit (t:=56161966974) rfl
  have h142 : Residue 2184001 109561 142 49655 := h71.sq (t:=67234) rfl
  have h284 : Residue 2184001 109561 284 58281 := h142.sq (t:=22504) rfl
  have h568 : Residue 2184001 109561 568 64839 := h284.sq (t:=31002) rfl
  have h1137 : Residue 2184001 109561 1137 23688 := h568.bit (t:=83804909553) rfl
  have h2275 : Residue 2184001 109561 2275 106162 := h1137.bit (t:=11185454462) rfl
  have h4551 : Residue 2184001 109561 4551 95865 := h2275.bit (t:=224664797539) rfl
  have h9102 : Residue 2184001 109561 9102 11984 := h4551.sq (t:=83881) rfl
  have h18205 : Residue 2184001 109561 18205 20885 := h9102.bit (t:=2862862211) rfl
  have h36410 : Residue 2184001 109561 36410 20884 := h18205.sq (t:=3981) rfl
  have f3 : Tests 2184001 109561 109230 3 := Tests.leaf primeThree.arith (t:=36410) rfl
    (h36410.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2184001 109561 5 33998 := h2.bit (t:=104738202118) rfl
  have h10 : Residue 2184001 109561 10 105015 := h5.sq (t:=10549) rfl
  have h21 : Residue 2184001 109561 21 84052 := h10.bit (t:=219836357093) rfl
  have h42 : Residue 2184001 109561 42 26302 := h21.sq (t:=64482) rfl
  have h85 : Residue 2184001 109561 85 73313 := h42.bit (t:=13790321531) rfl
  have h170 : Residue 2184001 109561 170 61992 := h85.sq (t:=49057) rfl
  have h341 : Residue 2184001 109561 341 92928 := h170.bit (t:=76606944576) rfl
  have h682 : Residue 2184001 109561 682 15164 := h341.sq (t:=78820) rfl
  have h1365 : Residue 2184001 109561 1365 6831 := h682.bit (t:=4583786665) rfl
  have h2730 : Residue 2184001 109561 2730 99136 := h1365.sq (t:=425) rfl
  have h5461 : Residue 2184001 109561 5461 12637 := h2730.bit (t:=195911364219) rfl
  have h10923 : Residue 2184001 109561 10923 9449 := h5461.bit (t:=3183353120) rfl
  have h21846 : Residue 2184001 109561 21846 100947 := h10923.sq (t:=814) rfl
  have f5 : Tests 2184001 109561 109230 5 := Tests.leaf five_prime.arith (t:=21846) rfl
    (h21846.miss (by decide) (by decide) (by decide))
  have h9 : Residue 2184001 109561 9 101093 := h4.bit (t:=219589388) rfl
  have h19 : Residue 2184001 109561 19 39617 := h9.bit (t:=203722508312) rfl
  have h38 : Residue 2184001 109561 38 45364 := h19.sq (t:=14325) rfl
  have h77 : Residue 2184001 109561 77 57596 := h38.bit (t:=41022254900) rfl
  have h155 : Residue 2184001 109561 155 22760 := h77.bit (t:=66127406696) rfl
  have h310 : Residue 2184001 109561 310 13192 := h155.sq (t:=4728) rfl
  have h620 : Residue 2184001 109561 620 45996 := h310.sq (t:=1588) rfl
  have h1241 : Residue 2184001 109561 1241 386 := h620.bit (t:=42173240830) rfl
  have h2482 : Residue 2184001 109561 2482 39435 := h1241.sq (t:=1) rfl
  have h4965 : Residue 2184001 109561 4965 36656 := h2482.bit (t:=30999917329) rfl
  have h9930 : Residue 2184001 109561 9930 6232 := h4965.sq (t:=12264) rfl
  have f11 : Tests 2184001 109561 109230 11 := Tests.leaf prime_11.arith (t:=9930) rfl
    (h9930.miss (by decide) (by decide) (by decide))
  have h20 : Residue 2184001 109561 20 68648 := h10.sq (t:=100657) rfl
  have h41 : Residue 2184001 109561 41 81192 := h20.bit (t:=93940447192) rfl
  have h82 : Residue 2184001 109561 82 74616 := h41.sq (t:=60168) rfl
  have h165 : Residue 2184001 109561 165 68185 := h82.bit (t:=110984102111) rfl
  have h330 : Residue 2184001 109561 330 82751 := h165.sq (t:=42434) rfl
  have f331 : Tests 2184001 109561 109230 331 := Tests.leaf prime_331.arith (t:=330) rfl
    (h330.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h109230 ((f2.pair f3).pair (f5.pair (f11.pair f331)))

theorem inner_239281333561 : Inner 720719999 239281333561 :=
  inner_pin (a:=330) (b:=2184000) (k:=2184000) prime_331 prime_2184001 (by decide) rfl rfl
    ord_2184001_109561_109230 ord_331_2184001_2184000 rfl rfl (by decide)

theorem ord_4620001_24649_24492 : Order 4620001 24649 24492 := by
  have h0 := Residue.one 4620001 24649
  have h1 : Residue 4620001 24649 1 10638 := h0.bit (t:=187) rfl
  have h2 : Residue 4620001 24649 2 3485 := h1.sq (t:=4591) rfl
  have h5 : Residue 4620001 24649 5 14978 := h2.bit (t:=2276398703) rfl
  have h11 : Residue 4620001 24649 11 18267 := h5.bit (t:=42048491233) rfl
  have h23 : Residue 4620001 24649 23 2957 := h11.bit (t:=62542785868) rfl
  have h47 : Residue 4620001 24649 47 21726 := h23.bit (t:=1638873427) rfl
  have h95 : Residue 4620001 24649 95 13135 := h47.bit (t:=88471280909) rfl
  have h191 : Residue 4620001 24649 191 10223 := h95.bit (t:=32337237698) rfl
  have h382 : Residue 4620001 24649 382 22618 := h191.sq (t:=4239) rfl
  have h765 : Residue 4620001 24649 765 2166 := h382.bit (t:=95885108542) rfl
  have h1530 : Residue 4620001 24649 1530 8246 := h765.sq (t:=190) rfl
  have h3061 : Residue 4620001 24649 3061 20651 := h1530.bit (t:=12744694385) rfl
  have h6123 : Residue 4620001 24649 6123 11018 := h3061.bit (t:=79932783767) rfl
  have h12246 : Residue 4620001 24649 12246 24648 := h6123.sq (t:=4924) rfl
  have h24492 : Residue 4620001 24649 24492 1 := h12246.sq (t:=24647) rfl
  have f2 : Tests 4620001 24649 24492 2 := Tests.leaf primeTwo.arith (t:=12246) rfl
    (h12246.miss (by decide) (by decide) (by decide))
  have h3 : Residue 4620001 24649 3 1334 := h1.bit (t:=21211077790) rfl
  have h7 : Residue 4620001 24649 7 16397 := h3.bit (t:=333544991) rfl
  have h15 : Residue 4620001 24649 15 417 := h7.bit (t:=50393156008) rfl
  have h31 : Residue 4620001 24649 31 22328 := h15.bit (t:=32592289) rfl
  have h63 : Residue 4620001 24649 63 19343 := h31.bit (t:=93442061609) rfl
  have h127 : Residue 4620001 24649 127 15096 := h63.bit (t:=70127834497) rfl
  have h255 : Residue 4620001 24649 255 6843 := h127.bit (t:=42713635677) rfl
  have h510 : Residue 4620001 24649 510 18198 := h255.sq (t:=1899) rfl
  have h1020 : Residue 4620001 24649 1020 7889 := h510.sq (t:=13435) rfl
  have h2041 : Residue 4620001 24649 2041 11910 := h1020.bit (t:=11665051939) rfl
  have h4082 : Residue 4620001 24649 4082 17754 := h2041.sq (t:=5754) rfl
  have h8164 : Residue 4620001 24649 8164 17753 := h4082.sq (t:=12787) rfl
  have f3 : Tests 4620001 24649 24492 3 := Tests.leaf primeThree.arith (t:=8164) rfl
    (h8164.miss (by decide) (by decide) (by decide))
  have h14 : Residue 4620001 24649 14 14966 := h7.sq (t:=10907) rfl
  have h29 : Residue 4620001 24649 29 4625 := h14.bit (t:=41981141819) rfl
  have h58 : Residue 4620001 24649 58 19942 := h29.sq (t:=867) rfl
  have h117 : Residue 4620001 24649 117 11119 := h58.bit (t:=74538421005) rfl
  have h235 : Residue 4620001 24649 235 17308 := h117.bit (t:=23172571197) rfl
  have h471 : Residue 4620001 24649 471 18761 := h235.bit (t:=56148290447) rfl
  have h942 : Residue 4620001 24649 942 12050 := h471.sq (t:=14279) rfl
  have h1884 : Residue 4620001 24649 1884 19890 := h942.sq (t:=5890) rfl
  have f13 : Tests 4620001 24649 24492 13 := Tests.leaf prime_13.arith (t:=1884) rfl
    (h1884.miss (by decide) (by decide) (by decide))
  have h4 : Residue 4620001 24649 4 17917 := h2.sq (t:=492) rfl
  have h9 : Residue 4620001 24649 9 7163 := h4.bit (t:=60169077374) rfl
  have h19 : Residue 4620001 24649 19 2742 := h9.bit (t:=9616846123) rfl
  have h39 : Residue 4620001 24649 39 3639 := h19.bit (t:=1409216325) rfl
  have h78 : Residue 4620001 24649 78 5808 := h39.sq (t:=537) rfl
  have h156 : Residue 4620001 24649 156 13032 := h78.sq (t:=1368) rfl
  have f157 : Tests 4620001 24649 24492 157 := Tests.leaf prime_157.arith (t:=156) rfl
    (h156.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h24492 ((f2.pair f2).pair (f3.pair (f13.pair f157)))

theorem inner_113878404649 : Inner 720719999 113878404649 :=
  inner_pin (a:=156) (b:=4620000) (k:=4620000) prime_157 prime_4620001 (by decide) rfl rfl
    ord_4620001_24649_24492 ord_157_4620001_4620000 rfl rfl (by decide)

theorem ord_6435001_12769_12656 : Order 6435001 12769 12656 := by
  have h0 := Residue.one 6435001 12769
  have h1 : Residue 6435001 12769 1 12194 := h0.bit (t:=503) rfl
  have h3 : Residue 6435001 12769 3 8266 := h1.bit (t:=74934896730) rfl
  have h6 : Residue 6435001 12769 6 12606 := h3.sq (t:=5350) rfl
  have h12 : Residue 6435001 12769 12 1031 := h6.sq (t:=12445) rfl
  have h24 : Residue 6435001 12769 24 3134 := h12.sq (t:=83) rfl
  have h49 : Residue 6435001 12769 49 1848 := h24.bit (t:=4949823532) rfl
  have h98 : Residue 6435001 12769 98 5781 := h49.sq (t:=267) rfl
  have h197 : Residue 6435001 12769 197 11902 := h98.bit (t:=16842155411) rfl
  have h395 : Residue 6435001 12769 395 9475 := h197.bit (t:=71389053441) rfl
  have h791 : Residue 6435001 12769 791 9314 := h395.bit (t:=45242872319) rfl
  have h1582 : Residue 6435001 12769 1582 10779 := h791.sq (t:=6793) rfl
  have h3164 : Residue 6435001 12769 3164 1710 := h1582.sq (t:=9099) rfl
  have h6328 : Residue 6435001 12769 6328 12768 := h3164.sq (t:=228) rfl
  have h12656 : Residue 6435001 12769 12656 1 := h6328.sq (t:=12767) rfl
  have f2 : Tests 6435001 12769 12656 2 := Tests.leaf primeTwo.arith (t:=6328) rfl
    (h6328.miss (by decide) (by decide) (by decide))
  have h7 : Residue 6435001 12769 7 4342 := h3.bit (t:=34433608206) rfl
  have h14 : Residue 6435001 12769 14 5920 := h7.sq (t:=1476) rfl
  have h28 : Residue 6435001 12769 28 8264 := h14.sq (t:=2744) rfl
  have h56 : Residue 6435001 12769 56 5084 := h28.sq (t:=5348) rfl
  have h113 : Residue 6435001 12769 113 11742 := h56.bit (t:=13025752306) rfl
  have h226 : Residue 6435001 12769 226 7671 := h113.sq (t:=10797) rfl
  have h452 : Residue 6435001 12769 452 4689 := h226.sq (t:=4608) rfl
  have h904 : Residue 6435001 12769 904 11272 := h452.sq (t:=1721) rfl
  have h1808 : Residue 6435001 12769 1808 6434 := h904.sq (t:=9950) rfl
  have f7 : Tests 6435001 12769 12656 7 := Tests.leaf prime_7.arith (t:=1808) rfl
    (h1808.miss (by decide) (by decide) (by decide))
  have h112 : Residue 6435001 12769 112 2600 := h56.sq (t:=2024) rfl
  have f113 : Tests 6435001 12769 12656 113 := Tests.leaf prime_113.arith (t:=112) rfl
    (h112.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h12656 ((f2.pair (f2.pair f2)).pair (f2.pair (f7.pair f113)))

theorem inner_82168527769 : Inner 720719999 82168527769 :=
  inner_pin (a:=112) (b:=6435000) (k:=6435000) prime_113 prime_6435001 (by decide) rfl rfl
    ord_6435001_12769_12656 ord_113_6435001_6435000 rfl rfl (by decide)

theorem ord_9240001_6241_6162 : Order 9240001 6241 6162 := by
  have h0 := Residue.one 9240001 6241
  have h1 : Residue 9240001 6241 1 3321 := h0.bit (t:=1480) rfl
  have h3 : Residue 9240001 6241 3 2239 := h1.bit (t:=16328849522) rfl
  have h6 : Residue 9240001 6241 6 1598 := h3.sq (t:=803) rfl
  have h12 : Residue 9240001 6241 12 1035 := h6.sq (t:=409) rfl
  have h24 : Residue 9240001 6241 24 4014 := h12.sq (t:=171) rfl
  have h48 : Residue 9240001 6241 48 4175 := h24.sq (t:=2581) rfl
  have h96 : Residue 9240001 6241 96 5753 := h48.sq (t:=2792) rfl
  have h192 : Residue 9240001 6241 192 986 := h96.sq (t:=5303) rfl
  have h385 : Residue 9240001 6241 385 145 := h192.bit (t:=1439367411) rfl
  have h770 : Residue 9240001 6241 770 2302 := h385.sq (t:=3) rfl
  have h1540 : Residue 9240001 6241 1540 595 := h770.sq (t:=849) rfl
  have h3081 : Residue 9240001 6241 3081 6240 := h1540.bit (t:=524145385) rfl
  have h6162 : Residue 9240001 6241 6162 1 := h3081.sq (t:=6239) rfl
  have f2 : Tests 9240001 6241 6162 2 := Tests.leaf primeTwo.arith (t:=3081) rfl
    (h3081.miss (by decide) (by decide) (by decide))
  have h2 : Residue 9240001 6241 2 1194 := h1.sq (t:=1767) rfl
  have h4 : Residue 9240001 6241 4 2688 := h2.sq (t:=228) rfl
  have h8 : Residue 9240001 6241 8 4507 := h4.sq (t:=1157) rfl
  have h16 : Residue 9240001 6241 16 4835 := h8.sq (t:=3254) rfl
  have h32 : Residue 9240001 6241 32 4680 := h16.sq (t:=3745) rfl
  have h64 : Residue 9240001 6241 64 2731 := h32.sq (t:=3509) rfl
  have h128 : Residue 9240001 6241 128 366 := h64.sq (t:=1195) rfl
  have h256 : Residue 9240001 6241 256 2895 := h128.sq (t:=21) rfl
  have h513 : Residue 9240001 6241 513 3142 := h256.bit (t:=12408376763) rfl
  have h1027 : Residue 9240001 6241 1027 4527 := h513.bit (t:=14616055957) rfl
  have h2054 : Residue 9240001 6241 2054 4526 := h1027.sq (t:=3283) rfl
  have f3 : Tests 9240001 6241 6162 3 := Tests.leaf primeThree.arith (t:=2054) rfl
    (h2054.miss (by decide) (by decide) (by decide))
  have h7 : Residue 9240001 6241 7 2108 := h3.bit (t:=7422086693) rfl
  have h14 : Residue 9240001 6241 14 72 := h7.sq (t:=712) rfl
  have h29 : Residue 9240001 6241 29 3386 := h14.bit (t:=7675078) rfl
  have h59 : Residue 9240001 6241 59 2891 := h29.bit (t:=16974294905) rfl
  have h118 : Residue 9240001 6241 118 1182 := h59.sq (t:=1339) rfl
  have h237 : Residue 9240001 6241 237 2318 := h118.bit (t:=2068486966) rfl
  have h474 : Residue 9240001 6241 474 5864 := h237.sq (t:=860) rfl
  have f13 : Tests 9240001 6241 6162 13 := Tests.leaf prime_13.arith (t:=474) rfl
    (h474.miss (by decide) (by decide) (by decide))
  have h9 : Residue 9240001 6241 9 1829 := h4.bit (t:=10697353915) rfl
  have h19 : Residue 9240001 6241 19 3671 := h9.bit (t:=4952736770) rfl
  have h39 : Residue 9240001 6241 39 4660 := h19.bit (t:=19952007741) rfl
  have h78 : Residue 9240001 6241 78 3161 := h39.sq (t:=3479) rfl
  have f79 : Tests 9240001 6241 6162 79 := Tests.leaf prime_79.arith (t:=78) rfl
    (h78.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h6162 ((f2.pair f3).pair (f13.pair f79))

theorem inner_57666846241 : Inner 720719999 57666846241 :=
  inner_pin (a:=78) (b:=9240000) (k:=9240000) prime_79 prime_9240001 (by decide) rfl rfl
    ord_9240001_6241_6162 ord_79_9240001_9240000 rfl rfl (by decide)

theorem ord_10296001_5041_4970 : Order 10296001 5041 4970 := by
  have h0 := Residue.one 10296001 5041
  have h1 : Residue 10296001 5041 1 2279 := h0.bit (t:=2042) rfl
  have h2 : Residue 10296001 5041 2 1611 := h1.sq (t:=1030) rfl
  have h4 : Residue 10296001 5041 4 4247 := h2.sq (t:=514) rfl
  have h9 : Residue 10296001 5041 9 3029 := h4.bit (t:=36839726780) rfl
  have h19 : Residue 10296001 5041 19 4600 := h9.bit (t:=18739173201) rfl
  have h38 : Residue 10296001 5041 38 2923 := h19.sq (t:=4197) rfl
  have h77 : Residue 10296001 5041 77 582 := h38.bit (t:=17450565667) rfl
  have h155 : Residue 10296001 5041 155 3502 := h77.bit (t:=691827542) rfl
  have h310 : Residue 10296001 5041 310 4292 := h155.sq (t:=2432) rfl
  have h621 : Residue 10296001 5041 621 2695 := h310.bit (t:=37624549209) rfl
  have h1242 : Residue 10296001 5041 1242 3985 := h621.sq (t:=1440) rfl
  have h2485 : Residue 10296001 5041 2485 5040 := h1242.bit (t:=32434598785) rfl
  have h4970 : Residue 10296001 5041 4970 1 := h2485.sq (t:=5039) rfl
  have f2 : Tests 10296001 5041 4970 2 := Tests.leaf primeTwo.arith (t:=2485) rfl
    (h2485.miss (by decide) (by decide) (by decide))
  have h3 : Residue 10296001 5041 3 1621 := h1.bit (t:=10608171420) rfl
  have h7 : Residue 10296001 5041 7 3422 := h3.bit (t:=5366830859) rfl
  have h15 : Residue 10296001 5041 15 591 := h7.bit (t:=23917285573) rfl
  have h31 : Residue 10296001 5041 31 2212 := h15.bit (t:=713389709) rfl
  have h62 : Residue 10296001 5041 62 3174 := h31.sq (t:=970) rfl
  have h124 : Residue 10296001 5041 124 2358 := h62.sq (t:=1998) rfl
  have h248 : Residue 10296001 5041 248 4982 := h124.sq (t:=1102) rfl
  have h497 : Residue 10296001 5041 497 3706 := h248.bit (t:=50694322698) rfl
  have h994 : Residue 10296001 5041 994 2752 := h497.sq (t:=2724) rfl
  have f5 : Tests 10296001 5041 4970 5 := Tests.leaf five_prime.arith (t:=994) rfl
    (h994.miss (by decide) (by decide) (by decide))
  have h5 : Residue 10296001 5041 5 193 := h2.bit (t:=5300818808) rfl
  have h11 : Residue 10296001 5041 11 31 := h5.bit (t:=76079298) rfl
  have h22 : Residue 10296001 5041 22 961 := h11.sq (t:=0) rfl
  have h44 : Residue 10296001 5041 44 1018 := h22.sq (t:=183) rfl
  have h88 : Residue 10296001 5041 88 2919 := h44.sq (t:=205) rfl
  have h177 : Residue 10296001 5041 177 3075 := h88.bit (t:=17402837646) rfl
  have h355 : Residue 10296001 5041 355 1755 := h177.bit (t:=19312661070) rfl
  have h710 : Residue 10296001 5041 710 5015 := h355.sq (t:=610) rfl
  have f7 : Tests 10296001 5041 4970 7 := Tests.leaf prime_7.arith (t:=710) rfl
    (h710.miss (by decide) (by decide) (by decide))
  have h8 : Residue 10296001 5041 8 311 := h4.sq (t:=3578) rfl
  have h17 : Residue 10296001 5041 17 4393 := h8.bit (t:=197548008) rfl
  have h35 : Residue 10296001 5041 35 2981 := h17.bit (t:=39416157548) rfl
  have h70 : Residue 10296001 5041 70 4119 := h35.sq (t:=1762) rfl
  have f71 : Tests 10296001 5041 4970 71 := Tests.leaf prime_71.arith (t:=70) rfl
    (h70.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h4970 ((f2.pair f5).pair (f7.pair f71))

theorem inner_51902141041 : Inner 720719999 51902141041 :=
  inner_pin (a:=70) (b:=10296000) (k:=10296000) prime_71 prime_10296001 (by decide) rfl rfl
    ord_10296001_5041_4970 ord_71_10296001_10296000 rfl rfl (by decide)

end Spectrum.Records
