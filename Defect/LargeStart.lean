module

public import Defect.Match

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace Spectrum.Records.Large
open Arithmetic (Order Tests Residue certifyOrder)
def key : Nat → Nat
  | 0 => 41785680907657
  | 1 => 72660178288751
  | 2 => 129893236236761
  | 3 => 157454388440101
  | 4 => 181686385946861
  | 5 => 206209158014521
  | 6 => 324852671545001
  | 7 => 476112242761093
  | 8 => 693507978684271
  | 9 => 1578823781808331
  | 10 => 3351072250680157
  | 11 => 4679243879310113
  | 12 => 6744831859920079
  | 13 => 7526542198032071
  | 14 => 519437319841440001
  | _ => 0

def Allowed := Image 15 key

theorem node_28800_1_25025 : Node 720719999 26847 Allowed 28800 1 25025 :=
  prune (by decide) (by decide)
theorem node_28800_5_5005 : Node 720719999 26847 Allowed 28800 5 5005 :=
  prune (by decide) (by decide)
theorem node_28800_25_1001 : Node 720719999 26847 Allowed 28800 25 1001 :=
  prune (by decide) (by decide)
theorem node_40320_125_143 : Node 720719999 26847 Allowed 40320 125 143 :=
  prune (by decide) (by decide)
theorem node_63360_875_13 : Node 720719999 26847 Allowed 63360 875 13 :=
  prune (by decide) (by decide)
theorem node_74880_9625_1 : Node 720719999 26847 Allowed 74880 9625 1 :=
  prune (by decide) (by decide)
theorem ord_3_401_400 : Order 3 401 400 := by
  have h0 := Residue.one 3 401
  have h1 : Residue 3 401 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 401 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 401 6 328 := h3.sq (t:=1) rfl
  have h12 : Residue 3 401 12 116 := h6.sq (t:=268) rfl
  have h25 : Residue 3 401 25 268 := h12.bit (t:=100) rfl
  have h50 : Residue 3 401 50 45 := h25.sq (t:=179) rfl
  have h100 : Residue 3 401 100 20 := h50.sq (t:=5) rfl
  have h200 : Residue 3 401 200 400 := h100.sq (t:=0) rfl
  have h400 : Residue 3 401 400 1 := h200.sq (t:=399) rfl
  have f2 : Tests 3 401 400 2 := Tests.leaf primeTwo.arith (t:=200) rfl
    (h200.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 401 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 401 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 401 10 102 := h5.sq (t:=147) rfl
  have h20 : Residue 3 401 20 379 := h10.sq (t:=25) rfl
  have h40 : Residue 3 401 40 83 := h20.sq (t:=358) rfl
  have h80 : Residue 3 401 80 72 := h40.sq (t:=17) rfl
  have f5 : Tests 3 401 400 5 := Tests.leaf five_prime.arith (t:=80) rfl
    (h80.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h400 ((f2.pair (f2.pair f2)).pair (f2.pair (f5.pair f5)))

theorem prime_401 : Prime 401 := lucas (a:=3) (k:=400) (by decide) rfl ord_3_401_400

theorem ord_2_10427_10426 : Order 2 10427 10426 := by
  have h0 := Residue.one 2 10427
  have h1 : Residue 2 10427 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 10427 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 10427 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 10427 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 10427 20 5876 := h10.sq (t:=100) rfl
  have h40 : Residue 2 10427 40 3579 := h20.sq (t:=3311) rfl
  have h81 : Residue 2 10427 81 9770 := h40.bit (t:=2456) rfl
  have h162 : Residue 2 10427 162 4142 := h81.sq (t:=9154) rfl
  have h325 : Residue 2 10427 325 7498 := h162.bit (t:=3290) rfl
  have h651 : Residue 2 10427 651 5667 := h325.bit (t:=10783) rfl
  have h1303 : Residue 2 10427 1303 9885 := h651.bit (t:=6159) rfl
  have h2606 : Residue 2 10427 2606 1808 := h1303.sq (t:=9371) rfl
  have h5213 : Residue 2 10427 5213 10426 := h2606.bit (t:=626) rfl
  have h10426 : Residue 2 10427 10426 1 := h5213.sq (t:=10425) rfl
  have f2 : Tests 2 10427 10426 2 := Tests.leaf primeTwo.arith (t:=5213) rfl
    (h5213.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 10427 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 10427 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 10427 12 4096 := h6.sq (t:=0) rfl
  have h25 : Residue 2 10427 25 346 := h12.bit (t:=3218) rfl
  have h50 : Residue 2 10427 50 5019 := h25.sq (t:=11) rfl
  have h100 : Residue 2 10427 100 9156 := h50.sq (t:=2415) rfl
  have h200 : Residue 2 10427 200 9683 := h100.sq (t:=8039) rfl
  have h401 : Residue 2 10427 401 1810 := h200.bit (t:=17984) rfl
  have h802 : Residue 2 10427 802 2022 := h401.sq (t:=314) rfl
  have f13 : Tests 2 10427 10426 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=802) rfl
    (h802.miss (by decide) (by decide) (by decide))
  have h13 : Residue 2 10427 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 10427 26 692 := h13.sq (t:=6436) rfl
  have f401 : Tests 2 10427 10426 401 := Tests.leaf prime_401.arith (t:=26) rfl
    (h26.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h10426 (f2.pair (f13.pair f401))

theorem prime_10427 : Prime 10427 := lucas (a:=2) (k:=10426) (by decide) rfl ord_2_10427_10426

theorem ord_3_62563_62562 : Order 3 62563 62562 := by
  have h0 := Residue.one 3 62563
  have h1 : Residue 3 62563 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 62563 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 62563 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 62563 15 21980 := h7.bit (t:=229) rfl
  have h30 : Residue 3 62563 30 8914 := h15.sq (t:=7722) rfl
  have h61 : Residue 3 62563 61 13158 := h30.bit (t:=3810) rfl
  have h122 : Residue 3 62563 122 21143 := h61.sq (t:=2767) rfl
  have h244 : Residue 3 62563 244 13814 := h122.sq (t:=7145) rfl
  have h488 : Residue 3 62563 488 9446 := h244.sq (t:=3050) rfl
  have h977 : Residue 3 62563 977 36234 := h488.bit (t:=4278) rfl
  have h1955 : Residue 3 62563 1955 54603 := h977.bit (t:=62955) rfl
  have h3910 : Residue 3 62563 3910 47844 := h1955.sq (t:=47655) rfl
  have h7820 : Residue 3 62563 7820 55855 := h3910.sq (t:=36587) rfl
  have h15640 : Residue 3 62563 15640 14467 := h7820.sq (t:=49866) rfl
  have h31281 : Residue 3 62563 31281 62562 := h15640.bit (t:=10035) rfl
  have h62562 : Residue 3 62563 62562 1 := h31281.sq (t:=62561) rfl
  have f2 : Tests 3 62563 62562 2 := Tests.leaf primeTwo.arith (t:=31281) rfl
    (h31281.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 62563 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 62563 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 62563 10 59049 := h5.sq (t:=0) rfl
  have h20 : Residue 3 62563 20 23285 := h10.sq (t:=55732) rfl
  have h40 : Residue 3 62563 40 20267 := h20.sq (t:=8666) rfl
  have h81 : Residue 3 62563 81 13019 := h40.bit (t:=19696) rfl
  have h162 : Residue 3 62563 162 11194 := h81.sq (t:=2709) rfl
  have h325 : Residue 3 62563 325 38404 := h162.bit (t:=6008) rfl
  have h651 : Residue 3 62563 651 21162 := h325.bit (t:=70722) rfl
  have h1303 : Residue 3 62563 1303 12870 := h651.bit (t:=21474) rfl
  have h2606 : Residue 3 62563 2606 32639 := h1303.sq (t:=2647) rfl
  have h5213 : Residue 3 62563 5213 7234 := h2606.bit (t:=51083) rfl
  have h10427 : Residue 3 62563 10427 21701 := h5213.bit (t:=2509) rfl
  have h20854 : Residue 3 62563 20854 21700 := h10427.sq (t:=7527) rfl
  have f3 : Tests 3 62563 62562 3 := Tests.leaf primeThree.arith (t:=20854) rfl
    (h20854.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 62563 6 729 := h3.sq (t:=0) rfl
  have f10427 : Tests 3 62563 62562 10427 := Tests.leaf prime_10427.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h62562 (f2.pair (f3.pair f10427))

theorem prime_62563 : Prime 62563 := lucas (a:=3) (k:=62562) (by decide) rfl ord_3_62563_62562

theorem test_5760_62563 : Case 720719999 Allowed 62563 5760 2 := by
  exact composite_q (nonprime (a:=41) (b:=281) (by decide) (by decide) rfl)

theorem node_5760_125125_1 : Node 720719999 26847 Allowed 5760 125125 1 :=
  leaf (split_factor (a:=62563) (b:=2) (major (b:=2) prime_62563 rfl test_5760_62563) (tiny (r:=2) (by decide) (by decide)))
theorem node_5760_9625_13 : Node 720719999 26847 Allowed 5760 9625 13 :=
  fork (r:=13) (m:=1) (a:=5760) (b:=9625) Spectrum.Records.prime_13 node_74880_9625_1 node_5760_125125_1
theorem node_5760_875_143 : Node 720719999 26847 Allowed 5760 875 143 :=
  fork (r:=11) (m:=13) (a:=5760) (b:=875) Spectrum.Records.prime_11 node_63360_875_13 node_5760_9625_13
theorem node_5760_125_1001 : Node 720719999 26847 Allowed 5760 125 1001 :=
  fork (r:=7) (m:=143) (a:=5760) (b:=125) Spectrum.Records.prime_7 node_40320_125_143 node_5760_875_143
theorem node_5760_25_5005 : Node 720719999 26847 Allowed 5760 25 5005 :=
  fork (r:=5) (m:=1001) (a:=5760) (b:=25) five_prime node_28800_25_1001 node_5760_125_1001
theorem node_5760_5_25025 : Node 720719999 26847 Allowed 5760 5 25025 :=
  fork (r:=5) (m:=5005) (a:=5760) (b:=5) five_prime node_28800_5_5005 node_5760_25_5005
theorem node_5760_1_125125 : Node 720719999 26847 Allowed 5760 1 125125 :=
  fork (r:=5) (m:=25025) (a:=5760) (b:=1) five_prime node_28800_1_25025 node_5760_5_25025
theorem node_88704_625_13 : Node 720719999 26847 Allowed 88704 625 13 :=
  prune (by decide) (by decide)
theorem node_104832_6875_1 : Node 720719999 26847 Allowed 104832 6875 1 :=
  prune (by decide) (by decide)
theorem node_8064_89375_1 : Node 720719999 26847 Allowed 8064 89375 1 :=
  leaf (split_factor (a:=4704) (b:=19) (tiny (r:=4704) (by decide) (by decide)) (tiny (r:=19) (by decide) (by decide)))
theorem node_8064_6875_13 : Node 720719999 26847 Allowed 8064 6875 13 :=
  fork (r:=13) (m:=1) (a:=8064) (b:=6875) Spectrum.Records.prime_13 node_104832_6875_1 node_8064_89375_1
theorem node_8064_625_143 : Node 720719999 26847 Allowed 8064 625 143 :=
  fork (r:=11) (m:=13) (a:=8064) (b:=625) Spectrum.Records.prime_11 node_88704_625_13 node_8064_6875_13
theorem node_164736_4375_1 : Node 720719999 26847 Allowed 164736 4375 1 :=
  prune (by decide) (by decide)
theorem node_12672_56875_1 : Node 720719999 26847 Allowed 12672 56875 1 :=
  leaf (split_factor (a:=236) (b:=241) (tiny (r:=236) (by decide) (by decide)) (tiny (r:=241) (by decide) (by decide)))
theorem node_12672_4375_13 : Node 720719999 26847 Allowed 12672 4375 13 :=
  fork (r:=13) (m:=1) (a:=12672) (b:=4375) Spectrum.Records.prime_13 node_164736_4375_1 node_12672_56875_1
theorem node_14976_48125_1 : Node 720719999 26847 Allowed 14976 48125 1 :=
  leaf (split_factor (a:=78) (b:=617) (tiny (r:=78) (by decide) (by decide)) (tiny (r:=617) (by decide) (by decide)))
theorem ord_2_181_180 : Order 2 181 180 := by
  have h0 := Residue.one 2 181
  have h1 : Residue 2 181 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 181 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 181 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 181 11 57 := h5.bit (t:=11) rfl
  have h22 : Residue 2 181 22 172 := h11.sq (t:=17) rfl
  have h45 : Residue 2 181 45 162 := h22.bit (t:=326) rfl
  have h90 : Residue 2 181 90 180 := h45.sq (t:=144) rfl
  have h180 : Residue 2 181 180 1 := h90.sq (t:=179) rfl
  have f2 : Tests 2 181 180 2 := Tests.leaf primeTwo.arith (t:=90) rfl
    (h90.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 181 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 181 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 181 15 7 := h7.bit (t:=181) rfl
  have h30 : Residue 2 181 30 49 := h15.sq (t:=0) rfl
  have h60 : Residue 2 181 60 48 := h30.sq (t:=13) rfl
  have f3 : Tests 2 181 180 3 := Tests.leaf primeThree.arith (t:=60) rfl
    (h60.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 181 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 181 9 150 := h4.bit (t:=2) rfl
  have h18 : Residue 2 181 18 56 := h9.sq (t:=124) rfl
  have h36 : Residue 2 181 36 59 := h18.sq (t:=17) rfl
  have f5 : Tests 2 181 180 5 := Tests.leaf five_prime.arith (t:=36) rfl
    (h36.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h180 ((f2.pair f2).pair (f3.pair (f3.pair f5)))

theorem prime_181 : Prime 181 := lucas (a:=2) (k:=180) (by decide) rfl ord_2_181_180

theorem ord_13_8689_8688 : Order 13 8689 8688 := by
  have h0 := Residue.one 13 8689
  have h1 : Residue 13 8689 1 13 := h0.bit (t:=0) rfl
  have h2 : Residue 13 8689 2 169 := h1.sq (t:=0) rfl
  have h4 : Residue 13 8689 4 2494 := h2.sq (t:=3) rfl
  have h8 : Residue 13 8689 8 7401 := h4.sq (t:=715) rfl
  have h16 : Residue 13 8689 16 8034 := h8.sq (t:=6303) rfl
  have h33 : Residue 13 8689 33 7676 := h16.bit (t:=96568) rfl
  have h67 : Residue 13 8689 67 2582 := h33.bit (t:=88154) rfl
  have h135 : Residue 13 8689 135 3326 := h67.bit (t:=9974) rfl
  have h271 : Residue 13 8689 271 6638 := h135.bit (t:=16550) rfl
  have h543 : Residue 13 8689 543 5936 := h271.bit (t:=65924) rfl
  have h1086 : Residue 13 8689 1086 2201 := h543.sq (t:=4055) rfl
  have h2172 : Residue 13 8689 2172 4628 := h1086.sq (t:=557) rfl
  have h4344 : Residue 13 8689 4344 8688 := h2172.sq (t:=2464) rfl
  have h8688 : Residue 13 8689 8688 1 := h4344.sq (t:=8687) rfl
  have f2 : Tests 13 8689 8688 2 := Tests.leaf primeTwo.arith (t:=4344) rfl
    (h4344.miss (by decide) (by decide) (by decide))
  have h5 : Residue 13 8689 5 6355 := h2.bit (t:=42) rfl
  have h11 : Residue 13 8689 11 2878 := h5.bit (t:=60423) rfl
  have h22 : Residue 13 8689 22 2267 := h11.sq (t:=953) rfl
  have h45 : Residue 13 8689 45 1036 := h22.bit (t:=7689) rfl
  have h90 : Residue 13 8689 90 4549 := h45.sq (t:=123) rfl
  have h181 : Residue 13 8689 181 2773 := h90.bit (t:=30960) rfl
  have h362 : Residue 13 8689 362 8453 := h181.sq (t:=884) rfl
  have h724 : Residue 13 8689 724 3562 := h362.sq (t:=8223) rfl
  have h1448 : Residue 13 8689 1448 1904 := h724.sq (t:=1460) rfl
  have h2896 : Residue 13 8689 2896 1903 := h1448.sq (t:=417) rfl
  have f3 : Tests 13 8689 8688 3 := Tests.leaf primeThree.arith (t:=2896) rfl
    (h2896.miss (by decide) (by decide) (by decide))
  have h3 : Residue 13 8689 3 2197 := h1.bit (t:=0) rfl
  have h6 : Residue 13 8689 6 4414 := h3.sq (t:=555) rfl
  have h12 : Residue 13 8689 12 2658 := h6.sq (t:=2242) rfl
  have h24 : Residue 13 8689 24 807 := h12.sq (t:=813) rfl
  have h48 : Residue 13 8689 48 8263 := h24.sq (t:=74) rfl
  have f181 : Tests 13 8689 8688 181 := Tests.leaf prime_181.arith (t:=48) rfl
    (h48.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h8688 ((f2.pair (f2.pair f2)).pair (f2.pair (f3.pair f181)))

theorem prime_8689 : Prime 8689 := lucas (a:=13) (k:=8688) (by decide) rfl ord_13_8689_8688

theorem ord_2_34757_34756 : Order 2 34757 34756 := by
  have h0 := Residue.one 2 34757
  have h1 : Residue 2 34757 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 34757 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 34757 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 34757 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 34757 16 30779 := h8.sq (t:=1) rfl
  have h33 : Residue 2 34757 33 20098 := h16.bit (t:=54512) rfl
  have h67 : Residue 2 34757 67 2257 := h33.bit (t:=23243) rfl
  have h135 : Residue 2 34757 135 4297 := h67.bit (t:=293) rfl
  have h271 : Residue 2 34757 271 16484 := h135.bit (t:=1062) rfl
  have h543 : Residue 2 34757 543 18817 := h271.bit (t:=15635) rfl
  have h1086 : Residue 2 34757 1086 9930 := h543.sq (t:=10187) rfl
  have h2172 : Residue 2 34757 2172 34048 := h1086.sq (t:=2836) rfl
  have h4344 : Residue 2 34757 4344 16083 := h2172.sq (t:=33353) rfl
  have h8689 : Residue 2 34757 8689 2590 := h4344.bit (t:=14884) rfl
  have h17378 : Residue 2 34757 17378 34756 := h8689.sq (t:=192) rfl
  have h34756 : Residue 2 34757 34756 1 := h17378.sq (t:=34755) rfl
  have f2 : Tests 2 34757 34756 2 := Tests.leaf primeTwo.arith (t:=17378) rfl
    (h17378.miss (by decide) (by decide) (by decide))
  have f8689 : Tests 2 34757 34756 8689 := Tests.leaf prime_8689.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h34756 (f2.pair (f2.pair f8689))

theorem prime_34757 : Prime 34757 := lucas (a:=2) (k:=34756) (by decide) rfl ord_2_34757_34756

theorem test_1152_34757 : Case 720719999 Allowed 34757 1152 18 := by
  exact lower_tail (by decide)

theorem node_1152_625625_1 : Node 720719999 26847 Allowed 1152 625625 1 :=
  leaf (split_factor (a:=34757) (b:=18) (major (b:=18) prime_34757 rfl test_1152_34757) (tiny (r:=18) (by decide) (by decide)))
theorem node_1152_48125_13 : Node 720719999 26847 Allowed 1152 48125 13 :=
  fork (r:=13) (m:=1) (a:=1152) (b:=48125) Spectrum.Records.prime_13 node_14976_48125_1 node_1152_625625_1
theorem node_1152_4375_143 : Node 720719999 26847 Allowed 1152 4375 143 :=
  fork (r:=11) (m:=13) (a:=1152) (b:=4375) Spectrum.Records.prime_11 node_12672_4375_13 node_1152_48125_13
theorem node_1152_625_1001 : Node 720719999 26847 Allowed 1152 625 1001 :=
  fork (r:=7) (m:=143) (a:=1152) (b:=625) Spectrum.Records.prime_7 node_8064_625_143 node_1152_4375_143
theorem node_1152_125_5005 : Node 720719999 26847 Allowed 1152 125 5005 :=
  fork (r:=5) (m:=1001) (a:=1152) (b:=125) five_prime node_5760_125_1001 node_1152_625_1001
theorem node_1152_25_25025 : Node 720719999 26847 Allowed 1152 25 25025 :=
  fork (r:=5) (m:=5005) (a:=1152) (b:=25) five_prime node_5760_25_5005 node_1152_125_5005
theorem node_1152_5_125125 : Node 720719999 26847 Allowed 1152 5 125125 :=
  fork (r:=5) (m:=25025) (a:=1152) (b:=5) five_prime node_5760_5_25025 node_1152_25_25025
theorem node_1152_1_625625 : Node 720719999 26847 Allowed 1152 1 625625 :=
  fork (r:=5) (m:=125125) (a:=1152) (b:=1) five_prime node_5760_1_125125 node_1152_5_125125
theorem node_48000_3_5005 : Node 720719999 26847 Allowed 48000 3 5005 :=
  prune (by decide) (by decide)
theorem node_48000_15_1001 : Node 720719999 26847 Allowed 48000 15 1001 :=
  prune (by decide) (by decide)
theorem node_67200_75_143 : Node 720719999 26847 Allowed 67200 75 143 :=
  prune (by decide) (by decide)
theorem node_105600_525_13 : Node 720719999 26847 Allowed 105600 525 13 :=
  prune (by decide) (by decide)
theorem node_124800_5775_1 : Node 720719999 26847 Allowed 124800 5775 1 :=
  prune (by decide) (by decide)
theorem node_9600_75075_1 : Node 720719999 26847 Allowed 9600 75075 1 :=
  leaf (split_factor (a:=548) (b:=137) (tiny (r:=548) (by decide) (by decide)) (tiny (r:=137) (by decide) (by decide)))
theorem node_9600_5775_13 : Node 720719999 26847 Allowed 9600 5775 13 :=
  fork (r:=13) (m:=1) (a:=9600) (b:=5775) Spectrum.Records.prime_13 node_124800_5775_1 node_9600_75075_1
theorem node_9600_525_143 : Node 720719999 26847 Allowed 9600 525 143 :=
  fork (r:=11) (m:=13) (a:=9600) (b:=525) Spectrum.Records.prime_11 node_105600_525_13 node_9600_5775_13
theorem node_9600_75_1001 : Node 720719999 26847 Allowed 9600 75 1001 :=
  fork (r:=7) (m:=143) (a:=9600) (b:=75) Spectrum.Records.prime_7 node_67200_75_143 node_9600_525_143
theorem node_9600_15_5005 : Node 720719999 26847 Allowed 9600 15 5005 :=
  fork (r:=5) (m:=1001) (a:=9600) (b:=15) five_prime node_48000_15_1001 node_9600_75_1001
theorem node_9600_3_25025 : Node 720719999 26847 Allowed 9600 3 25025 :=
  fork (r:=5) (m:=5005) (a:=9600) (b:=3) five_prime node_48000_3_5005 node_9600_15_5005
theorem node_147840_375_13 : Node 720719999 26847 Allowed 147840 375 13 :=
  prune (by decide) (by decide)
theorem node_174720_4125_1 : Node 720719999 26847 Allowed 174720 4125 1 :=
  prune (by decide) (by decide)
theorem node_13440_53625_1 : Node 720719999 26847 Allowed 13440 53625 1 :=
  leaf (split_factor (a:=2) (b:=26813) (tiny (r:=2) (by decide) (by decide)) (tiny (r:=26813) (by decide) (by decide)))
theorem node_13440_4125_13 : Node 720719999 26847 Allowed 13440 4125 13 :=
  fork (r:=13) (m:=1) (a:=13440) (b:=4125) Spectrum.Records.prime_13 node_174720_4125_1 node_13440_53625_1
theorem node_13440_375_143 : Node 720719999 26847 Allowed 13440 375 143 :=
  fork (r:=11) (m:=13) (a:=13440) (b:=375) Spectrum.Records.prime_11 node_147840_375_13 node_13440_4125_13
theorem node_274560_2625_1 : Node 720719999 26847 Allowed 274560 2625 1 :=
  prune (by decide) (by decide)
theorem node_21120_34125_1 : Node 720719999 26847 Allowed 21120 34125 1 :=
  leaf (split_factor (a:=226) (b:=151) (tiny (r:=226) (by decide) (by decide)) (tiny (r:=151) (by decide) (by decide)))
theorem node_21120_2625_13 : Node 720719999 26847 Allowed 21120 2625 13 :=
  fork (r:=13) (m:=1) (a:=21120) (b:=2625) Spectrum.Records.prime_13 node_274560_2625_1 node_21120_34125_1
theorem node_24960_28875_1 : Node 720719999 26847 Allowed 24960 28875 1 :=
  leaf (split_factor (a:=4) (b:=7219) (tiny (r:=4) (by decide) (by decide)) (tiny (r:=7219) (by decide) (by decide)))
theorem node_1920_375375_1 : Node 720719999 26847 Allowed 1920 375375 1 :=
  leaf (split_factor (a:=464) (b:=809) (tiny (r:=464) (by decide) (by decide)) (tiny (r:=809) (by decide) (by decide)))
theorem node_1920_28875_13 : Node 720719999 26847 Allowed 1920 28875 13 :=
  fork (r:=13) (m:=1) (a:=1920) (b:=28875) Spectrum.Records.prime_13 node_24960_28875_1 node_1920_375375_1
theorem node_1920_2625_143 : Node 720719999 26847 Allowed 1920 2625 143 :=
  fork (r:=11) (m:=13) (a:=1920) (b:=2625) Spectrum.Records.prime_11 node_21120_2625_13 node_1920_28875_13
theorem node_1920_375_1001 : Node 720719999 26847 Allowed 1920 375 1001 :=
  fork (r:=7) (m:=143) (a:=1920) (b:=375) Spectrum.Records.prime_7 node_13440_375_143 node_1920_2625_143
theorem node_1920_75_5005 : Node 720719999 26847 Allowed 1920 75 5005 :=
  fork (r:=5) (m:=1001) (a:=1920) (b:=75) five_prime node_9600_75_1001 node_1920_375_1001
theorem node_1920_15_25025 : Node 720719999 26847 Allowed 1920 15 25025 :=
  fork (r:=5) (m:=5005) (a:=1920) (b:=15) five_prime node_9600_15_5005 node_1920_75_5005
theorem node_1920_3_125125 : Node 720719999 26847 Allowed 1920 3 125125 :=
  fork (r:=5) (m:=25025) (a:=1920) (b:=3) five_prime node_9600_3_25025 node_1920_15_25025
theorem node_29568_1875_13 : Node 720719999 26847 Allowed 29568 1875 13 :=
  prune (by decide) (by decide)
theorem node_34944_20625_1 : Node 720719999 26847 Allowed 34944 20625 1 :=
  prune (by decide) (by decide)
theorem node_2688_268125_1 : Node 720719999 26847 Allowed 2688 268125 1 :=
  leaf (split_factor (a:=158) (b:=1697) (tiny (r:=158) (by decide) (by decide)) (tiny (r:=1697) (by decide) (by decide)))
theorem node_2688_20625_13 : Node 720719999 26847 Allowed 2688 20625 13 :=
  fork (r:=13) (m:=1) (a:=2688) (b:=20625) Spectrum.Records.prime_13 node_34944_20625_1 node_2688_268125_1
theorem node_2688_1875_143 : Node 720719999 26847 Allowed 2688 1875 143 :=
  fork (r:=11) (m:=13) (a:=2688) (b:=1875) Spectrum.Records.prime_11 node_29568_1875_13 node_2688_20625_13
theorem node_54912_13125_1 : Node 720719999 26847 Allowed 54912 13125 1 :=
  prune (by decide) (by decide)
theorem ord_3_31_30 : Order 3 31 30 := by
  have h0 := Residue.one 3 31
  have h1 : Residue 3 31 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 31 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 31 7 17 := h3.bit (t:=70) rfl
  have h15 : Residue 3 31 15 30 := h7.bit (t:=27) rfl
  have h30 : Residue 3 31 30 1 := h15.sq (t:=29) rfl
  have f2 : Tests 3 31 30 2 := Tests.leaf primeTwo.arith (t:=15) rfl
    (h15.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 31 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 31 5 26 := h2.bit (t:=7) rfl
  have h10 : Residue 3 31 10 25 := h5.sq (t:=21) rfl
  have f3 : Tests 3 31 30 3 := Tests.leaf primeThree.arith (t:=10) rfl
    (h10.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 31 6 16 := h3.sq (t:=23) rfl
  have f5 : Tests 3 31 30 5 := Tests.leaf five_prime.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h30 (f2.pair (f3.pair f5))

theorem prime_31 : Prime 31 := lucas (a:=3) (k:=30) (by decide) rfl ord_3_31_30

theorem ord_3_43_42 : Order 3 43 42 := by
  have h0 := Residue.one 3 43
  have h1 : Residue 3 43 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 43 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 43 5 28 := h2.bit (t:=5) rfl
  have h10 : Residue 3 43 10 10 := h5.sq (t:=18) rfl
  have h21 : Residue 3 43 21 42 := h10.bit (t:=6) rfl
  have h42 : Residue 3 43 42 1 := h21.sq (t:=41) rfl
  have f2 : Tests 3 43 42 2 := Tests.leaf primeTwo.arith (t:=21) rfl
    (h21.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 43 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 43 7 37 := h3.bit (t:=50) rfl
  have h14 : Residue 3 43 14 36 := h7.sq (t:=31) rfl
  have f3 : Tests 3 43 42 3 := Tests.leaf primeThree.arith (t:=14) rfl
    (h14.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 43 6 41 := h3.sq (t:=16) rfl
  have f7 : Tests 3 43 42 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h42 (f2.pair (f3.pair f7))

theorem prime_43 : Prime 43 := lucas (a:=3) (k:=42) (by decide) rfl ord_3_43_42

theorem ord_3_85313_85312 : Order 3 85313 85312 := by
  have h0 := Residue.one 3 85313
  have h1 : Residue 3 85313 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 85313 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 85313 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 85313 10 59049 := h5.sq (t:=0) rfl
  have h20 : Residue 3 85313 20 42091 := h10.sq (t:=40870) rfl
  have h41 : Residue 3 85313 41 42256 := h20.bit (t:=62299) rfl
  have h83 : Residue 3 85313 83 75964 := h41.bit (t:=62788) rfl
  have h166 : Residue 3 85313 166 43289 := h83.sq (t:=67639) rfl
  have h333 : Residue 3 85313 333 27115 := h166.bit (t:=65896) rfl
  have h666 : Residue 3 85313 666 81104 := h333.sq (t:=8617) rfl
  have h1333 : Residue 3 85313 1333 82357 := h666.bit (t:=231307) rfl
  have h2666 : Residue 3 85313 2666 36010 := h1333.sq (t:=79503) rfl
  have h5332 : Residue 3 85313 5332 47813 := h2666.sq (t:=15199) rfl
  have h10664 : Residue 3 85313 10664 35821 := h5332.sq (t:=26796) rfl
  have h21328 : Residue 3 85313 21328 36521 := h10664.sq (t:=15040) rfl
  have h42656 : Residue 3 85313 42656 85312 := h21328.sq (t:=15633) rfl
  have h85312 : Residue 3 85313 85312 1 := h42656.sq (t:=85311) rfl
  have f2 : Tests 3 85313 85312 2 := Tests.leaf primeTwo.arith (t:=42656) rfl
    (h42656.miss (by decide) (by decide) (by decide))
  have h21 : Residue 3 85313 21 40960 := h10.bit (t:=122611) rfl
  have h43 : Residue 3 85313 43 39052 := h21.bit (t:=58996) rfl
  have h86 : Residue 3 85313 86 3516 := h43.sq (t:=17876) rfl
  have h172 : Residue 3 85313 172 77184 := h86.sq (t:=144) rfl
  have h344 : Residue 3 85313 344 48379 := h172.sq (t:=69829) rfl
  have h688 : Residue 3 85313 688 50799 := h344.sq (t:=27434) rfl
  have h1376 : Residue 3 85313 1376 76090 := h688.sq (t:=30247) rfl
  have h2752 : Residue 3 85313 2752 6668 := h1376.sq (t:=67864) rfl
  have f31 : Tests 3 85313 85312 31 := Tests.leaf prime_31.arith (t:=2752) rfl
    (h2752.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 85313 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 85313 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 85313 15 16323 := h7.bit (t:=168) rfl
  have h31 : Residue 3 85313 31 23490 := h15.bit (t:=9369) rfl
  have h62 : Residue 3 85313 62 60929 := h31.sq (t:=6467) rfl
  have h124 : Residue 3 85313 124 33159 := h62.sq (t:=43514) rfl
  have h248 : Residue 3 85313 248 5337 := h124.sq (t:=12888) rfl
  have h496 : Residue 3 85313 496 74340 := h248.sq (t:=333) rfl
  have h992 : Residue 3 85313 992 30086 := h496.sq (t:=64778) rfl
  have h1984 : Residue 3 85313 1984 81779 := h992.sq (t:=10609) rfl
  have f43 : Tests 3 85313 85312 43 := Tests.leaf prime_43.arith (t:=1984) rfl
    (h1984.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h85312 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f2).pair (f31.pair f43)))

theorem prime_85313 : Prime 85313 := lucas (a:=3) (k:=85312) (by decide) rfl ord_3_85313_85312

theorem test_4224_85313 : Case 720719999 Allowed 85313 4224 2 := by
  exact composite_q (nonprime (a:=7) (b:=1207) (by decide) (by decide) rfl)

theorem node_4224_170625_1 : Node 720719999 26847 Allowed 4224 170625 1 :=
  leaf (split_factor (a:=85313) (b:=2) (major (b:=2) prime_85313 rfl test_4224_85313) (tiny (r:=2) (by decide) (by decide)))
theorem node_4224_13125_13 : Node 720719999 26847 Allowed 4224 13125 13 :=
  fork (r:=13) (m:=1) (a:=4224) (b:=13125) Spectrum.Records.prime_13 node_54912_13125_1 node_4224_170625_1
theorem node_4992_144375_1 : Node 720719999 26847 Allowed 4992 144375 1 :=
  leaf (split_factor (a:=8) (b:=18047) (tiny (r:=8) (by decide) (by decide)) (tiny (r:=18047) (by decide) (by decide)))
theorem ord_2_61_60 : Order 2 61 60 := by
  have h0 := Residue.one 2 61
  have h1 : Residue 2 61 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 61 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 61 7 6 := h3.bit (t:=2) rfl
  have h15 : Residue 2 61 15 11 := h7.bit (t:=1) rfl
  have h30 : Residue 2 61 30 60 := h15.sq (t:=1) rfl
  have h60 : Residue 2 61 60 1 := h30.sq (t:=59) rfl
  have f2 : Tests 2 61 60 2 := Tests.leaf primeTwo.arith (t:=30) rfl
    (h30.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 61 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 61 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 61 10 48 := h5.sq (t:=16) rfl
  have h20 : Residue 2 61 20 47 := h10.sq (t:=37) rfl
  have f3 : Tests 2 61 60 3 := Tests.leaf primeThree.arith (t:=20) rfl
    (h20.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2 61 6 3 := h3.sq (t:=1) rfl
  have h12 : Residue 2 61 12 9 := h6.sq (t:=0) rfl
  have f5 : Tests 2 61 60 5 := Tests.leaf five_prime.arith (t:=12) rfl
    (h12.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h60 ((f2.pair f2).pair (f3.pair f5))

theorem prime_61 : Prime 61 := lucas (a:=2) (k:=60) (by decide) rfl ord_2_61_60

theorem ord_3_641_640 : Order 3 641 640 := by
  have h0 := Residue.one 3 641
  have h1 : Residue 3 641 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 641 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 641 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 641 10 77 := h5.sq (t:=92) rfl
  have h20 : Residue 3 641 20 160 := h10.sq (t:=9) rfl
  have h40 : Residue 3 641 40 601 := h20.sq (t:=39) rfl
  have h80 : Residue 3 641 80 318 := h40.sq (t:=563) rfl
  have h160 : Residue 3 641 160 487 := h80.sq (t:=157) rfl
  have h320 : Residue 3 641 320 640 := h160.sq (t:=369) rfl
  have h640 : Residue 3 641 640 1 := h320.sq (t:=639) rfl
  have f2 : Tests 3 641 640 2 := Tests.leaf primeTwo.arith (t:=320) rfl
    (h320.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 641 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 641 8 151 := h4.sq (t:=10) rfl
  have h16 : Residue 3 641 16 366 := h8.sq (t:=35) rfl
  have h32 : Residue 3 641 32 628 := h16.sq (t:=208) rfl
  have h64 : Residue 3 641 64 169 := h32.sq (t:=615) rfl
  have h128 : Residue 3 641 128 357 := h64.sq (t:=44) rfl
  have f5 : Tests 3 641 640 5 := Tests.leaf five_prime.arith (t:=128) rfl
    (h128.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h640 (((f2.pair f2).pair (f2.pair f2)).pair ((f2.pair f2).pair (f2.pair f5)))

theorem prime_641 : Prime 641 := lucas (a:=3) (k:=640) (by decide) rfl ord_3_641_640

theorem ord_2_78203_78202 : Order 2 78203 78202 := by
  have h0 := Residue.one 2 78203
  have h1 : Residue 2 78203 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 78203 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 78203 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 78203 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 78203 19 55070 := h9.bit (t:=6) rfl
  have h38 : Residue 2 78203 38 70763 := h19.sq (t:=38779) rfl
  have h76 : Residue 2 78203 76 64079 := h38.sq (t:=64030) rfl
  have h152 : Residue 2 78203 152 69726 := h76.sq (t:=52505) rfl
  have h305 : Residue 2 78203 305 60147 := h152.bit (t:=124335) rfl
  have h610 : Residue 2 78203 610 69032 := h305.sq (t:=46259) rfl
  have h1221 : Residue 2 78203 1221 78032 := h610.bit (t:=121872) rfl
  have h2443 : Residue 2 78203 2443 58482 := h1221.bit (t:=155722) rfl
  have h4887 : Residue 2 78203 4887 28644 := h2443.bit (t:=87468) rfl
  have h9775 : Residue 2 78203 9775 23923 := h4887.bit (t:=20983) rfl
  have h19550 : Residue 2 78203 19550 20375 := h9775.sq (t:=7318) rfl
  have h39101 : Residue 2 78203 39101 78202 := h19550.bit (t:=10616) rfl
  have h78202 : Residue 2 78203 78202 1 := h39101.sq (t:=78201) rfl
  have f2 : Tests 2 78203 78202 2 := Tests.leaf primeTwo.arith (t:=39101) rfl
    (h39101.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 78203 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 78203 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 78203 20 31937 := h10.sq (t:=13) rfl
  have h40 : Residue 2 78203 40 48443 := h20.sq (t:=13042) rfl
  have h80 : Residue 2 78203 80 8625 := h40.sq (t:=30008) rfl
  have h160 : Residue 2 78203 160 19572 := h80.sq (t:=951) rfl
  have h320 : Residue 2 78203 320 24890 := h160.sq (t:=4898) rfl
  have h641 : Residue 2 78203 641 54071 := h320.bit (t:=15843) rfl
  have h1282 : Residue 2 78203 1282 53886 := h641.sq (t:=37385) rfl
  have f61 : Tests 2 78203 78202 61 := Tests.leaf prime_61.arith (t:=1282) rfl
    (h1282.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 78203 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 78203 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 78203 15 32768 := h7.bit (t:=0) rfl
  have h30 : Residue 2 78203 30 14634 := h15.sq (t:=13730) rfl
  have h61 : Residue 2 78203 61 68284 := h30.bit (t:=5476) rfl
  have h122 : Residue 2 78203 122 7187 := h61.sq (t:=59623) rfl
  have f641 : Tests 2 78203 78202 641 := Tests.leaf prime_641.arith (t:=122) rfl
    (h122.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h78202 (f2.pair (f61.pair f641))

theorem prime_78203 : Prime 78203 := lucas (a:=2) (k:=78202) (by decide) rfl ord_2_78203_78202

theorem ord_3_469219_469218 : Order 3 469219 469218 := by
  have h0 := Residue.one 3 469219
  have h1 : Residue 3 469219 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 469219 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 469219 7 2187 := h3.bit (t:=0) rfl
  have h14 : Residue 3 469219 14 90779 := h7.sq (t:=10) rfl
  have h28 : Residue 3 469219 28 402763 := h14.sq (t:=17562) rfl
  have h57 : Residue 3 469219 57 332124 := h28.bit (t:=1037157) rfl
  have h114 : Residue 3 469219 114 2761 := h57.sq (t:=235085) rfl
  have h229 : Residue 3 469219 229 346851 := h114.bit (t:=48) rfl
  have h458 : Residue 3 469219 458 210696 := h229.sq (t:=256395) rfl
  have h916 : Residue 3 469219 916 464045 := h458.sq (t:=94609) rfl
  have h1832 : Residue 3 469219 1832 24793 := h916.sq (t:=458928) rfl
  have h3665 : Residue 3 469219 3665 47877 := h1832.bit (t:=3930) rfl
  have h7331 : Residue 3 469219 7331 216942 := h3665.bit (t:=14655) rfl
  have h14663 : Residue 3 469219 14663 212459 := h7331.bit (t:=300907) rfl
  have h29326 : Residue 3 469219 29326 428100 := h14663.sq (t:=96199) rfl
  have h58652 : Residue 3 469219 58652 176104 := h29326.sq (t:=390584) rfl
  have h117304 : Residue 3 469219 117304 58230 := h58652.sq (t:=66094) rfl
  have h234609 : Residue 3 469219 234609 469218 := h117304.bit (t:=21678) rfl
  have h469218 : Residue 3 469219 469218 1 := h234609.sq (t:=469217) rfl
  have f2 : Tests 3 469219 469218 2 := Tests.leaf primeTwo.arith (t:=234609) rfl
    (h234609.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 469219 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 469219 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 469219 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 469219 19 6004 := h9.bit (t:=2477) rfl
  have h38 : Residue 3 469219 38 387372 := h19.sq (t:=76) rfl
  have h76 : Residue 3 469219 76 360965 := h38.sq (t:=319801) rfl
  have h152 : Residue 3 469219 152 183991 := h76.sq (t:=277686) rfl
  have h305 : Residue 3 469219 305 303883 := h152.bit (t:=216440) rfl
  have h610 : Residue 3 469219 610 232394 := h305.sq (t:=196805) rfl
  have h1221 : Residue 3 469219 1221 62227 := h610.bit (t:=345299) rfl
  have h2443 : Residue 3 469219 2443 143804 := h1221.bit (t:=24757) rfl
  have h4887 : Residue 3 469219 4887 42725 := h2443.bit (t:=132217) rfl
  have h9775 : Residue 3 469219 9775 21926 := h4887.bit (t:=11671) rfl
  have h19550 : Residue 3 469219 19550 269220 := h9775.sq (t:=1024) rfl
  have h39101 : Residue 3 469219 39101 263724 := h19550.bit (t:=463404) rfl
  have h78203 : Residue 3 469219 78203 147265 := h39101.bit (t:=444677) rfl
  have h156406 : Residue 3 469219 156406 147264 := h78203.sq (t:=46219) rfl
  have f3 : Tests 3 469219 469218 3 := Tests.leaf primeThree.arith (t:=156406) rfl
    (h156406.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 469219 6 729 := h3.sq (t:=0) rfl
  have f78203 : Tests 3 469219 469218 78203 := Tests.leaf prime_78203.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h469218 (f2.pair (f3.pair f78203))

theorem prime_469219 : Prime 469219 := lucas (a:=3) (k:=469218) (by decide) rfl ord_3_469219_469218

theorem test_384_469219 : Case 720719999 Allowed 469219 384 4 := by
  exact composite_q (nonprime (a:=29) (b:=53) (by decide) (by decide) rfl)

theorem node_384_1876875_1 : Node 720719999 26847 Allowed 384 1876875 1 :=
  leaf (split_factor (a:=469219) (b:=4) (major (b:=4) prime_469219 rfl test_384_469219) (tiny (r:=4) (by decide) (by decide)))
theorem node_384_144375_13 : Node 720719999 26847 Allowed 384 144375 13 :=
  fork (r:=13) (m:=1) (a:=384) (b:=144375) Spectrum.Records.prime_13 node_4992_144375_1 node_384_1876875_1
theorem node_384_13125_143 : Node 720719999 26847 Allowed 384 13125 143 :=
  fork (r:=11) (m:=13) (a:=384) (b:=13125) Spectrum.Records.prime_11 node_4224_13125_13 node_384_144375_13
theorem node_384_1875_1001 : Node 720719999 26847 Allowed 384 1875 1001 :=
  fork (r:=7) (m:=143) (a:=384) (b:=1875) Spectrum.Records.prime_7 node_2688_1875_143 node_384_13125_143
theorem node_384_375_5005 : Node 720719999 26847 Allowed 384 375 5005 :=
  fork (r:=5) (m:=1001) (a:=384) (b:=375) five_prime node_1920_375_1001 node_384_1875_1001
theorem node_384_75_25025 : Node 720719999 26847 Allowed 384 75 25025 :=
  fork (r:=5) (m:=5005) (a:=384) (b:=75) five_prime node_1920_75_5005 node_384_375_5005
theorem node_384_15_125125 : Node 720719999 26847 Allowed 384 15 125125 :=
  fork (r:=5) (m:=25025) (a:=384) (b:=15) five_prime node_1920_15_25025 node_384_75_25025
theorem node_384_3_625625 : Node 720719999 26847 Allowed 384 3 625625 :=
  fork (r:=5) (m:=125125) (a:=384) (b:=3) five_prime node_1920_3_125125 node_384_15_125125
theorem node_384_1_1876875 : Node 720719999 26847 Allowed 384 1 1876875 :=
  fork (r:=3) (m:=625625) (a:=384) (b:=1) primeThree node_1152_1_625625 node_384_3_625625
theorem node_80000_9_1001 : Node 720719999 26847 Allowed 80000 9 1001 :=
  prune (by decide) (by decide)
theorem node_112000_45_143 : Node 720719999 26847 Allowed 112000 45 143 :=
  prune (by decide) (by decide)
theorem node_176000_315_13 : Node 720719999 26847 Allowed 176000 315 13 :=
  prune (by decide) (by decide)
theorem node_208000_3465_1 : Node 720719999 26847 Allowed 208000 3465 1 :=
  prune (by decide) (by decide)
theorem node_16000_45045_1 : Node 720719999 26847 Allowed 16000 45045 1 :=
  leaf (split_factor (a:=202) (b:=223) (tiny (r:=202) (by decide) (by decide)) (tiny (r:=223) (by decide) (by decide)))
theorem node_16000_3465_13 : Node 720719999 26847 Allowed 16000 3465 13 :=
  fork (r:=13) (m:=1) (a:=16000) (b:=3465) Spectrum.Records.prime_13 node_208000_3465_1 node_16000_45045_1
theorem node_16000_315_143 : Node 720719999 26847 Allowed 16000 315 143 :=
  fork (r:=11) (m:=13) (a:=16000) (b:=315) Spectrum.Records.prime_11 node_176000_315_13 node_16000_3465_13
theorem node_16000_45_1001 : Node 720719999 26847 Allowed 16000 45 1001 :=
  fork (r:=7) (m:=143) (a:=16000) (b:=45) Spectrum.Records.prime_7 node_112000_45_143 node_16000_315_143
theorem node_16000_9_5005 : Node 720719999 26847 Allowed 16000 9 5005 :=
  fork (r:=5) (m:=1001) (a:=16000) (b:=9) five_prime node_80000_9_1001 node_16000_45_1001
theorem node_246400_225_13 : Node 720719999 26847 Allowed 246400 225 13 :=
  prune (by decide) (by decide)
theorem node_291200_2475_1 : Node 720719999 26847 Allowed 291200 2475 1 :=
  prune (by decide) (by decide)
theorem node_22400_32175_1 : Node 720719999 26847 Allowed 22400 32175 1 :=
  leaf (split_factor (a:=16) (b:=2011) (tiny (r:=16) (by decide) (by decide)) (tiny (r:=2011) (by decide) (by decide)))
theorem node_22400_2475_13 : Node 720719999 26847 Allowed 22400 2475 13 :=
  fork (r:=13) (m:=1) (a:=22400) (b:=2475) Spectrum.Records.prime_13 node_291200_2475_1 node_22400_32175_1
theorem node_22400_225_143 : Node 720719999 26847 Allowed 22400 225 143 :=
  fork (r:=11) (m:=13) (a:=22400) (b:=225) Spectrum.Records.prime_11 node_246400_225_13 node_22400_2475_13
theorem node_35200_1575_13 : Node 720719999 26847 Allowed 35200 1575 13 :=
  prune (by decide) (by decide)
theorem node_41600_17325_1 : Node 720719999 26847 Allowed 41600 17325 1 :=
  prune (by decide) (by decide)
theorem node_3200_225225_1 : Node 720719999 26847 Allowed 3200 225225 1 :=
  leaf (split_factor (a:=38) (b:=5927) (tiny (r:=38) (by decide) (by decide)) (tiny (r:=5927) (by decide) (by decide)))
theorem node_3200_17325_13 : Node 720719999 26847 Allowed 3200 17325 13 :=
  fork (r:=13) (m:=1) (a:=3200) (b:=17325) Spectrum.Records.prime_13 node_41600_17325_1 node_3200_225225_1
theorem node_3200_1575_143 : Node 720719999 26847 Allowed 3200 1575 143 :=
  fork (r:=11) (m:=13) (a:=3200) (b:=1575) Spectrum.Records.prime_11 node_35200_1575_13 node_3200_17325_13
theorem node_3200_225_1001 : Node 720719999 26847 Allowed 3200 225 1001 :=
  fork (r:=7) (m:=143) (a:=3200) (b:=225) Spectrum.Records.prime_7 node_22400_225_143 node_3200_1575_143
theorem node_3200_45_5005 : Node 720719999 26847 Allowed 3200 45 5005 :=
  fork (r:=5) (m:=1001) (a:=3200) (b:=45) five_prime node_16000_45_1001 node_3200_225_1001
theorem node_3200_9_25025 : Node 720719999 26847 Allowed 3200 9 25025 :=
  fork (r:=5) (m:=5005) (a:=3200) (b:=9) five_prime node_16000_9_5005 node_3200_45_5005
theorem node_49280_1125_13 : Node 720719999 26847 Allowed 49280 1125 13 :=
  prune (by decide) (by decide)
theorem node_58240_12375_1 : Node 720719999 26847 Allowed 58240 12375 1 :=
  prune (by decide) (by decide)
theorem node_4480_160875_1 : Node 720719999 26847 Allowed 4480 160875 1 :=
  leaf (split_factor (a:=148) (b:=1087) (tiny (r:=148) (by decide) (by decide)) (tiny (r:=1087) (by decide) (by decide)))
theorem node_4480_12375_13 : Node 720719999 26847 Allowed 4480 12375 13 :=
  fork (r:=13) (m:=1) (a:=4480) (b:=12375) Spectrum.Records.prime_13 node_58240_12375_1 node_4480_160875_1
theorem node_4480_1125_143 : Node 720719999 26847 Allowed 4480 1125 143 :=
  fork (r:=11) (m:=13) (a:=4480) (b:=1125) Spectrum.Records.prime_11 node_49280_1125_13 node_4480_12375_13
theorem node_91520_7875_1 : Node 720719999 26847 Allowed 91520 7875 1 :=
  prune (by decide) (by decide)
theorem node_7040_102375_1 : Node 720719999 26847 Allowed 7040 102375 1 :=
  leaf (split_factor (a:=536) (b:=191) (tiny (r:=536) (by decide) (by decide)) (tiny (r:=191) (by decide) (by decide)))
theorem node_7040_7875_13 : Node 720719999 26847 Allowed 7040 7875 13 :=
  fork (r:=13) (m:=1) (a:=7040) (b:=7875) Spectrum.Records.prime_13 node_91520_7875_1 node_7040_102375_1
theorem ord_2_2707_2706 : Order 2 2707 2706 := by
  have h0 := Residue.one 2 2707
  have h1 : Residue 2 2707 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 2707 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 2707 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 2707 10 1024 := h5.sq (t:=0) rfl
  have h21 : Residue 2 2707 21 1934 := h10.bit (t:=774) rfl
  have h42 : Residue 2 2707 42 1989 := h21.sq (t:=1381) rfl
  have h84 : Residue 2 2707 84 1194 := h42.sq (t:=1461) rfl
  have h169 : Residue 2 2707 169 801 := h84.bit (t:=1053) rfl
  have h338 : Residue 2 2707 338 42 := h169.sq (t:=237) rfl
  have h676 : Residue 2 2707 676 1764 := h338.sq (t:=0) rfl
  have h1353 : Residue 2 2707 1353 2706 := h676.bit (t:=2298) rfl
  have h2706 : Residue 2 2707 2706 1 := h1353.sq (t:=2705) rfl
  have f2 : Tests 2 2707 2706 2 := Tests.leaf primeTwo.arith (t:=1353) rfl
    (h1353.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 2707 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 2707 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 2707 14 142 := h7.sq (t:=6) rfl
  have h28 : Residue 2 2707 28 1215 := h14.sq (t:=7) rfl
  have h56 : Residue 2 2707 56 910 := h28.sq (t:=545) rfl
  have h112 : Residue 2 2707 112 2465 := h56.sq (t:=305) rfl
  have h225 : Residue 2 2707 225 727 := h112.bit (t:=4489) rfl
  have h451 : Residue 2 2707 451 1328 := h225.bit (t:=390) rfl
  have h902 : Residue 2 2707 902 1327 := h451.sq (t:=651) rfl
  have f3 : Tests 2 2707 2706 3 := Tests.leaf primeThree.arith (t:=902) rfl
    (h902.miss (by decide) (by decide) (by decide))
  have h15 : Residue 2 2707 15 284 := h7.bit (t:=12) rfl
  have h30 : Residue 2 2707 30 2153 := h15.sq (t:=29) rfl
  have h61 : Residue 2 2707 61 2050 := h30.bit (t:=3424) rfl
  have h123 : Residue 2 2707 123 2472 := h61.bit (t:=3104) rfl
  have h246 : Residue 2 2707 246 1085 := h123.sq (t:=2257) rfl
  have f11 : Tests 2 2707 2706 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=246) rfl
    (h246.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 2707 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 2707 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 2707 16 568 := h8.sq (t:=24) rfl
  have h33 : Residue 2 2707 33 982 := h16.bit (t:=238) rfl
  have h66 : Residue 2 2707 66 632 := h33.sq (t:=356) rfl
  have f41 : Tests 2 2707 2706 41 := Tests.leaf Spectrum.Records.prime_41.arith (t:=66) rfl
    (h66.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2706 ((f2.pair f3).pair (f11.pair f41))

theorem prime_2707 : Prime 2707 := lucas (a:=2) (k:=2706) (by decide) rfl ord_2_2707_2706

theorem ord_3_43313_43312 : Order 3 43313 43312 := by
  have h0 := Residue.one 3 43313
  have h1 : Residue 3 43313 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 43313 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 43313 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 43313 10 15736 := h5.sq (t:=1) rfl
  have h21 : Residue 3 43313 21 3825 := h10.bit (t:=17151) rfl
  have h42 : Residue 3 43313 42 34144 := h21.sq (t:=337) rfl
  have h84 : Residue 3 43313 84 28 := h42.sq (t:=26916) rfl
  have h169 : Residue 3 43313 169 2352 := h84.bit (t:=0) rfl
  have h338 : Residue 3 43313 338 31153 := h169.sq (t:=127) rfl
  have h676 : Residue 3 43313 676 38331 := h338.sq (t:=22406) rfl
  have h1353 : Residue 3 43313 1353 5925 := h676.bit (t:=101766) rfl
  have h2707 : Residue 3 43313 2707 22972 := h1353.bit (t:=2431) rfl
  have h5414 : Residue 3 43313 5414 30505 := h2707.sq (t:=12183) rfl
  have h10828 : Residue 3 43313 10828 18533 := h5414.sq (t:=21484) rfl
  have h21656 : Residue 3 43313 21656 43312 := h10828.sq (t:=7929) rfl
  have h43312 : Residue 3 43313 43312 1 := h21656.sq (t:=43311) rfl
  have f2 : Tests 3 43313 43312 2 := Tests.leaf primeTwo.arith (t:=21656) rfl
    (h21656.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 43313 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 43313 8 6561 := h4.sq (t:=0) rfl
  have h16 : Residue 3 43313 16 36912 := h8.sq (t:=993) rfl
  have f2707 : Tests 3 43313 43312 2707 := Tests.leaf prime_2707.arith (t:=16) rfl
    (h16.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h43312 ((f2.pair f2).pair (f2.pair (f2.pair f2707)))

theorem prime_43313 : Prime 43313 := lucas (a:=3) (k:=43312) (by decide) rfl ord_3_43313_43312

theorem test_8320_43313 : Case 720719999 Allowed 43313 8320 2 := by
  exact lower_tail (by decide)

theorem node_8320_86625_1 : Node 720719999 26847 Allowed 8320 86625 1 :=
  leaf (split_factor (a:=43313) (b:=2) (major (b:=2) prime_43313 rfl test_8320_43313) (tiny (r:=2) (by decide) (by decide)))
theorem node_640_1126125_1 : Node 720719999 26847 Allowed 640 1126125 1 :=
  leaf (split_factor (a:=46) (b:=24481) (tiny (r:=46) (by decide) (by decide)) (tiny (r:=24481) (by decide) (by decide)))
theorem node_640_86625_13 : Node 720719999 26847 Allowed 640 86625 13 :=
  fork (r:=13) (m:=1) (a:=640) (b:=86625) Spectrum.Records.prime_13 node_8320_86625_1 node_640_1126125_1
theorem node_640_7875_143 : Node 720719999 26847 Allowed 640 7875 143 :=
  fork (r:=11) (m:=13) (a:=640) (b:=7875) Spectrum.Records.prime_11 node_7040_7875_13 node_640_86625_13
theorem node_640_1125_1001 : Node 720719999 26847 Allowed 640 1125 1001 :=
  fork (r:=7) (m:=143) (a:=640) (b:=1125) Spectrum.Records.prime_7 node_4480_1125_143 node_640_7875_143
theorem node_640_225_5005 : Node 720719999 26847 Allowed 640 225 5005 :=
  fork (r:=5) (m:=1001) (a:=640) (b:=225) five_prime node_3200_225_1001 node_640_1125_1001
theorem node_640_45_25025 : Node 720719999 26847 Allowed 640 45 25025 :=
  fork (r:=5) (m:=5005) (a:=640) (b:=45) five_prime node_3200_45_5005 node_640_225_5005
theorem node_640_9_125125 : Node 720719999 26847 Allowed 640 9 125125 :=
  fork (r:=5) (m:=25025) (a:=640) (b:=9) five_prime node_3200_9_25025 node_640_45_25025
theorem node_128128_5625_1 : Node 720719999 26847 Allowed 128128 5625 1 :=
  prune (by decide) (by decide)
theorem ord_2_101_100 : Order 2 101 100 := by
  have h0 := Residue.one 2 101
  have h1 : Residue 2 101 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 101 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 101 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 101 12 56 := h6.sq (t:=40) rfl
  have h25 : Residue 2 101 25 10 := h12.bit (t:=62) rfl
  have h50 : Residue 2 101 50 100 := h25.sq (t:=0) rfl
  have h100 : Residue 2 101 100 1 := h50.sq (t:=99) rfl
  have f2 : Tests 2 101 100 2 := Tests.leaf primeTwo.arith (t:=50) rfl
    (h50.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 101 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 101 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 101 10 14 := h5.sq (t:=10) rfl
  have h20 : Residue 2 101 20 95 := h10.sq (t:=1) rfl
  have f5 : Tests 2 101 100 5 := Tests.leaf five_prime.arith (t:=20) rfl
    (h20.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h100 ((f2.pair f2).pair (f5.pair f5))

theorem prime_101 : Prime 101 := lucas (a:=2) (k:=100) (by decide) rfl ord_2_101_100

theorem ord_2_36563_36562 : Order 2 36563 36562 := by
  have h0 := Residue.one 2 36563
  have h1 : Residue 2 36563 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 36563 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 36563 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 36563 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 36563 17 21383 := h8.bit (t:=3) rfl
  have h35 : Residue 2 36563 35 24748 := h17.bit (t:=25010) rfl
  have h71 : Residue 2 36563 71 29945 := h35.bit (t:=33501) rfl
  have h142 : Residue 2 36563 142 32013 := h71.sq (t:=24524) rfl
  have h285 : Residue 2 36563 285 15684 := h142.bit (t:=56058) rfl
  have h571 : Residue 2 36563 571 20547 := h285.bit (t:=13455) rfl
  have h1142 : Residue 2 36563 1142 22811 := h571.sq (t:=11546) rfl
  have h2285 : Residue 2 36563 2285 27336 := h1142.bit (t:=28462) rfl
  have h4570 : Residue 2 36563 4570 18865 := h2285.sq (t:=20437) rfl
  have h9140 : Residue 2 36563 9140 20546 := h4570.sq (t:=9733) rfl
  have h18281 : Residue 2 36563 18281 36562 := h9140.bit (t:=23090) rfl
  have h36562 : Residue 2 36563 36562 1 := h18281.sq (t:=36561) rfl
  have f2 : Tests 2 36563 36562 2 := Tests.leaf primeTwo.arith (t:=18281) rfl
    (h18281.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 36563 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 36563 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 36563 22 26122 := h11.sq (t:=114) rfl
  have h45 : Residue 2 36563 45 3793 := h22.bit (t:=37325) rfl
  have h90 : Residue 2 36563 90 17590 := h45.sq (t:=393) rfl
  have h181 : Residue 2 36563 181 23988 := h90.bit (t:=16924) rfl
  have h362 : Residue 2 36563 362 32213 := h181.sq (t:=15737) rfl
  have f101 : Tests 2 36563 36562 101 := Tests.leaf prime_101.arith (t:=362) rfl
    (h362.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 36563 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 36563 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 36563 12 4096 := h6.sq (t:=0) rfl
  have h25 : Residue 2 36563 25 26161 := h12.bit (t:=917) rfl
  have h50 : Residue 2 36563 50 11687 := h25.sq (t:=18718) rfl
  have h101 : Residue 2 36563 101 9765 := h50.bit (t:=7471) rfl
  have h202 : Residue 2 36563 202 35484 := h101.sq (t:=2607) rfl
  have f181 : Tests 2 36563 36562 181 := Tests.leaf prime_181.arith (t:=202) rfl
    (h202.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h36562 (f2.pair (f101.pair f181))

theorem prime_36563 : Prime 36563 := lucas (a:=2) (k:=36562) (by decide) rfl ord_2_36563_36562

theorem test_9856_36563 : Case 720719999 Allowed 36563 9856 2 := by
  exact lower_tail (by decide)

theorem node_9856_73125_1 : Node 720719999 26847 Allowed 9856 73125 1 :=
  leaf (split_factor (a:=36563) (b:=2) (major (b:=2) prime_36563 rfl test_9856_36563) (tiny (r:=2) (by decide) (by decide)))
theorem node_9856_5625_13 : Node 720719999 26847 Allowed 9856 5625 13 :=
  fork (r:=13) (m:=1) (a:=9856) (b:=5625) Spectrum.Records.prime_13 node_128128_5625_1 node_9856_73125_1
theorem node_11648_61875_1 : Node 720719999 26847 Allowed 11648 61875 1 :=
  leaf (split_factor (a:=124) (b:=499) (tiny (r:=124) (by decide) (by decide)) (tiny (r:=499) (by decide) (by decide)))
theorem ord_2_1571_1570 : Order 2 1571 1570 := by
  have h0 := Residue.one 2 1571
  have h1 : Residue 2 1571 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 1571 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 1571 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 1571 12 954 := h6.sq (t:=2) rfl
  have h24 : Residue 2 1571 24 507 := h12.sq (t:=579) rfl
  have h49 : Residue 2 1571 49 381 := h24.bit (t:=327) rfl
  have h98 : Residue 2 1571 98 629 := h49.sq (t:=92) rfl
  have h196 : Residue 2 1571 196 1320 := h98.sq (t:=251) rfl
  have h392 : Residue 2 1571 392 161 := h196.sq (t:=1109) rfl
  have h785 : Residue 2 1571 785 1570 := h392.bit (t:=32) rfl
  have h1570 : Residue 2 1571 1570 1 := h785.sq (t:=1569) rfl
  have f2 : Tests 2 1571 1570 2 := Tests.leaf primeTwo.arith (t:=785) rfl
    (h785.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 1571 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 1571 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 1571 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 1571 19 1145 := h9.bit (t:=333) rfl
  have h39 : Residue 2 1571 39 51 := h19.bit (t:=1669) rfl
  have h78 : Residue 2 1571 78 1030 := h39.sq (t:=1) rfl
  have h157 : Residue 2 1571 157 950 := h78.bit (t:=1350) rfl
  have h314 : Residue 2 1571 314 746 := h157.sq (t:=574) rfl
  have f5 : Tests 2 1571 1570 5 := Tests.leaf five_prime.arith (t:=314) rfl
    (h314.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 1571 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 1571 10 1024 := h5.sq (t:=0) rfl
  have f157 : Tests 2 1571 1570 157 := Tests.leaf Spectrum.Records.prime_157.arith (t:=10) rfl
    (h10.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1570 (f2.pair (f5.pair f157))

theorem prime_1571 : Prime 1571 := lucas (a:=2) (k:=1570) (by decide) rfl ord_2_1571_1570

theorem ord_3_50273_50272 : Order 3 50273 50272 := by
  have h0 := Residue.one 3 50273
  have h1 : Residue 3 50273 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 50273 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 50273 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 50273 12 28711 := h6.sq (t:=10) rfl
  have h24 : Residue 3 50273 24 45413 := h12.sq (t:=16396) rfl
  have h49 : Residue 3 50273 49 24143 := h24.bit (t:=123068) rfl
  have h98 : Residue 3 50273 98 19287 := h49.sq (t:=11594) rfl
  have h196 : Residue 3 50273 196 18442 := h98.sq (t:=7399) rfl
  have h392 : Residue 3 50273 392 10519 := h196.sq (t:=6765) rfl
  have h785 : Residue 3 50273 785 45737 := h392.bit (t:=6602) rfl
  have h1571 : Residue 3 50273 1571 40917 := h785.bit (t:=124830) rfl
  have h3142 : Residue 3 50273 3142 9443 := h1571.sq (t:=33302) rfl
  have h6284 : Residue 3 50273 6284 36220 := h3142.sq (t:=1773) rfl
  have h12568 : Residue 3 50273 12568 14465 := h6284.sq (t:=26095) rfl
  have h25136 : Residue 3 50273 25136 50272 := h12568.sq (t:=4161) rfl
  have h50272 : Residue 3 50273 50272 1 := h25136.sq (t:=50271) rfl
  have f2 : Tests 3 50273 50272 2 := Tests.leaf primeTwo.arith (t:=25136) rfl
    (h25136.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 50273 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 50273 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 50273 8 6561 := h4.sq (t:=0) rfl
  have h16 : Residue 3 50273 16 13033 := h8.sq (t:=856) rfl
  have h32 : Residue 3 50273 32 36895 := h16.sq (t:=3378) rfl
  have f1571 : Tests 3 50273 50272 1571 := Tests.leaf prime_1571.arith (t:=32) rfl
    (h32.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h50272 ((f2.pair (f2.pair f2)).pair (f2.pair (f2.pair f1571)))

theorem prime_50273 : Prime 50273 := lucas (a:=3) (k:=50272) (by decide) rfl ord_3_50273_50272

theorem ord_2_100547_100546 : Order 2 100547 100546 := by
  have h0 := Residue.one 2 100547
  have h1 : Residue 2 100547 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 100547 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 100547 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 100547 12 4096 := h6.sq (t:=0) rfl
  have h24 : Residue 2 100547 24 86414 := h12.sq (t:=166) rfl
  have h49 : Residue 2 100547 49 10147 := h24.bit (t:=148535) rfl
  have h98 : Residue 2 100547 98 1481 := h49.sq (t:=1024) rfl
  have h196 : Residue 2 100547 196 81874 := h98.sq (t:=21) rfl
  have h392 : Residue 2 100547 392 84480 := h196.sq (t:=66668) rfl
  have h785 : Residue 2 100547 785 88680 := h392.bit (t:=141960) rfl
  have h1571 : Residue 2 100547 1571 19231 := h785.bit (t:=156427) rfl
  have h3142 : Residue 2 100547 3142 19495 := h1571.sq (t:=3678) rfl
  have h6284 : Residue 2 100547 6284 87912 := h3142.sq (t:=3779) rfl
  have h12568 : Residue 2 100547 12568 75136 := h6284.sq (t:=76864) rfl
  have h25136 : Residue 2 100547 25136 6087 := h12568.sq (t:=56147) rfl
  have h50273 : Residue 2 100547 50273 100546 := h25136.bit (t:=736) rfl
  have h100546 : Residue 2 100547 100546 1 := h50273.sq (t:=100545) rfl
  have f2 : Tests 2 100547 100546 2 := Tests.leaf primeTwo.arith (t:=50273) rfl
    (h50273.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 100547 2 4 := h1.sq (t:=0) rfl
  have f50273 : Tests 2 100547 100546 50273 := Tests.leaf prime_50273.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h100546 (f2.pair f50273)

theorem prime_100547 : Prime 100547 := lucas (a:=2) (k:=100546) (by decide) rfl ord_2_100547_100546

theorem test_896_100547 : Case 720719999 Allowed 100547 896 8 := by
  exact composite_q (nonprime (a:=67) (b:=107) (by decide) (by decide) rfl)

theorem node_896_804375_1 : Node 720719999 26847 Allowed 896 804375 1 :=
  leaf (split_factor (a:=100547) (b:=8) (major (b:=8) prime_100547 rfl test_896_100547) (tiny (r:=8) (by decide) (by decide)))
theorem node_896_61875_13 : Node 720719999 26847 Allowed 896 61875 13 :=
  fork (r:=13) (m:=1) (a:=896) (b:=61875) Spectrum.Records.prime_13 node_11648_61875_1 node_896_804375_1
theorem node_896_5625_143 : Node 720719999 26847 Allowed 896 5625 143 :=
  fork (r:=11) (m:=13) (a:=896) (b:=5625) Spectrum.Records.prime_11 node_9856_5625_13 node_896_61875_13
theorem node_18304_39375_1 : Node 720719999 26847 Allowed 18304 39375 1 :=
  leaf (split_factor (a:=368) (b:=107) (tiny (r:=368) (by decide) (by decide)) (tiny (r:=107) (by decide) (by decide)))
theorem node_1408_511875_1 : Node 720719999 26847 Allowed 1408 511875 1 :=
  leaf (split_factor (a:=292) (b:=1753) (tiny (r:=292) (by decide) (by decide)) (tiny (r:=1753) (by decide) (by decide)))
theorem node_1408_39375_13 : Node 720719999 26847 Allowed 1408 39375 13 :=
  fork (r:=13) (m:=1) (a:=1408) (b:=39375) Spectrum.Records.prime_13 node_18304_39375_1 node_1408_511875_1
theorem node_1664_433125_1 : Node 720719999 26847 Allowed 1664 433125 1 :=
  leaf (split_factor (a:=34) (b:=12739) (tiny (r:=34) (by decide) (by decide)) (tiny (r:=12739) (by decide) (by decide)))
theorem ord_3_89_88 : Order 3 89 88 := by
  have h0 := Residue.one 3 89
  have h1 : Residue 3 89 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 89 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 89 5 65 := h2.bit (t:=2) rfl
  have h11 : Residue 3 89 11 37 := h5.bit (t:=142) rfl
  have h22 : Residue 3 89 22 34 := h11.sq (t:=15) rfl
  have h44 : Residue 3 89 44 88 := h22.sq (t:=12) rfl
  have h88 : Residue 3 89 88 1 := h44.sq (t:=87) rfl
  have f2 : Tests 3 89 88 2 := Tests.leaf primeTwo.arith (t:=44) rfl
    (h44.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 89 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 89 8 64 := h4.sq (t:=73) rfl
  have f11 : Tests 3 89 88 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=8) rfl
    (h8.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h88 ((f2.pair f2).pair (f2.pair f11))

theorem prime_89 : Prime 89 := lucas (a:=3) (k:=88) (by decide) rfl ord_3_89_88

theorem ord_2_179_178 : Order 2 179 178 := by
  have h0 := Residue.one 2 179
  have h1 : Residue 2 179 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 179 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 179 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 179 11 79 := h5.bit (t:=11) rfl
  have h22 : Residue 2 179 22 155 := h11.sq (t:=34) rfl
  have h44 : Residue 2 179 44 39 := h22.sq (t:=134) rfl
  have h89 : Residue 2 179 89 178 := h44.bit (t:=16) rfl
  have h178 : Residue 2 179 178 1 := h89.sq (t:=177) rfl
  have f2 : Tests 2 179 178 2 := Tests.leaf primeTwo.arith (t:=89) rfl
    (h89.miss (by decide) (by decide) (by decide))
  have f89 : Tests 2 179 178 89 := Tests.leaf prime_89.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h178 (f2.pair f89)

theorem prime_179 : Prime 179 := lucas (a:=2) (k:=178) (by decide) rfl ord_2_179_178

theorem ord_2_491_490 : Order 2 491 490 := by
  have h0 := Residue.one 2 491
  have h1 : Residue 2 491 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 491 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 491 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 491 15 362 := h7.bit (t:=66) rfl
  have h30 : Residue 2 491 30 438 := h15.sq (t:=266) rfl
  have h61 : Residue 2 491 61 217 := h30.bit (t:=781) rfl
  have h122 : Residue 2 491 122 444 := h61.sq (t:=95) rfl
  have h245 : Residue 2 491 245 490 := h122.bit (t:=802) rfl
  have h490 : Residue 2 491 490 1 := h245.sq (t:=489) rfl
  have f2 : Tests 2 491 490 2 := Tests.leaf primeTwo.arith (t:=245) rfl
    (h245.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2 491 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 491 12 168 := h6.sq (t:=8) rfl
  have h24 : Residue 2 491 24 237 := h12.sq (t:=57) rfl
  have h49 : Residue 2 491 49 390 := h24.bit (t:=228) rfl
  have h98 : Residue 2 491 98 381 := h49.sq (t:=309) rfl
  have f5 : Tests 2 491 490 5 := Tests.leaf five_prime.arith (t:=98) rfl
    (h98.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 491 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 491 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 491 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 491 17 466 := h8.bit (t:=266) rfl
  have h35 : Residue 2 491 35 268 := h17.bit (t:=884) rfl
  have h70 : Residue 2 491 70 138 := h35.sq (t:=146) rfl
  have f7 : Tests 2 491 490 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=70) rfl
    (h70.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h490 ((f2.pair f5).pair (f7.pair f7))

theorem prime_491 : Prime 491 := lucas (a:=2) (k:=490) (by decide) rfl ord_2_491_490

theorem ord_5_983_982 : Order 5 983 982 := by
  have h0 := Residue.one 5 983
  have h1 : Residue 5 983 1 5 := h0.bit (t:=0) rfl
  have h3 : Residue 5 983 3 125 := h1.bit (t:=0) rfl
  have h7 : Residue 5 983 7 468 := h3.bit (t:=79) rfl
  have h15 : Residue 5 983 15 58 := h7.bit (t:=1114) rfl
  have h30 : Residue 5 983 30 415 := h15.sq (t:=3) rfl
  have h61 : Residue 5 983 61 17 := h30.bit (t:=876) rfl
  have h122 : Residue 5 983 122 289 := h61.sq (t:=0) rfl
  have h245 : Residue 5 983 245 813 := h122.bit (t:=424) rfl
  have h491 : Residue 5 983 491 982 := h245.bit (t:=3361) rfl
  have h982 : Residue 5 983 982 1 := h491.sq (t:=981) rfl
  have f2 : Tests 5 983 982 2 := Tests.leaf primeTwo.arith (t:=491) rfl
    (h491.miss (by decide) (by decide) (by decide))
  have h2 : Residue 5 983 2 25 := h1.sq (t:=0) rfl
  have f491 : Tests 5 983 982 491 := Tests.leaf prime_491.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h982 (f2.pair f491)

theorem prime_983 : Prime 983 := lucas (a:=5) (k:=982) (by decide) rfl ord_5_983_982

theorem ord_3_2815313_2815312 : Order 3 2815313 2815312 := by
  have h0 := Residue.one 3 2815313
  have h1 : Residue 3 2815313 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 2815313 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 2815313 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 2815313 10 59049 := h5.sq (t:=0) rfl
  have h21 : Residue 3 2815313 21 1465408 := h10.bit (t:=3715) rfl
  have h42 : Residue 3 2815313 42 1201332 := h21.sq (t:=762764) rfl
  have h85 : Residue 3 2815313 85 1873423 := h42.bit (t:=1537873) rfl
  have h171 : Residue 3 2815313 171 95185 := h85.bit (t:=3739954) rfl
  have h343 : Residue 3 2815313 343 1520973 := h171.bit (t:=9654) rfl
  have h687 : Residue 3 2815313 687 663566 := h343.bit (t:=2465117) rfl
  have h1374 : Residue 3 2815313 1374 2067843 := h687.sq (t:=156401) rfl
  have h2749 : Residue 3 2815313 2749 1009081 := h1374.bit (t:=4556482) rfl
  have h5498 : Residue 3 2815313 5498 2058721 := h2749.sq (t:=361680) rfl
  have h10997 : Residue 3 2815313 10997 1293713 := h5498.bit (t:=4516370) rfl
  have h21994 : Residue 3 2815313 21994 1009121 := h10997.sq (t:=594496) rfl
  have h43989 : Residue 3 2815313 43989 612859 := h21994.bit (t:=1085128) rfl
  have h87978 : Residue 3 2815313 87978 2431238 := h43989.sq (t:=133411) rfl
  have h175957 : Residue 3 2815313 175957 1766405 := h87978.bit (t:=6298679) rfl
  have h351914 : Residue 3 2815313 351914 563942 := h175957.sq (t:=1108291) rfl
  have h703828 : Residue 3 2815313 703828 1561632 := h351914.sq (t:=112964) rfl
  have h1407656 : Residue 3 2815313 1407656 2815312 := h703828.sq (t:=866224) rfl
  have h2815312 : Residue 3 2815313 2815312 1 := h1407656.sq (t:=2815311) rfl
  have f2 : Tests 3 2815313 2815312 2 := Tests.leaf primeTwo.arith (t:=1407656) rfl
    (h1407656.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 2815313 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 2815313 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 2815313 15 272342 := h7.bit (t:=5) rfl
  have h30 : Residue 3 2815313 30 743979 := h15.sq (t:=26345) rfl
  have h61 : Residue 3 2815313 61 420228 := h30.bit (t:=589815) rfl
  have h122 : Residue 3 2815313 122 1064059 := h61.sq (t:=62725) rfl
  have h245 : Residue 3 2815313 245 793195 := h122.bit (t:=1206496) rfl
  have h491 : Residue 3 2815313 491 1814172 := h245.bit (t:=670431) rfl
  have h983 : Residue 3 2815313 983 2716314 := h491.bit (t:=3507126) rfl
  have h1966 : Residue 3 2815313 1966 697448 := h983.sq (t:=2620796) rfl
  have h3932 : Residue 3 2815313 3932 1117251 := h1966.sq (t:=172781) rfl
  have h7864 : Residue 3 2815313 7864 1949687 := h3932.sq (t:=443378) rfl
  have h15728 : Residue 3 2815313 15728 1555674 := h7864.sq (t:=1350215) rfl
  have f179 : Tests 3 2815313 2815312 179 := Tests.leaf prime_179.arith (t:=15728) rfl
    (h15728.miss (by decide) (by decide) (by decide))
  have h11 : Residue 3 2815313 11 177147 := h5.bit (t:=0) rfl
  have h22 : Residue 3 2815313 22 1580911 := h11.sq (t:=11146) rfl
  have h44 : Residue 3 2815313 44 2366049 := h22.sq (t:=887744) rfl
  have h89 : Residue 3 2815313 89 2535674 := h44.bit (t:=5965433) rfl
  have h179 : Residue 3 2815313 179 2324612 := h89.bit (t:=6851432) rfl
  have h358 : Residue 3 2815313 358 2196450 := h179.sq (t:=1919438) rfl
  have h716 : Residue 3 2815313 716 1862875 := h358.sq (t:=1713625) rfl
  have h1432 : Residue 3 2815313 1432 2065549 := h716.sq (t:=1232652) rfl
  have h2864 : Residue 3 2815313 2864 1247734 := h1432.sq (t:=1515459) rfl
  have f983 : Tests 3 2815313 2815312 983 := Tests.leaf prime_983.arith (t:=2864) rfl
    (h2864.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2815312 ((f2.pair (f2.pair f2)).pair (f2.pair (f179.pair f983)))

theorem prime_2815313 : Prime 2815313 := lucas (a:=3) (k:=2815312) (by decide) rfl ord_3_2815313_2815312

theorem test_128_2815313 : Case 720719999 Allowed 2815313 128 2 := by
  have h0 := Residue.one 257 7925987287969
  have h1 : Residue 257 7925987287969 1 257 := h0.bit (t:=0) rfl
  have h3 : Residue 257 7925987287969 3 16974593 := h1.bit (t:=0) rfl
  have h7 : Residue 257 7925987287969 7 6586287315395 := h3.bit (t:=9342) rfl
  have h14 : Residue 257 7925987287969 14 1402250112629 := h7.sq (t:=5473031816084) rfl
  have h28 : Residue 257 7925987287969 28 646441614173 := h14.sq (t:=248083337372) rfl
  have h57 : Residue 257 7925987287969 57 4309046955068 := h28.bit (t:=13549970944365) rfl
  have h115 : Residue 257 7925987287969 115 6909684265749 := h57.bit (t:=602063369709851) rfl
  have h230 : Residue 257 7925987287969 230 10549594817 := h115.sq (t:=6023695839736) rfl
  have h461 : Residue 257 7925987287969 461 5306872881662 := h230.bit (t:=3608704419) rfl
  have h922 : Residue 257 7925987287969 922 736342292510 := h461.sq (t:=3553235547686) rfl
  have h1845 : Residue 257 7925987287969 1845 6058251515249 := h922.bit (t:=17580824656179) rfl
  have h3690 : Residue 257 7925987287969 3690 2007084512106 := h1845.sq (t:=4630642226455) rfl
  have h7381 : Residue 257 7925987287969 7381 4681353330429 := h3690.bit (t:=130620418597767) rfl
  have h14763 : Residue 257 7925987287969 14763 7701314731198 := h7381.bit (t:=710595731418731) rfl
  have h29526 : Residue 257 7925987287969 29526 2456249474939 := h14763.sq (t:=7483010814185) rfl
  have h59053 : Residue 257 7925987287969 59053 6530856950904 := h29526.bit (t:=195625156189697) rfl
  have h118106 : Residue 257 7925987287969 118106 6420931282942 := h59053.sq (t:=5381297113346) rfl
  have h236212 : Residue 257 7925987287969 236212 4651142403668 := h118106.sq (t:=5201668516784) rfl
  have h472425 : Residue 257 7925987287969 472425 6459804755293 := h236212.bit (t:=701453723355475) rfl
  have h944850 : Residue 257 7925987287969 944850 3107638477130 := h472425.sq (t:=5264842846751) rfl
  have h1889701 : Residue 257 7925987287969 1889701 2728308461500 := h944850.bit (t:=313141575212200) rfl
  have h3779403 : Residue 257 7925987287969 3779403 1433650422699 := h1889701.bit (t:=241360775029829) rfl
  have h7558807 : Residue 257 7925987287969 7558807 5001464340976 := h3779403.bit (t:=66644802619049) rfl
  have h15117615 : Residue 257 7925987287969 15117615 3783645391487 := h7558807.bit (t:=811099447150305) rfl
  have h30235231 : Residue 257 7925987287969 30235231 2303140847940 := h15117615.bit (t:=464195157725597) rfl
  have h60470462 : Residue 257 7925987287969 60470462 6704254066981 := h30235231.sq (t:=669248835851) rfl
  have h120940925 : Residue 257 7925987287969 120940925 2369116966912 := h60470462.bit (t:=1457406426118585) rfl
  have h241881850 : Residue 257 7925987287969 241881850 5937747747897 := h120940925.sq (t:=708140828263) rfl
  have h483763700 : Residue 257 7925987287969 483763700 6777068916900 := h241881850.sq (t:=4448259508461) rfl
  have h967527401 : Residue 257 7925987287969 967527401 1248828367333 := h483763700.bit (t:=1489236102580043) rfl
  have h1935054802 : Residue 257 7925987287969 1935054802 5069005014259 := h967527401.sq (t:=196766943270) rfl
  have h3870109605 : Residue 257 7925987287969 3870109605 1596531973165 := h1935054802.bit (t:=833153826970108) rfl
  have h7740219211 : Residue 257 7925987287969 7740219211 5967599307733 := h3870109605.bit (t:=82648503198868) rfl
  have h15480438423 : Residue 257 7925987287969 15480438423 7445681222445 := h7740219211.bit (t:=1154726311356812) rfl
  have h30960876846 : Residue 257 7925987287969 30960876846 2804685393270 := h15480438423.sq (t:=6994481173395) rfl
  have h61921753692 : Residue 257 7925987287969 61921753692 578811454729 := h30960876846.sq (t:=992464392059) rfl
  have h123843507385 : Residue 257 7925987287969 123843507385 1214788226489 := h61921753692.bit (t:=10863105226392) rfl
  have h247687014770 : Residue 257 7925987287969 247687014770 3887209167278 := h123843507385.sq (t:=186186323747) rfl
  have h495374029541 : Residue 257 7925987287969 495374029541 1372755617301 := h247687014770.bit (t:=489954298716623) rfl
  have h990748059082 : Residue 257 7925987287969 990748059082 7128610255973 := h495374029541.sq (t:=237756877012) rfl
  have h1981496118164 : Residue 257 7925987287969 1981496118164 7925987287968 := h990748059082.sq (t:=6411451638169) rfl
  have h3962992236328 : Residue 257 7925987287969 3962992236328 1 := h1981496118164.sq (t:=7925987287967) rfl
  exact early_square (a:=2815312) (i:=3962992236328) (q:=257) (m:=7925987287969) (by decide) rfl (by decide) rfl rfl h3962992236328

theorem node_128_5630625_1 : Node 720719999 26847 Allowed 128 5630625 1 :=
  leaf (split_factor (a:=2815313) (b:=2) (major (b:=2) prime_2815313 rfl test_128_2815313) (tiny (r:=2) (by decide) (by decide)))
theorem node_128_433125_13 : Node 720719999 26847 Allowed 128 433125 13 :=
  fork (r:=13) (m:=1) (a:=128) (b:=433125) Spectrum.Records.prime_13 node_1664_433125_1 node_128_5630625_1
theorem node_128_39375_143 : Node 720719999 26847 Allowed 128 39375 143 :=
  fork (r:=11) (m:=13) (a:=128) (b:=39375) Spectrum.Records.prime_11 node_1408_39375_13 node_128_433125_13
theorem node_128_5625_1001 : Node 720719999 26847 Allowed 128 5625 1001 :=
  fork (r:=7) (m:=143) (a:=128) (b:=5625) Spectrum.Records.prime_7 node_896_5625_143 node_128_39375_143
theorem node_128_1125_5005 : Node 720719999 26847 Allowed 128 1125 5005 :=
  fork (r:=5) (m:=1001) (a:=128) (b:=1125) five_prime node_640_1125_1001 node_128_5625_1001
theorem node_128_225_25025 : Node 720719999 26847 Allowed 128 225 25025 :=
  fork (r:=5) (m:=5005) (a:=128) (b:=225) five_prime node_640_225_5005 node_128_1125_5005
theorem node_128_45_125125 : Node 720719999 26847 Allowed 128 45 125125 :=
  fork (r:=5) (m:=25025) (a:=128) (b:=45) five_prime node_640_45_25025 node_128_225_25025
theorem node_128_9_625625 : Node 720719999 26847 Allowed 128 9 625625 :=
  fork (r:=5) (m:=125125) (a:=128) (b:=9) five_prime node_640_9_125125 node_128_45_125125
theorem node_128_3_1876875 : Node 720719999 26847 Allowed 128 3 1876875 :=
  fork (r:=3) (m:=625625) (a:=128) (b:=3) primeThree node_384_3_625625 node_128_9_625625
theorem node_128_1_5630625 : Node 720719999 26847 Allowed 128 1 5630625 :=
  fork (r:=3) (m:=1876875) (a:=128) (b:=1) primeThree node_384_1_1876875 node_128_3_1876875
theorem node_72000_2_5005 : Node 720719999 26847 Allowed 72000 2 5005 :=
  prune (by decide) (by decide)
theorem node_72000_10_1001 : Node 720719999 26847 Allowed 72000 10 1001 :=
  prune (by decide) (by decide)
theorem node_100800_50_143 : Node 720719999 26847 Allowed 100800 50 143 :=
  prune (by decide) (by decide)
theorem node_158400_350_13 : Node 720719999 26847 Allowed 158400 350 13 :=
  prune (by decide) (by decide)
theorem node_187200_3850_1 : Node 720719999 26847 Allowed 187200 3850 1 :=
  prune (by decide) (by decide)
theorem ord_2_50051_50050 : Order 2 50051 50050 := by
  have h0 := Residue.one 2 50051
  have h1 : Residue 2 50051 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 50051 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 50051 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 50051 12 4096 := h6.sq (t:=0) rfl
  have h24 : Residue 2 50051 24 10131 := h12.sq (t:=335) rfl
  have h48 : Residue 2 50051 48 32611 := h24.sq (t:=2050) rfl
  have h97 : Residue 2 50051 97 37397 := h48.bit (t:=42495) rfl
  have h195 : Residue 2 50051 195 21134 := h97.bit (t:=55884) rfl
  have h391 : Residue 2 50051 391 31715 := h195.bit (t:=17847) rfl
  have h782 : Residue 2 50051 782 16329 := h391.sq (t:=20096) rfl
  have h1564 : Residue 2 50051 1564 14564 := h782.sq (t:=5327) rfl
  have h3128 : Residue 2 50051 3128 44009 := h1564.sq (t:=4237) rfl
  have h6256 : Residue 2 50051 6256 18585 := h3128.sq (t:=38696) rfl
  have h12512 : Residue 2 50051 12512 274 := h6256.sq (t:=6901) rfl
  have h25025 : Residue 2 50051 25025 50050 := h12512.bit (t:=2) rfl
  have h50050 : Residue 2 50051 50050 1 := h25025.sq (t:=50049) rfl
  have f2 : Tests 2 50051 50050 2 := Tests.leaf primeTwo.arith (t:=25025) rfl
    (h25025.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 50051 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 50051 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 50051 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 50051 19 23778 := h9.bit (t:=10) rfl
  have h39 : Residue 2 50051 39 34376 := h19.bit (t:=22592) rfl
  have h78 : Residue 2 50051 78 5266 := h39.sq (t:=23610) rfl
  have h156 : Residue 2 50051 156 2502 := h78.sq (t:=554) rfl
  have h312 : Residue 2 50051 312 3629 := h156.sq (t:=125) rfl
  have h625 : Residue 2 50051 625 12456 := h312.bit (t:=526) rfl
  have h1251 : Residue 2 50051 1251 37723 := h625.bit (t:=6199) rfl
  have h2502 : Residue 2 50051 2502 24748 := h1251.sq (t:=28431) rfl
  have h5005 : Residue 2 50051 5005 28885 := h2502.bit (t:=24473) rfl
  have h10010 : Residue 2 50051 10010 43106 := h5005.sq (t:=16669) rfl
  have f5 : Tests 2 50051 50050 5 := Tests.leaf five_prime.arith (t:=10010) rfl
    (h10010.miss (by decide) (by decide) (by decide))
  have h13 : Residue 2 50051 13 8192 := h6.bit (t:=0) rfl
  have h27 : Residue 2 50051 27 30997 := h13.bit (t:=2681) rfl
  have h55 : Residue 2 50051 55 19975 := h27.bit (t:=38393) rfl
  have h111 : Residue 2 50051 111 38157 := h55.bit (t:=15943) rfl
  have h223 : Residue 2 50051 223 46220 := h111.bit (t:=58178) rfl
  have h446 : Residue 2 50051 446 11618 := h223.sq (t:=42682) rfl
  have h893 : Residue 2 50051 893 30805 := h446.bit (t:=5393) rfl
  have h1787 : Residue 2 50051 1787 12181 := h893.bit (t:=37919) rfl
  have h3575 : Residue 2 50051 3575 1143 := h1787.bit (t:=5929) rfl
  have h7150 : Residue 2 50051 7150 5123 := h3575.sq (t:=26) rfl
  have f7 : Tests 2 50051 50050 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=7150) rfl
    (h7150.miss (by decide) (by decide) (by decide))
  have h8 : Residue 2 50051 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 50051 17 30970 := h8.bit (t:=2) rfl
  have h35 : Residue 2 50051 35 27174 := h17.bit (t:=38326) rfl
  have h71 : Residue 2 50051 71 47746 := h35.bit (t:=29506) rfl
  have h142 : Residue 2 50051 142 7619 := h71.sq (t:=45547) rfl
  have h284 : Residue 2 50051 284 40052 := h142.sq (t:=1159) rfl
  have h568 : Residue 2 50051 568 28154 := h284.sq (t:=32050) rfl
  have h1137 : Residue 2 50051 1137 30109 := h568.bit (t:=31673) rfl
  have h2275 : Residue 2 50051 2275 6287 := h1137.bit (t:=36225) rfl
  have h4550 : Residue 2 50051 4550 36130 := h2275.sq (t:=789) rfl
  have f11 : Tests 2 50051 50050 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=4550) rfl
    (h4550.miss (by decide) (by decide) (by decide))
  have h7 : Residue 2 50051 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 50051 15 32768 := h7.bit (t:=0) rfl
  have h30 : Residue 2 50051 30 47772 := h15.sq (t:=21452) rfl
  have h60 : Residue 2 50051 60 38588 := h30.sq (t:=45596) rfl
  have h120 : Residue 2 50051 120 16494 := h60.sq (t:=29750) rfl
  have h240 : Residue 2 50051 240 24851 := h120.sq (t:=5435) rfl
  have h481 : Residue 2 50051 481 35875 := h240.bit (t:=24677) rfl
  have h962 : Residue 2 50051 962 4211 := h481.sq (t:=25714) rfl
  have h1925 : Residue 2 50051 1925 28934 := h962.bit (t:=708) rfl
  have h3850 : Residue 2 50051 3850 23330 := h1925.sq (t:=16726) rfl
  have f13 : Tests 2 50051 50050 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=3850) rfl
    (h3850.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h50050 ((f2.pair (f5.pair f5)).pair (f7.pair (f11.pair f13)))

theorem prime_50051 : Prime 50051 := lucas (a:=2) (k:=50050) (by decide) rfl ord_2_50051_50050

theorem test_14400_50051 : Case 720719999 Allowed 50051 14400 1 := by
  exact lower_tail (by decide)

theorem node_14400_50050_1 : Node 720719999 26847 Allowed 14400 50050 1 :=
  leaf (major (b:=1) prime_50051 rfl test_14400_50051)
theorem node_14400_3850_13 : Node 720719999 26847 Allowed 14400 3850 13 :=
  fork (r:=13) (m:=1) (a:=14400) (b:=3850) Spectrum.Records.prime_13 node_187200_3850_1 node_14400_50050_1
theorem node_14400_350_143 : Node 720719999 26847 Allowed 14400 350 143 :=
  fork (r:=11) (m:=13) (a:=14400) (b:=350) Spectrum.Records.prime_11 node_158400_350_13 node_14400_3850_13
theorem node_14400_50_1001 : Node 720719999 26847 Allowed 14400 50 1001 :=
  fork (r:=7) (m:=143) (a:=14400) (b:=50) Spectrum.Records.prime_7 node_100800_50_143 node_14400_350_143
theorem node_14400_10_5005 : Node 720719999 26847 Allowed 14400 10 5005 :=
  fork (r:=5) (m:=1001) (a:=14400) (b:=10) five_prime node_72000_10_1001 node_14400_50_1001
theorem node_14400_2_25025 : Node 720719999 26847 Allowed 14400 2 25025 :=
  fork (r:=5) (m:=5005) (a:=14400) (b:=2) five_prime node_72000_2_5005 node_14400_10_5005
theorem node_221760_250_13 : Node 720719999 26847 Allowed 221760 250 13 :=
  prune (by decide) (by decide)
theorem node_262080_2750_1 : Node 720719999 26847 Allowed 262080 2750 1 :=
  prune (by decide) (by decide)
theorem node_20160_35750_1 : Node 720719999 26847 Allowed 20160 35750 1 :=
  leaf (split_factor (a:=51) (b:=701) (tiny (r:=51) (by decide) (by decide)) (tiny (r:=701) (by decide) (by decide)))
theorem node_20160_2750_13 : Node 720719999 26847 Allowed 20160 2750 13 :=
  fork (r:=13) (m:=1) (a:=20160) (b:=2750) Spectrum.Records.prime_13 node_262080_2750_1 node_20160_35750_1
theorem node_20160_250_143 : Node 720719999 26847 Allowed 20160 250 143 :=
  fork (r:=11) (m:=13) (a:=20160) (b:=250) Spectrum.Records.prime_11 node_221760_250_13 node_20160_2750_13
theorem node_31680_1750_13 : Node 720719999 26847 Allowed 31680 1750 13 :=
  prune (by decide) (by decide)
theorem node_37440_19250_1 : Node 720719999 26847 Allowed 37440 19250 1 :=
  prune (by decide) (by decide)
theorem ord_3_83417_83416 : Order 3 83417 83416 := by
  have h0 := Residue.one 3 83417
  have h1 : Residue 3 83417 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 83417 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 83417 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 83417 10 59049 := h5.sq (t:=0) rfl
  have h20 : Residue 3 83417 20 37218 := h10.sq (t:=41799) rfl
  have h40 : Residue 3 83417 40 40239 := h20.sq (t:=16605) rfl
  have h81 : Residue 3 83417 81 76036 := h40.bit (t:=58231) rfl
  have h162 : Residue 3 83417 162 7860 := h81.sq (t:=69308) rfl
  have h325 : Residue 3 83417 325 69643 := h162.bit (t:=2221) rfl
  have h651 : Residue 3 83417 651 15037 := h325.bit (t:=174430) rfl
  have h1303 : Residue 3 83417 1303 70480 := h651.bit (t:=8131) rfl
  have h2606 : Residue 3 83417 2606 31467 := h1303.sq (t:=59549) rfl
  have h5213 : Residue 3 83417 5213 36897 := h2606.bit (t:=35610) rfl
  have h10427 : Residue 3 83417 10427 69507 := h5213.bit (t:=48960) rfl
  have h20854 : Residue 3 83417 20854 44077 := h10427.sq (t:=57916) rfl
  have h41708 : Residue 3 83417 41708 83416 := h20854.sq (t:=23289) rfl
  have h83416 : Residue 3 83417 83416 1 := h41708.sq (t:=83415) rfl
  have f2 : Tests 3 83417 83416 2 := Tests.leaf primeTwo.arith (t:=41708) rfl
    (h41708.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 83417 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 83417 8 6561 := h4.sq (t:=0) rfl
  have f10427 : Tests 3 83417 83416 10427 := Tests.leaf prime_10427.arith (t:=8) rfl
    (h8.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h83416 ((f2.pair f2).pair (f2.pair f10427))

theorem prime_83417 : Prime 83417 := lucas (a:=3) (k:=83416) (by decide) rfl ord_3_83417_83416

theorem test_2880_83417 : Case 720719999 Allowed 83417 2880 3 := by
  have h0 := Residue.one 83417 8641
  have h1 : Residue 83417 8641 1 5648 := h0.bit (t:=9) rfl
  have h2 : Residue 83417 8641 2 5973 := h1.sq (t:=3691) rfl
  have h5 : Residue 83417 8641 5 7682 := h2.bit (t:=344409871) rfl
  have h11 : Residue 83417 8641 11 2599 := h5.bit (t:=569690749) rfl
  have h22 : Residue 83417 8641 22 6180 := h11.sq (t:=781) rfl
  have h45 : Residue 83417 8641 45 216 := h22.bit (t:=368695224) rfl
  have h90 : Residue 83417 8641 90 3451 := h45.sq (t:=5) rfl
  have h180 : Residue 83417 8641 180 2103 := h90.sq (t:=1378) rfl
  have h360 : Residue 83417 8641 360 7058 := h180.sq (t:=511) rfl
  have h720 : Residue 83417 8641 720 8640 := h360.sq (t:=5764) rfl
  have h1440 : Residue 83417 8641 1440 1 := h720.sq (t:=8639) rfl
  exact early (i:=1440) (by decide) (by decide) h1440

theorem node_2880_250250_1 : Node 720719999 26847 Allowed 2880 250250 1 :=
  leaf (split_factor (a:=83417) (b:=3) (major (b:=3) prime_83417 rfl test_2880_83417) (tiny (r:=3) (by decide) (by decide)))
theorem node_2880_19250_13 : Node 720719999 26847 Allowed 2880 19250 13 :=
  fork (r:=13) (m:=1) (a:=2880) (b:=19250) Spectrum.Records.prime_13 node_37440_19250_1 node_2880_250250_1
theorem node_2880_1750_143 : Node 720719999 26847 Allowed 2880 1750 143 :=
  fork (r:=11) (m:=13) (a:=2880) (b:=1750) Spectrum.Records.prime_11 node_31680_1750_13 node_2880_19250_13
theorem node_2880_250_1001 : Node 720719999 26847 Allowed 2880 250 1001 :=
  fork (r:=7) (m:=143) (a:=2880) (b:=250) Spectrum.Records.prime_7 node_20160_250_143 node_2880_1750_143
theorem node_2880_50_5005 : Node 720719999 26847 Allowed 2880 50 5005 :=
  fork (r:=5) (m:=1001) (a:=2880) (b:=50) five_prime node_14400_50_1001 node_2880_250_1001
theorem node_2880_10_25025 : Node 720719999 26847 Allowed 2880 10 25025 :=
  fork (r:=5) (m:=5005) (a:=2880) (b:=10) five_prime node_14400_10_5005 node_2880_50_5005
theorem node_2880_2_125125 : Node 720719999 26847 Allowed 2880 2 125125 :=
  fork (r:=5) (m:=25025) (a:=2880) (b:=2) five_prime node_14400_2_25025 node_2880_10_25025
theorem node_44352_1250_13 : Node 720719999 26847 Allowed 44352 1250 13 :=
  prune (by decide) (by decide)
theorem node_52416_13750_1 : Node 720719999 26847 Allowed 52416 13750 1 :=
  prune (by decide) (by decide)
theorem node_4032_178750_1 : Node 720719999 26847 Allowed 4032 178750 1 :=
  leaf (split_factor (a:=43) (b:=4157) (tiny (r:=43) (by decide) (by decide)) (tiny (r:=4157) (by decide) (by decide)))
theorem node_4032_13750_13 : Node 720719999 26847 Allowed 4032 13750 13 :=
  fork (r:=13) (m:=1) (a:=4032) (b:=13750) Spectrum.Records.prime_13 node_52416_13750_1 node_4032_178750_1
theorem node_4032_1250_143 : Node 720719999 26847 Allowed 4032 1250 143 :=
  fork (r:=11) (m:=13) (a:=4032) (b:=1250) Spectrum.Records.prime_11 node_44352_1250_13 node_4032_13750_13
theorem node_82368_8750_1 : Node 720719999 26847 Allowed 82368 8750 1 :=
  prune (by decide) (by decide)
theorem node_6336_113750_1 : Node 720719999 26847 Allowed 6336 113750 1 :=
  leaf (split_factor (a:=297) (b:=383) (tiny (r:=297) (by decide) (by decide)) (tiny (r:=383) (by decide) (by decide)))
theorem node_6336_8750_13 : Node 720719999 26847 Allowed 6336 8750 13 :=
  fork (r:=13) (m:=1) (a:=6336) (b:=8750) Spectrum.Records.prime_13 node_82368_8750_1 node_6336_113750_1
theorem node_7488_96250_1 : Node 720719999 26847 Allowed 7488 96250 1 :=
  leaf (split_factor (a:=29) (b:=3319) (tiny (r:=29) (by decide) (by decide)) (tiny (r:=3319) (by decide) (by decide)))
theorem node_576_1251250_1 : Node 720719999 26847 Allowed 576 1251250 1 :=
  leaf (split_factor (a:=1513) (b:=827) (tiny (r:=1513) (by decide) (by decide)) (tiny (r:=827) (by decide) (by decide)))
theorem node_576_96250_13 : Node 720719999 26847 Allowed 576 96250 13 :=
  fork (r:=13) (m:=1) (a:=576) (b:=96250) Spectrum.Records.prime_13 node_7488_96250_1 node_576_1251250_1
theorem node_576_8750_143 : Node 720719999 26847 Allowed 576 8750 143 :=
  fork (r:=11) (m:=13) (a:=576) (b:=8750) Spectrum.Records.prime_11 node_6336_8750_13 node_576_96250_13
theorem node_576_1250_1001 : Node 720719999 26847 Allowed 576 1250 1001 :=
  fork (r:=7) (m:=143) (a:=576) (b:=1250) Spectrum.Records.prime_7 node_4032_1250_143 node_576_8750_143
theorem node_576_250_5005 : Node 720719999 26847 Allowed 576 250 5005 :=
  fork (r:=5) (m:=1001) (a:=576) (b:=250) five_prime node_2880_250_1001 node_576_1250_1001
theorem node_576_50_25025 : Node 720719999 26847 Allowed 576 50 25025 :=
  fork (r:=5) (m:=5005) (a:=576) (b:=50) five_prime node_2880_50_5005 node_576_250_5005
theorem node_576_10_125125 : Node 720719999 26847 Allowed 576 10 125125 :=
  fork (r:=5) (m:=25025) (a:=576) (b:=10) five_prime node_2880_10_25025 node_576_50_25025
theorem node_576_2_625625 : Node 720719999 26847 Allowed 576 2 625625 :=
  fork (r:=5) (m:=125125) (a:=576) (b:=2) five_prime node_2880_2_125125 node_576_10_125125
theorem node_120000_6_1001 : Node 720719999 26847 Allowed 120000 6 1001 :=
  prune (by decide) (by decide)
theorem node_168000_30_143 : Node 720719999 26847 Allowed 168000 30 143 :=
  prune (by decide) (by decide)
theorem node_264000_210_13 : Node 720719999 26847 Allowed 264000 210 13 :=
  prune (by decide) (by decide)
theorem node_312000_2310_1 : Node 720719999 26847 Allowed 312000 2310 1 :=
  prune (by decide) (by decide)
theorem node_24000_30030_1 : Node 720719999 26847 Allowed 24000 30030 1 :=
  leaf (split_factor (a:=59) (b:=509) (tiny (r:=59) (by decide) (by decide)) (tiny (r:=509) (by decide) (by decide)))
theorem node_24000_2310_13 : Node 720719999 26847 Allowed 24000 2310 13 :=
  fork (r:=13) (m:=1) (a:=24000) (b:=2310) Spectrum.Records.prime_13 node_312000_2310_1 node_24000_30030_1
theorem node_24000_210_143 : Node 720719999 26847 Allowed 24000 210 143 :=
  fork (r:=11) (m:=13) (a:=24000) (b:=210) Spectrum.Records.prime_11 node_264000_210_13 node_24000_2310_13
theorem node_24000_30_1001 : Node 720719999 26847 Allowed 24000 30 1001 :=
  fork (r:=7) (m:=143) (a:=24000) (b:=30) Spectrum.Records.prime_7 node_168000_30_143 node_24000_210_143
theorem node_24000_6_5005 : Node 720719999 26847 Allowed 24000 6 5005 :=
  fork (r:=5) (m:=1001) (a:=24000) (b:=6) five_prime node_120000_6_1001 node_24000_30_1001
theorem node_33600_150_143 : Node 720719999 26847 Allowed 33600 150 143 :=
  prune (by decide) (by decide)
theorem node_52800_1050_13 : Node 720719999 26847 Allowed 52800 1050 13 :=
  prune (by decide) (by decide)
theorem node_62400_11550_1 : Node 720719999 26847 Allowed 62400 11550 1 :=
  prune (by decide) (by decide)
theorem ord_6_150151_150150 : Order 6 150151 150150 := by
  have h0 := Residue.one 6 150151
  have h1 : Residue 6 150151 1 6 := h0.bit (t:=0) rfl
  have h2 : Residue 6 150151 2 36 := h1.sq (t:=0) rfl
  have h4 : Residue 6 150151 4 1296 := h2.sq (t:=0) rfl
  have h9 : Residue 6 150151 9 17579 := h4.bit (t:=67) rfl
  have h18 : Residue 6 150151 18 10483 := h9.sq (t:=2058) rfl
  have h36 : Residue 6 150151 36 132908 := h18.sq (t:=731) rfl
  have h73 : Residue 6 150151 73 132414 := h36.bit (t:=705870) rfl
  have h146 : Residue 6 150151 146 34824 := h73.sq (t:=116772) rfl
  have h293 : Residue 6 150151 293 98547 := h146.bit (t:=48459) rfl
  have h586 : Residue 6 150151 586 44831 := h293.sq (t:=64678) rfl
  have h1173 : Residue 6 150151 1173 134405 := h586.bit (t:=80311) rfl
  have h2346 : Residue 6 150151 2346 37215 := h1173.sq (t:=120310) rfl
  have h4692 : Residue 6 150151 4692 113552 := h2346.sq (t:=9223) rfl
  have h9384 : Residue 6 150151 9384 139881 := h4692.sq (t:=85873) rfl
  have h18768 : Residue 6 150151 18768 66898 := h9384.sq (t:=130313) rfl
  have h37537 : Residue 6 150151 37537 100641 := h18768.bit (t:=178833) rfl
  have h75075 : Residue 6 150151 75075 150150 := h37537.bit (t:=404736) rfl
  have h150150 : Residue 6 150151 150150 1 := h75075.sq (t:=150149) rfl
  have f2 : Tests 6 150151 150150 2 := Tests.leaf primeTwo.arith (t:=75075) rfl
    (h75075.miss (by decide) (by decide) (by decide))
  have h3 : Residue 6 150151 3 216 := h1.bit (t:=0) rfl
  have h6 : Residue 6 150151 6 46656 := h3.sq (t:=0) rfl
  have h12 : Residue 6 150151 12 43289 := h6.sq (t:=14497) rfl
  have h24 : Residue 6 150151 24 53041 := h12.sq (t:=12480) rfl
  have h48 : Residue 6 150151 48 118545 := h24.sq (t:=18736) rfl
  have h97 : Residue 6 150151 97 57949 := h48.bit (t:=561551) rfl
  have h195 : Residue 6 150151 195 57218 := h97.bit (t:=134188) rfl
  have h391 : Residue 6 150151 391 42720 := h195.bit (t:=130824) rfl
  have h782 : Residue 6 150151 782 63146 := h391.sq (t:=12154) rfl
  have h1564 : Residue 6 150151 1564 7360 := h782.sq (t:=26556) rfl
  have h3128 : Residue 6 150151 3128 115240 := h1564.sq (t:=360) rfl
  have h6256 : Residue 6 150151 6256 2254 := h3128.sq (t:=88446) rfl
  have h12512 : Residue 6 150151 12512 125533 := h6256.sq (t:=33) rfl
  have h25025 : Residue 6 150151 25025 68777 := h12512.bit (t:=629707) rfl
  have h50050 : Residue 6 150151 50050 68776 := h25025.sq (t:=31503) rfl
  have f3 : Tests 6 150151 150150 3 := Tests.leaf primeThree.arith (t:=50050) rfl
    (h50050.miss (by decide) (by decide) (by decide))
  have h7 : Residue 6 150151 7 129785 := h3.bit (t:=1) rfl
  have h14 : Residue 6 150151 14 56894 := h7.sq (t:=112181) rfl
  have h29 : Residue 6 150151 29 132170 := h14.bit (t:=129346) rfl
  have h58 : Residue 6 150151 58 41258 := h29.sq (t:=116342) rfl
  have h117 : Residue 6 150151 117 64364 := h58.bit (t:=68020) rfl
  have h234 : Residue 6 150151 234 58406 := h117.sq (t:=27590) rfl
  have h469 : Residue 6 150151 469 31753 := h234.bit (t:=136313) rfl
  have h938 : Residue 6 150151 938 139195 := h469.sq (t:=6714) rfl
  have h1876 : Residue 6 150151 1876 63287 := h938.sq (t:=129038) rfl
  have h3753 : Residue 6 150151 3753 98966 := h1876.bit (t:=160048) rfl
  have h7507 : Residue 6 150151 7507 117160 := h3753.bit (t:=391376) rfl
  have h15015 : Residue 6 150151 15015 69194 := h7507.bit (t:=548506) rfl
  have h30030 : Residue 6 150151 30030 94850 := h15015.sq (t:=31886) rfl
  have f5 : Tests 6 150151 150150 5 := Tests.leaf five_prime.arith (t:=30030) rfl
    (h30030.miss (by decide) (by decide) (by decide))
  have h5 : Residue 6 150151 5 7776 := h2.bit (t:=0) rfl
  have h10 : Residue 6 150151 10 105474 := h5.sq (t:=402) rfl
  have h20 : Residue 6 150151 20 77086 := h10.sq (t:=74090) rfl
  have h41 : Residue 6 150151 41 3275 := h20.bit (t:=237451) rfl
  have h83 : Residue 6 150151 83 89122 := h41.bit (t:=428) rfl
  have h167 : Residue 6 150151 167 109565 := h83.bit (t:=317389) rfl
  have h335 : Residue 6 150151 335 101254 := h167.bit (t:=479696) rfl
  have h670 : Residue 6 150151 670 62236 := h335.sq (t:=68280) rfl
  have h1340 : Residue 6 150151 1340 24500 := h670.sq (t:=25796) rfl
  have h2681 : Residue 6 150151 2681 128265 := h1340.bit (t:=23985) rfl
  have h5362 : Residue 6 150151 5362 15306 := h2681.sq (t:=109569) rfl
  have h10725 : Residue 6 150151 10725 78305 := h5362.bit (t:=9361) rfl
  have h21450 : Residue 6 150151 21450 106789 := h10725.sq (t:=40836) rfl
  have f7 : Tests 6 150151 150150 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=21450) rfl
    (h21450.miss (by decide) (by decide) (by decide))
  have h13 : Residue 6 150151 13 109583 := h6.bit (t:=86983) rfl
  have h26 : Residue 6 150151 26 107664 := h13.sq (t:=79975) rfl
  have h53 : Residue 6 150151 53 28931 := h26.bit (t:=463195) rfl
  have h106 : Residue 6 150151 106 61087 := h53.sq (t:=5574) rfl
  have h213 : Residue 6 150151 213 113200 := h106.bit (t:=149114) rfl
  have h426 : Residue 6 150151 426 53358 := h213.sq (t:=85342) rfl
  have h853 : Residue 6 150151 853 78016 := h426.bit (t:=113768) rfl
  have h1706 : Residue 6 150151 1706 125471 := h853.sq (t:=40535) rfl
  have h3412 : Residue 6 150151 3412 89944 := h1706.sq (t:=104847) rfl
  have h6825 : Residue 6 150151 6825 74895 := h3412.bit (t:=323271) rfl
  have h13650 : Residue 6 150151 13650 70118 := h6825.sq (t:=37357) rfl
  have f11 : Tests 6 150151 150150 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=13650) rfl
    (h13650.miss (by decide) (by decide) (by decide))
  have h11 : Residue 6 150151 11 32240 := h5.bit (t:=2416) rfl
  have h22 : Residue 6 150151 22 72378 := h11.sq (t:=6922) rfl
  have h45 : Residue 6 150151 45 40172 := h22.bit (t:=209332) rfl
  have h90 : Residue 6 150151 90 116787 := h45.sq (t:=10747) rfl
  have h180 : Residue 6 150151 180 87133 := h90.sq (t:=90836) rfl
  have h360 : Residue 6 150151 360 74676 := h180.sq (t:=50563) rfl
  have h721 : Residue 6 150151 721 131771 := h360.bit (t:=222835) rfl
  have h1443 : Residue 6 150151 1443 58051 := h721.bit (t:=693845) rfl
  have h2887 : Residue 6 150151 2887 27795 := h1443.bit (t:=134661) rfl
  have h5775 : Residue 6 150151 5775 60629 := h2887.bit (t:=30871) rfl
  have h11550 : Residue 6 150151 11550 29010 := h5775.sq (t:=24481) rfl
  have f13 : Tests 6 150151 150150 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=11550) rfl
    (h11550.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h150150 ((f2.pair (f3.pair f5)).pair ((f5.pair f7).pair (f11.pair f13)))

theorem prime_150151 : Prime 150151 := lucas (a:=6) (k:=150150) (by decide) rfl ord_6_150151_150150

theorem test_4800_150151 : Case 720719999 Allowed 150151 4800 1 := by
  have h0 := Residue.one 150151 4801
  have h1 : Residue 150151 4801 1 1320 := h0.bit (t:=31) rfl
  have h2 : Residue 150151 4801 2 4438 := h1.sq (t:=362) rfl
  have h4 : Residue 150151 4801 4 2142 := h2.sq (t:=4102) rfl
  have h9 : Residue 150151 4801 9 1398 := h4.bit (t:=143494566) rfl
  have h18 : Residue 150151 4801 18 397 := h9.sq (t:=407) rfl
  have h37 : Residue 150151 4801 37 2147 := h18.bit (t:=4929212) rfl
  have h75 : Residue 150151 4801 75 2102 := h37.bit (t:=144165257) rfl
  have h150 : Residue 150151 4801 150 1484 := h75.sq (t:=920) rfl
  have h300 : Residue 150151 4801 300 3398 := h150.sq (t:=458) rfl
  have h600 : Residue 150151 4801 600 4800 := h300.sq (t:=2404) rfl
  have h1200 : Residue 150151 4801 1200 1 := h600.sq (t:=4799) rfl
  have h2400 : Residue 150151 4801 2400 1 := h1200.sq (t:=0) rfl
  exact early (i:=2400) (by decide) (by decide) h2400

theorem node_4800_150150_1 : Node 720719999 26847 Allowed 4800 150150 1 :=
  leaf (major (b:=1) prime_150151 rfl test_4800_150151)
theorem node_4800_11550_13 : Node 720719999 26847 Allowed 4800 11550 13 :=
  fork (r:=13) (m:=1) (a:=4800) (b:=11550) Spectrum.Records.prime_13 node_62400_11550_1 node_4800_150150_1
theorem node_4800_1050_143 : Node 720719999 26847 Allowed 4800 1050 143 :=
  fork (r:=11) (m:=13) (a:=4800) (b:=1050) Spectrum.Records.prime_11 node_52800_1050_13 node_4800_11550_13
theorem node_4800_150_1001 : Node 720719999 26847 Allowed 4800 150 1001 :=
  fork (r:=7) (m:=143) (a:=4800) (b:=150) Spectrum.Records.prime_7 node_33600_150_143 node_4800_1050_143
theorem node_4800_30_5005 : Node 720719999 26847 Allowed 4800 30 5005 :=
  fork (r:=5) (m:=1001) (a:=4800) (b:=30) five_prime node_24000_30_1001 node_4800_150_1001
theorem node_4800_6_25025 : Node 720719999 26847 Allowed 4800 6 25025 :=
  fork (r:=5) (m:=5005) (a:=4800) (b:=6) five_prime node_24000_6_5005 node_4800_30_5005
theorem node_73920_750_13 : Node 720719999 26847 Allowed 73920 750 13 :=
  prune (by decide) (by decide)
theorem node_87360_8250_1 : Node 720719999 26847 Allowed 87360 8250 1 :=
  prune (by decide) (by decide)
theorem ord_3_107251_107250 : Order 3 107251 107250 := by
  have h0 := Residue.one 3 107251
  have h1 : Residue 3 107251 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 107251 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 107251 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 107251 13 92809 := h6.bit (t:=14) rfl
  have h26 : Residue 3 107251 26 75420 := h13.sq (t:=80311) rfl
  have h52 : Residue 3 107251 52 12364 := h26.sq (t:=53036) rfl
  have h104 : Residue 3 107251 104 35821 := h52.sq (t:=1425) rfl
  have h209 : Residue 3 107251 209 86482 := h104.bit (t:=35891) rfl
  have h418 : Residue 3 107251 418 95090 := h209.sq (t:=69734) rfl
  have h837 : Residue 3 107251 837 79627 := h418.bit (t:=252923) rfl
  have h1675 : Residue 3 107251 1675 90784 := h837.bit (t:=177353) rfl
  have h3351 : Residue 3 107251 3351 94683 := h1675.bit (t:=230535) rfl
  have h6703 : Residue 3 107251 6703 28954 := h3351.bit (t:=250763) rfl
  have h13406 : Residue 3 107251 13406 60300 := h6703.sq (t:=7816) rfl
  have h26812 : Residue 3 107251 26812 66598 := h13406.sq (t:=33902) rfl
  have h53625 : Residue 3 107251 53625 107250 := h26812.bit (t:=124062) rfl
  have h107250 : Residue 3 107251 107250 1 := h53625.sq (t:=107249) rfl
  have f2 : Tests 3 107251 107250 2 := Tests.leaf primeTwo.arith (t:=53625) rfl
    (h53625.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 107251 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 107251 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 107251 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 107251 17 9959 := h8.bit (t:=1204) rfl
  have h34 : Residue 3 107251 34 81757 := h17.sq (t:=924) rfl
  have h69 : Residue 3 107251 69 8928 := h34.bit (t:=186969) rfl
  have h139 : Residue 3 107251 139 65073 := h69.bit (t:=2229) rfl
  have h279 : Residue 3 107251 279 34041 := h139.bit (t:=118446) rfl
  have h558 : Residue 3 107251 558 49877 := h279.sq (t:=10804) rfl
  have h1117 : Residue 3 107251 1117 84552 := h558.bit (t:=69585) rfl
  have h2234 : Residue 3 107251 2234 10797 := h1117.sq (t:=66657) rfl
  have h4468 : Residue 3 107251 4468 100623 := h2234.sq (t:=1086) rfl
  have h8937 : Residue 3 107251 8937 86924 := h4468.bit (t:=283213) rfl
  have h17875 : Residue 3 107251 17875 60980 := h8937.bit (t:=211348) rfl
  have h35750 : Residue 3 107251 35750 60979 := h17875.sq (t:=34671) rfl
  have f3 : Tests 3 107251 107250 3 := Tests.leaf primeThree.arith (t:=35750) rfl
    (h35750.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 107251 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 107251 10 59049 := h5.sq (t:=0) rfl
  have h20 : Residue 3 107251 20 54391 := h10.sq (t:=32510) rfl
  have h41 : Residue 3 107251 41 15142 := h20.bit (t:=82751) rfl
  have h83 : Residue 3 107251 83 39829 := h41.bit (t:=6413) rfl
  have h167 : Residue 3 107251 167 106351 := h83.bit (t:=44372) rfl
  have h335 : Residue 3 107251 335 70478 := h167.bit (t:=316375) rfl
  have h670 : Residue 3 107251 670 32921 := h335.sq (t:=46313) rfl
  have h1340 : Residue 3 107251 1340 20886 := h670.sq (t:=10105) rfl
  have h2681 : Residue 3 107251 2681 105537 := h1340.bit (t:=12201) rfl
  have h5362 : Residue 3 107251 5362 42019 := h2681.sq (t:=103850) rfl
  have h10725 : Residue 3 107251 10725 91197 := h5362.bit (t:=49386) rfl
  have h21450 : Residue 3 107251 21450 6763 := h10725.sq (t:=77546) rfl
  have f5 : Tests 3 107251 107250 5 := Tests.leaf five_prime.arith (t:=21450) rfl
    (h21450.miss (by decide) (by decide) (by decide))
  have h9 : Residue 3 107251 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 107251 19 89631 := h9.bit (t:=10836) rfl
  have h38 : Residue 3 107251 38 80006 := h19.sq (t:=74905) rfl
  have h76 : Residue 3 107251 76 5854 := h38.sq (t:=59682) rfl
  have h152 : Residue 3 107251 152 56247 := h76.sq (t:=319) rfl
  have h304 : Residue 3 107251 304 35011 := h152.sq (t:=29498) rfl
  have h609 : Residue 3 107251 609 102577 := h304.bit (t:=34286) rfl
  have h1218 : Residue 3 107251 1218 74323 := h609.sq (t:=98106) rfl
  have h2437 : Residue 3 107251 2437 51224 := h1218.bit (t:=154513) rfl
  have h4875 : Residue 3 107251 4875 7383 := h2437.bit (t:=73395) rfl
  have h9750 : Residue 3 107251 9750 25181 := h4875.sq (t:=508) rfl
  have f11 : Tests 3 107251 107250 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=9750) rfl
    (h9750.miss (by decide) (by decide) (by decide))
  have h16 : Residue 3 107251 16 39070 := h8.sq (t:=401) rfl
  have h32 : Residue 3 107251 32 68668 := h16.sq (t:=14232) rfl
  have h64 : Residue 3 107251 64 4009 := h32.sq (t:=43965) rfl
  have h128 : Residue 3 107251 128 91682 := h64.sq (t:=149) rfl
  have h257 : Residue 3 107251 257 19503 := h128.bit (t:=235119) rfl
  have h515 : Residue 3 107251 515 57638 := h257.bit (t:=10639) rfl
  have h1031 : Residue 3 107251 1031 10706 := h515.bit (t:=92926) rfl
  have h2062 : Residue 3 107251 2062 74368 := h1031.sq (t:=1068) rfl
  have h4125 : Residue 3 107251 4125 68572 := h2062.bit (t:=154700) rfl
  have h8250 : Residue 3 107251 8250 20842 := h4125.sq (t:=43842) rfl
  have f13 : Tests 3 107251 107250 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=8250) rfl
    (h8250.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h107250 ((f2.pair (f3.pair f5)).pair ((f5.pair f5).pair (f11.pair f13)))

theorem prime_107251 : Prime 107251 := lucas (a:=3) (k:=107250) (by decide) rfl ord_3_107251_107250

theorem test_6720_107251 : Case 720719999 Allowed 107251 6720 1 := by
  exact composite_q (nonprime (a:=11) (b:=611) (by decide) (by decide) rfl)

theorem node_6720_107250_1 : Node 720719999 26847 Allowed 6720 107250 1 :=
  leaf (major (b:=1) prime_107251 rfl test_6720_107251)
theorem node_6720_8250_13 : Node 720719999 26847 Allowed 6720 8250 13 :=
  fork (r:=13) (m:=1) (a:=6720) (b:=8250) Spectrum.Records.prime_13 node_87360_8250_1 node_6720_107250_1
theorem node_6720_750_143 : Node 720719999 26847 Allowed 6720 750 143 :=
  fork (r:=11) (m:=13) (a:=6720) (b:=750) Spectrum.Records.prime_11 node_73920_750_13 node_6720_8250_13
theorem node_137280_5250_1 : Node 720719999 26847 Allowed 137280 5250 1 :=
  prune (by decide) (by decide)
theorem node_10560_68250_1 : Node 720719999 26847 Allowed 10560 68250 1 :=
  leaf (split_factor (a:=131) (b:=521) (tiny (r:=131) (by decide) (by decide)) (tiny (r:=521) (by decide) (by decide)))
theorem node_10560_5250_13 : Node 720719999 26847 Allowed 10560 5250 13 :=
  fork (r:=13) (m:=1) (a:=10560) (b:=5250) Spectrum.Records.prime_13 node_137280_5250_1 node_10560_68250_1
theorem ord_6_57751_57750 : Order 6 57751 57750 := by
  have h0 := Residue.one 6 57751
  have h1 : Residue 6 57751 1 6 := h0.bit (t:=0) rfl
  have h3 : Residue 6 57751 3 216 := h1.bit (t:=0) rfl
  have h7 : Residue 6 57751 7 48932 := h3.bit (t:=4) rfl
  have h14 : Residue 6 57751 14 41915 := h7.sq (t:=41459) rfl
  have h28 : Residue 6 57751 28 24054 := h14.sq (t:=30421) rfl
  have h56 : Residue 6 57751 56 45398 := h28.sq (t:=10018) rfl
  have h112 : Residue 6 57751 112 18467 := h56.sq (t:=35687) rfl
  have h225 : Residue 6 57751 225 4853 := h112.bit (t:=35431) rfl
  have h451 : Residue 6 57751 451 50708 := h225.bit (t:=2446) rfl
  have h902 : Residue 6 57751 902 53491 := h451.sq (t:=44523) rfl
  have h1804 : Residue 6 57751 1804 13786 := h902.sq (t:=49545) rfl
  have h3609 : Residue 6 57751 3609 29281 := h1804.bit (t:=19745) rfl
  have h7218 : Residue 6 57751 7218 5615 := h3609.sq (t:=14846) rfl
  have h14437 : Residue 6 57751 14437 34825 := h7218.bit (t:=3275) rfl
  have h28875 : Residue 6 57751 28875 57750 := h14437.bit (t:=126000) rfl
  have h57750 : Residue 6 57751 57750 1 := h28875.sq (t:=57749) rfl
  have f2 : Tests 6 57751 57750 2 := Tests.leaf primeTwo.arith (t:=28875) rfl
    (h28875.miss (by decide) (by decide) (by decide))
  have h2 : Residue 6 57751 2 36 := h1.sq (t:=0) rfl
  have h4 : Residue 6 57751 4 1296 := h2.sq (t:=0) rfl
  have h9 : Residue 6 57751 9 29022 := h4.bit (t:=174) rfl
  have h18 : Residue 6 57751 18 35900 := h9.sq (t:=14584) rfl
  have h37 : Residue 6 57751 37 1100 := h18.bit (t:=133900) rfl
  have h75 : Residue 6 57751 75 41125 := h37.bit (t:=125) rfl
  have h150 : Residue 6 57751 150 27590 := h75.sq (t:=29285) rfl
  have h300 : Residue 6 57751 300 49920 := h150.sq (t:=13180) rfl
  have h601 : Residue 6 57751 601 15745 := h300.bit (t:=258905) rfl
  have h1203 : Residue 6 57751 1203 53145 := h601.bit (t:=25755) rfl
  have h2406 : Residue 6 57751 2406 20619 := h1203.sq (t:=48906) rfl
  have h4812 : Residue 6 57751 4812 38050 := h2406.sq (t:=7361) rfl
  have h9625 : Residue 6 57751 9625 25082 := h4812.bit (t:=150418) rfl
  have h19250 : Residue 6 57751 19250 25081 := h9625.sq (t:=10893) rfl
  have f3 : Tests 6 57751 57750 3 := Tests.leaf primeThree.arith (t:=19250) rfl
    (h19250.miss (by decide) (by decide) (by decide))
  have h5 : Residue 6 57751 5 7776 := h2.bit (t:=0) rfl
  have h11 : Residue 6 57751 11 5274 := h5.bit (t:=6282) rfl
  have h22 : Residue 6 57751 22 36845 := h11.sq (t:=481) rfl
  have h45 : Residue 6 57751 45 7608 := h22.bit (t:=141042) rfl
  have h90 : Residue 6 57751 90 15162 := h45.sq (t:=1002) rfl
  have h180 : Residue 6 57751 180 37264 := h90.sq (t:=3980) rfl
  have h360 : Residue 6 57751 360 40652 := h180.sq (t:=24044) rfl
  have h721 : Residue 6 57751 721 10430 := h360.bit (t:=171694) rfl
  have h1443 : Residue 6 57751 1443 7598 := h721.bit (t:=11302) rfl
  have h2887 : Residue 6 57751 2887 44877 := h1443.bit (t:=5997) rfl
  have h5775 : Residue 6 57751 5775 24787 := h2887.bit (t:=209237) rfl
  have h11550 : Residue 6 57751 11550 40231 := h5775.sq (t:=10638) rfl
  have f5 : Tests 6 57751 57750 5 := Tests.leaf five_prime.arith (t:=11550) rfl
    (h11550.miss (by decide) (by decide) (by decide))
  have h8 : Residue 6 57751 8 4837 := h4.sq (t:=29) rfl
  have h16 : Residue 6 57751 16 7414 := h8.sq (t:=405) rfl
  have h32 : Residue 6 57751 32 46195 := h16.sq (t:=951) rfl
  have h64 : Residue 6 57751 64 20824 := h32.sq (t:=36951) rfl
  have h128 : Residue 6 57751 128 44468 := h64.sq (t:=7508) rfl
  have h257 : Residue 6 57751 257 52704 := h128.bit (t:=205440) rfl
  have h515 : Residue 6 57751 515 24108 := h257.bit (t:=288588) rfl
  have h1031 : Residue 6 57751 1031 53102 := h515.bit (t:=60382) rfl
  have h2062 : Residue 6 57751 2062 14327 := h1031.sq (t:=48827) rfl
  have h4125 : Residue 6 57751 4125 37499 := h2062.bit (t:=21325) rfl
  have h8250 : Residue 6 57751 8250 53653 := h4125.sq (t:=24348) rfl
  have f7 : Tests 6 57751 57750 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=8250) rfl
    (h8250.miss (by decide) (by decide) (by decide))
  have h10 : Residue 6 57751 10 879 := h5.sq (t:=1047) rfl
  have h20 : Residue 6 57751 20 21878 := h10.sq (t:=13) rfl
  have h41 : Residue 6 57751 41 39576 := h20.bit (t:=49728) rfl
  have h82 : Residue 6 57751 82 52656 := h41.sq (t:=27120) rfl
  have h164 : Residue 6 57751 164 28826 := h82.sq (t:=48010) rfl
  have h328 : Residue 6 57751 328 16888 := h164.sq (t:=14388) rfl
  have h656 : Residue 6 57751 656 30106 := h328.sq (t:=4938) rfl
  have h1312 : Residue 6 57751 1312 27042 := h656.sq (t:=15694) rfl
  have h2625 : Residue 6 57751 2625 44110 := h1312.bit (t:=75974) rfl
  have h5250 : Residue 6 57751 5250 3159 := h2625.sq (t:=33691) rfl
  have f11 : Tests 6 57751 57750 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=5250) rfl
    (h5250.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h57750 ((f2.pair (f3.pair f5)).pair ((f5.pair f5).pair (f7.pair f11)))

theorem prime_57751 : Prime 57751 := lucas (a:=6) (k:=57750) (by decide) rfl ord_6_57751_57750

theorem test_12480_57751 : Case 720719999 Allowed 57751 12480 1 := by
  exact composite_q (nonprime (a:=7) (b:=1783) (by decide) (by decide) rfl)

theorem node_12480_57750_1 : Node 720719999 26847 Allowed 12480 57750 1 :=
  leaf (major (b:=1) prime_57751 rfl test_12480_57751)
theorem node_960_750750_1 : Node 720719999 26847 Allowed 960 750750 1 :=
  leaf (split_factor (a:=41) (b:=18311) (tiny (r:=41) (by decide) (by decide)) (tiny (r:=18311) (by decide) (by decide)))
theorem node_960_57750_13 : Node 720719999 26847 Allowed 960 57750 13 :=
  fork (r:=13) (m:=1) (a:=960) (b:=57750) Spectrum.Records.prime_13 node_12480_57750_1 node_960_750750_1
theorem node_960_5250_143 : Node 720719999 26847 Allowed 960 5250 143 :=
  fork (r:=11) (m:=13) (a:=960) (b:=5250) Spectrum.Records.prime_11 node_10560_5250_13 node_960_57750_13
theorem node_960_750_1001 : Node 720719999 26847 Allowed 960 750 1001 :=
  fork (r:=7) (m:=143) (a:=960) (b:=750) Spectrum.Records.prime_7 node_6720_750_143 node_960_5250_143
theorem node_960_150_5005 : Node 720719999 26847 Allowed 960 150 5005 :=
  fork (r:=5) (m:=1001) (a:=960) (b:=150) five_prime node_4800_150_1001 node_960_750_1001
theorem node_960_30_25025 : Node 720719999 26847 Allowed 960 30 25025 :=
  fork (r:=5) (m:=5005) (a:=960) (b:=30) five_prime node_4800_30_5005 node_960_150_5005
theorem node_960_6_125125 : Node 720719999 26847 Allowed 960 6 125125 :=
  fork (r:=5) (m:=25025) (a:=960) (b:=6) five_prime node_4800_6_25025 node_960_30_25025
theorem node_192192_3750_1 : Node 720719999 26847 Allowed 192192 3750 1 :=
  prune (by decide) (by decide)
theorem ord_3_48751_48750 : Order 3 48751 48750 := by
  have h0 := Residue.one 3 48751
  have h1 : Residue 3 48751 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 48751 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 48751 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 48751 11 30894 := h5.bit (t:=3) rfl
  have h23 : Residue 3 48751 23 25225 := h11.bit (t:=58733) rfl
  have h47 : Residue 3 48751 47 7719 := h23.bit (t:=39156) rfl
  have h95 : Residue 3 48751 95 27717 := h47.bit (t:=3666) rfl
  have h190 : Residue 3 48751 190 13831 := h95.sq (t:=15758) rfl
  have h380 : Residue 3 48751 380 46388 := h190.sq (t:=3923) rfl
  have h761 : Residue 3 48751 761 29714 := h380.bit (t:=132418) rfl
  have h1523 : Residue 3 48751 1523 26056 := h761.bit (t:=54332) rfl
  have h3046 : Residue 3 48751 3046 8710 := h1523.sq (t:=13926) rfl
  have h6093 : Residue 3 48751 6093 22632 := h3046.bit (t:=4668) rfl
  have h12187 : Residue 3 48751 12187 39503 := h6093.bit (t:=31519) rfl
  have h24375 : Residue 3 48751 24375 48750 := h12187.bit (t:=96027) rfl
  have h48750 : Residue 3 48751 48750 1 := h24375.sq (t:=48749) rfl
  have f2 : Tests 3 48751 48750 2 := Tests.leaf primeTwo.arith (t:=24375) rfl
    (h24375.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 48751 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 48751 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 48751 15 16113 := h7.bit (t:=294) rfl
  have h31 : Residue 3 48751 31 40331 := h15.bit (t:=15976) rfl
  have h63 : Residue 3 48751 63 37338 := h31.bit (t:=100095) rfl
  have h126 : Residue 3 48751 126 42648 := h63.sq (t:=28596) rfl
  have h253 : Residue 3 48751 253 2535 := h126.bit (t:=111927) rfl
  have h507 : Residue 3 48751 507 22030 := h253.bit (t:=395) rfl
  have h1015 : Residue 3 48751 1015 14085 := h507.bit (t:=29865) rfl
  have h2031 : Residue 3 48751 2031 9467 := h1015.bit (t:=12208) rfl
  have h4062 : Residue 3 48751 4062 19751 := h2031.sq (t:=1838) rfl
  have h8125 : Residue 3 48751 8125 38248 := h4062.bit (t:=24005) rfl
  have h16250 : Residue 3 48751 16250 38247 := h8125.sq (t:=30007) rfl
  have f3 : Tests 3 48751 48750 3 := Tests.leaf primeThree.arith (t:=16250) rfl
    (h16250.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 48751 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 48751 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 48751 19 37627 := h9.bit (t:=23840) rfl
  have h38 : Residue 3 48751 38 13338 := h19.sq (t:=29041) rfl
  have h76 : Residue 3 48751 76 9845 := h38.sq (t:=3649) rfl
  have h152 : Residue 3 48751 152 7037 := h76.sq (t:=1988) rfl
  have h304 : Residue 3 48751 304 37104 := h152.sq (t:=1015) rfl
  have h609 : Residue 3 48751 609 33230 := h304.bit (t:=84718) rfl
  have h1218 : Residue 3 48751 1218 22750 := h609.sq (t:=22650) rfl
  have h2437 : Residue 3 48751 2437 16901 := h1218.bit (t:=31849) rfl
  have h4875 : Residue 3 48751 4875 35076 := h2437.bit (t:=17577) rfl
  have h9750 : Residue 3 48751 9750 45540 := h4875.sq (t:=25236) rfl
  have f5 : Tests 3 48751 48750 5 := Tests.leaf five_prime.arith (t:=9750) rfl
    (h9750.miss (by decide) (by decide) (by decide))
  have h14 : Residue 3 48751 14 5371 := h7.sq (t:=98) rfl
  have h29 : Residue 3 48751 29 9898 := h14.bit (t:=1775) rfl
  have h58 : Residue 3 48751 58 29645 := h29.sq (t:=2009) rfl
  have h117 : Residue 3 48751 117 23995 := h58.bit (t:=54080) rfl
  have h234 : Residue 3 48751 234 10715 := h117.sq (t:=11810) rfl
  have h468 : Residue 3 48751 468 2620 := h234.sq (t:=2355) rfl
  have h937 : Residue 3 48751 937 20278 := h468.bit (t:=422) rfl
  have h1875 : Residue 3 48751 1875 45299 := h937.bit (t:=25303) rfl
  have h3750 : Residue 3 48751 3750 21060 := h1875.sq (t:=42091) rfl
  have f13 : Tests 3 48751 48750 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=3750) rfl
    (h3750.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h48750 ((f2.pair (f3.pair f5)).pair ((f5.pair f5).pair (f5.pair f13)))

theorem prime_48751 : Prime 48751 := lucas (a:=3) (k:=48750) (by decide) rfl ord_3_48751_48750

theorem test_14784_48751 : Case 720719999 Allowed 48751 14784 1 := by
  exact lower_tail (by decide)

theorem node_14784_48750_1 : Node 720719999 26847 Allowed 14784 48750 1 :=
  leaf (major (b:=1) prime_48751 rfl test_14784_48751)
theorem node_14784_3750_13 : Node 720719999 26847 Allowed 14784 3750 13 :=
  fork (r:=13) (m:=1) (a:=14784) (b:=3750) Spectrum.Records.prime_13 node_192192_3750_1 node_14784_48750_1
theorem node_17472_41250_1 : Node 720719999 26847 Allowed 17472 41250 1 :=
  leaf (split_factor (a:=497) (b:=83) (tiny (r:=497) (by decide) (by decide)) (tiny (r:=83) (by decide) (by decide)))
theorem node_1344_536250_1 : Node 720719999 26847 Allowed 1344 536250 1 :=
  leaf (split_factor (a:=3599) (b:=149) (tiny (r:=3599) (by decide) (by decide)) (tiny (r:=149) (by decide) (by decide)))
theorem node_1344_41250_13 : Node 720719999 26847 Allowed 1344 41250 13 :=
  fork (r:=13) (m:=1) (a:=1344) (b:=41250) Spectrum.Records.prime_13 node_17472_41250_1 node_1344_536250_1
theorem node_1344_3750_143 : Node 720719999 26847 Allowed 1344 3750 143 :=
  fork (r:=11) (m:=13) (a:=1344) (b:=3750) Spectrum.Records.prime_11 node_14784_3750_13 node_1344_41250_13
theorem node_27456_26250_1 : Node 720719999 26847 Allowed 27456 26250 1 :=
  prune (by decide) (by decide)
theorem node_2112_341250_1 : Node 720719999 26847 Allowed 2112 341250 1 :=
  leaf (split_factor (a:=851) (b:=401) (tiny (r:=851) (by decide) (by decide)) (tiny (r:=401) (by decide) (by decide)))
theorem node_2112_26250_13 : Node 720719999 26847 Allowed 2112 26250 13 :=
  fork (r:=13) (m:=1) (a:=2112) (b:=26250) Spectrum.Records.prime_13 node_27456_26250_1 node_2112_341250_1
theorem ord_3_288751_288750 : Order 3 288751 288750 := by
  have h0 := Residue.one 3 288751
  have h1 : Residue 3 288751 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 288751 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 288751 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 288751 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 288751 17 68466 := h8.bit (t:=447) rfl
  have h35 : Residue 3 288751 35 28266 := h17.bit (t:=48702) rfl
  have h70 : Residue 3 288751 70 281490 := h35.sq (t:=2766) rfl
  have h140 : Residue 3 288751 140 169439 := h70.sq (t:=274411) rfl
  have h281 : Residue 3 288751 281 75883 := h140.bit (t:=298280) rfl
  have h563 : Residue 3 288751 563 160492 := h281.bit (t:=59825) rfl
  have h1127 : Residue 3 288751 1127 102331 := h563.bit (t:=267611) rfl
  have h2255 : Residue 3 288751 2255 235638 := h1127.bit (t:=108795) rfl
  have h4511 : Residue 3 288751 4511 257999 := h2255.bit (t:=576883) rfl
  have h9023 : Residue 3 288751 9023 77937 := h4511.bit (t:=691566) rfl
  have h18046 : Residue 3 288751 18046 9933 := h9023.sq (t:=21036) rfl
  have h36093 : Residue 3 288751 36093 23692 := h18046.bit (t:=1025) rfl
  have h72187 : Residue 3 288751 72187 225511 := h36093.bit (t:=5831) rfl
  have h144375 : Residue 3 288751 144375 288750 := h72187.bit (t:=528363) rfl
  have h288750 : Residue 3 288751 288750 1 := h144375.sq (t:=288749) rfl
  have f2 : Tests 3 288751 288750 2 := Tests.leaf primeTwo.arith (t:=144375) rfl
    (h144375.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 288751 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 288751 11 177147 := h5.bit (t:=0) rfl
  have h23 : Residue 3 288751 23 246542 := h11.bit (t:=326035) rfl
  have h46 : Residue 3 288751 46 6011 := h23.sq (t:=210503) rfl
  have h93 : Residue 3 288751 93 114738 := h46.bit (t:=375) rfl
  have h187 : Residue 3 288751 187 219156 := h93.bit (t:=136776) rfl
  have h375 : Residue 3 288751 375 153004 := h187.bit (t:=499004) rfl
  have h751 : Residue 3 288751 751 76326 := h375.bit (t:=243222) rfl
  have h1503 : Residue 3 288751 1503 31802 := h751.bit (t:=60526) rfl
  have h3007 : Residue 3 288751 3007 194855 := h1503.bit (t:=10507) rfl
  have h6015 : Residue 3 288751 6015 73599 := h3007.bit (t:=394476) rfl
  have h12031 : Residue 3 288751 12031 109625 := h6015.bit (t:=56278) rfl
  have h24062 : Residue 3 288751 24062 112756 := h12031.sq (t:=41619) rfl
  have h48125 : Residue 3 288751 48125 49516 := h24062.bit (t:=132092) rfl
  have h96250 : Residue 3 288751 96250 49515 := h48125.sq (t:=8491) rfl
  have f3 : Tests 3 288751 288750 3 := Tests.leaf primeThree.arith (t:=96250) rfl
    (h96250.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 288751 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 288751 7 2187 := h3.bit (t:=0) rfl
  have h14 : Residue 3 288751 14 162953 := h7.sq (t:=16) rfl
  have h28 : Residue 3 288751 28 138249 := h14.sq (t:=91960) rfl
  have h56 : Residue 3 288751 56 68560 := h28.sq (t:=66191) rfl
  have h112 : Residue 3 288751 112 184822 := h56.sq (t:=16278) rfl
  have h225 : Residue 3 288751 225 73903 := h112.bit (t:=354899) rfl
  have h451 : Residue 3 288751 451 73483 := h225.bit (t:=56744) rfl
  have h902 : Residue 3 288751 902 107589 := h451.sq (t:=18700) rfl
  have h1804 : Residue 3 288751 1804 231584 := h902.sq (t:=40087) rfl
  have h3609 : Residue 3 288751 3609 234964 := h1804.bit (t:=557204) rfl
  have h7218 : Residue 3 288751 7218 45100 := h3609.sq (t:=191196) rfl
  have h14437 : Residue 3 288751 14437 143868 := h7218.bit (t:=21132) rfl
  have h28875 : Residue 3 288751 28875 122979 := h14437.bit (t:=215043) rfl
  have h57750 : Residue 3 288751 57750 212065 := h28875.sq (t:=52376) rfl
  have f5 : Tests 3 288751 288750 5 := Tests.leaf five_prime.arith (t:=57750) rfl
    (h57750.miss (by decide) (by decide) (by decide))
  have h10 : Residue 3 288751 10 59049 := h5.sq (t:=0) rfl
  have h20 : Residue 3 288751 20 116076 := h10.sq (t:=12075) rfl
  have h40 : Residue 3 288751 40 227365 := h20.sq (t:=46661) rfl
  have h80 : Residue 3 288751 80 40446 := h40.sq (t:=179029) rfl
  have h161 : Residue 3 288751 161 24752 := h80.bit (t:=16996) rfl
  have h322 : Residue 3 288751 322 220633 := h161.sq (t:=2121) rfl
  have h644 : Residue 3 288751 644 122105 := h322.sq (t:=168584) rfl
  have h1289 : Residue 3 288751 1289 208171 := h644.bit (t:=154904) rfl
  have h2578 : Residue 3 288751 2578 281414 := h1289.sq (t:=150077) rfl
  have h5156 : Residue 3 288751 5156 123883 := h2578.sq (t:=274263) rfl
  have h10312 : Residue 3 288751 10312 170790 := h5156.sq (t:=53149) rfl
  have h20625 : Residue 3 288751 20625 237995 := h10312.bit (t:=303055) rfl
  have h41250 : Residue 3 288751 41250 223865 := h20625.sq (t:=196160) rfl
  have f7 : Tests 3 288751 288750 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=41250) rfl
    (h41250.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 288751 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 288751 12 242690 := h6.sq (t:=1) rfl
  have h25 : Residue 3 288751 25 197621 := h12.bit (t:=611929) rfl
  have h51 : Residue 3 288751 51 16918 := h25.bit (t:=405755) rfl
  have h102 : Residue 3 288751 102 66483 := h51.sq (t:=991) rfl
  have h205 : Residue 3 288751 205 233196 := h102.bit (t:=45921) rfl
  have h410 : Residue 3 288751 410 187337 := h205.sq (t:=188329) rfl
  have h820 : Residue 3 288751 820 66278 := h410.sq (t:=121541) rfl
  have h1640 : Residue 3 288751 1640 4321 := h820.sq (t:=15213) rfl
  have h3281 : Residue 3 288751 3281 284180 := h1640.bit (t:=193) rfl
  have h6562 : Residue 3 288751 6562 103969 := h3281.sq (t:=279681) rfl
  have h13125 : Residue 3 288751 13125 189077 := h6562.bit (t:=112306) rfl
  have h26250 : Residue 3 288751 26250 139370 := h13125.sq (t:=123809) rfl
  have f11 : Tests 3 288751 288750 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=26250) rfl
    (h26250.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h288750 (((f2.pair f3).pair (f5.pair f5)).pair ((f5.pair f5).pair (f7.pair f11)))

theorem prime_288751 : Prime 288751 := lucas (a:=3) (k:=288750) (by decide) rfl ord_3_288751_288750

theorem test_2496_288751 : Case 720719999 Allowed 288751 2496 1 := by
  exact composite_q (nonprime (a:=11) (b:=227) (by decide) (by decide) rfl)

theorem node_2496_288750_1 : Node 720719999 26847 Allowed 2496 288750 1 :=
  leaf (major (b:=1) prime_288751 rfl test_2496_288751)
theorem ord_6_3753751_3753750 : Order 6 3753751 3753750 := by
  have h0 := Residue.one 6 3753751
  have h1 : Residue 6 3753751 1 6 := h0.bit (t:=0) rfl
  have h3 : Residue 6 3753751 3 216 := h1.bit (t:=0) rfl
  have h7 : Residue 6 3753751 7 279936 := h3.bit (t:=0) rfl
  have h14 : Residue 6 3753751 14 858220 := h7.sq (t:=20876) rfl
  have h28 : Residue 6 3753751 28 3069686 := h14.sq (t:=196214) rfl
  have h57 : Residue 6 3753751 57 2686137 := h28.bit (t:=15061689) rfl
  have h114 : Residue 6 3753751 114 3191854 := h57.sq (t:=1922165) rfl
  have h229 : Residue 6 3753751 229 1451994 := h114.bit (t:=16284402) rfl
  have h458 : Residue 6 3753751 458 3588139 := h229.sq (t:=561647) rfl
  have h916 : Residue 6 3753751 916 2429738 := h458.sq (t:=3429833) rfl
  have h1832 : Residue 6 3753751 1832 1199667 := h916.sq (t:=1572727) rfl
  have h3665 : Residue 6 3753751 3665 1589914 := h1832.bit (t:=2300420) rfl
  have h7331 : Residue 6 3753751 7331 3323896 := h3665.bit (t:=4040480) rfl
  have h14663 : Residue 6 3753751 14663 337055 := h7331.bit (t:=17659591) rfl
  have h29326 : Residue 6 3753751 29326 2552761 := h14663.sq (t:=30264) rfl
  have h58652 : Residue 6 3753751 58652 1912101 := h29326.sq (t:=1736020) rfl
  have h117304 : Residue 6 3753751 117304 3036458 := h58652.sq (t:=973993) rfl
  have h234609 : Residue 6 3753751 234609 694702 := h117304.bit (t:=14737382) rfl
  have h469218 : Residue 6 3753751 469218 2363987 := h234609.sq (t:=128567) rfl
  have h938437 : Residue 6 3753751 938437 1184454 := h469218.bit (t:=8932560) rfl
  have h1876875 : Residue 6 3753751 1876875 3753750 := h938437.bit (t:=2242446) rfl
  have h3753750 : Residue 6 3753751 3753750 1 := h1876875.sq (t:=3753749) rfl
  have f2 : Tests 6 3753751 3753750 2 := Tests.leaf primeTwo.arith (t:=1876875) rfl
    (h1876875.miss (by decide) (by decide) (by decide))
  have h2 : Residue 6 3753751 2 36 := h1.sq (t:=0) rfl
  have h4 : Residue 6 3753751 4 1296 := h2.sq (t:=0) rfl
  have h9 : Residue 6 3753751 9 2570194 := h4.bit (t:=2) rfl
  have h19 : Residue 6 3753751 19 3103193 := h9.bit (t:=10558873) rfl
  have h38 : Residue 6 3753751 38 1547367 := h19.sq (t:=2565382) rfl
  have h76 : Residue 6 3753751 76 3296086 := h38.sq (t:=637853) rfl
  have h152 : Residue 6 3753751 152 1700176 := h76.sq (t:=2894220) rfl
  have h305 : Residue 6 3753751 305 3459271 := h152.bit (t:=4620335) rfl
  have h610 : Residue 6 3753751 610 3068549 := h305.sq (t:=3187892) rfl
  have h1221 : Residue 6 3753751 1221 739372 := h610.bit (t:=15050534) rfl
  have h2443 : Residue 6 3753751 2443 1856255 := h1221.bit (t:=873799) rfl
  have h4887 : Residue 6 3753751 4887 556317 := h2443.bit (t:=5507583) rfl
  have h9775 : Residue 6 3753751 9775 3559748 := h4887.bit (t:=494686) rfl
  have h19550 : Residue 6 3753751 19550 2056483 := h9775.sq (t:=3375771) rfl
  have h39101 : Residue 6 3753751 39101 338400 := h19550.bit (t:=6759834) rfl
  have h78203 : Residue 6 3753751 78203 776960 := h39101.bit (t:=183040) rfl
  have h156406 : Residue 6 3753751 156406 3620784 := h78203.sq (t:=160816) rfl
  have h312812 : Residue 6 3753751 312812 55879 := h156406.sq (t:=3492527) rfl
  have h625625 : Residue 6 3753751 625625 3558356 := h312812.bit (t:=4990) rfl
  have h1251250 : Residue 6 3753751 1251250 3558355 := h625625.sq (t:=3373131) rfl
  have f3 : Tests 6 3753751 3753750 3 := Tests.leaf primeThree.arith (t:=1251250) rfl
    (h1251250.miss (by decide) (by decide) (by decide))
  have h5 : Residue 6 3753751 5 7776 := h2.bit (t:=0) rfl
  have h11 : Residue 6 3753751 11 2436960 := h5.bit (t:=96) rfl
  have h22 : Residue 6 3753751 22 2122010 := h11.sq (t:=1582090) rfl
  have h45 : Residue 6 3753751 45 3385618 := h22.bit (t:=7197482) rfl
  have h91 : Residue 6 3753751 91 1400016 := h45.bit (t:=18321528) rfl
  have h183 : Residue 6 3753751 183 3404849 := h91.bit (t:=3132937) rfl
  have h366 : Residue 6 3753751 366 2214425 := h183.sq (t:=3088376) rfl
  have h733 : Residue 6 3753751 733 2980706 := h366.bit (t:=7838044) rfl
  have h1466 : Residue 6 3753751 1466 1412825 := h733.sq (t:=2366861) rfl
  have h2932 : Residue 6 3753751 2932 2371371 := h1466.sq (t:=531754) rfl
  have h5865 : Residue 6 3753751 5865 3095647 := h2932.bit (t:=8988449) rfl
  have h11730 : Residue 6 3753751 11730 591938 := h5865.sq (t:=2552921) rfl
  have h23460 : Residue 6 3753751 23460 462500 := h11730.sq (t:=93344) rfl
  have h46921 : Residue 6 3753751 46921 3092 := h23460.bit (t:=341908) rfl
  have h93843 : Residue 6 3753751 93843 1056519 := h46921.bit (t:=15) rfl
  have h187687 : Residue 6 3753751 187687 648729 := h93843.bit (t:=1784187) rfl
  have h375375 : Residue 6 3753751 375375 147460 := h187687.bit (t:=672686) rfl
  have h750750 : Residue 6 3753751 750750 2725808 := h375375.sq (t:=5792) rfl
  have f5 : Tests 6 3753751 3753750 5 := Tests.leaf five_prime.arith (t:=750750) rfl
    (h750750.miss (by decide) (by decide) (by decide))
  have h8 : Residue 6 3753751 8 1679616 := h4.sq (t:=0) rfl
  have h16 : Residue 6 3753751 16 865912 := h8.sq (t:=751544) rfl
  have h32 : Residue 6 3753751 32 3090747 := h16.sq (t:=199747) rfl
  have h65 : Residue 6 3753751 65 311480 := h32.bit (t:=15269074) rfl
  have h130 : Residue 6 3753751 130 342054 := h65.sq (t:=25846) rfl
  have h261 : Residue 6 3753751 261 1643982 := h130.bit (t:=187014) rfl
  have h523 : Residue 6 3753751 523 2974233 := h261.bit (t:=4319961) rfl
  have h1047 : Residue 6 3753751 1047 2908929 := h523.bit (t:=14139555) rfl
  have h2094 : Residue 6 3753751 2094 1011548 := h1047.sq (t:=2254243) rfl
  have h4189 : Residue 6 3753751 4189 11043 := h2094.bit (t:=1635531) rfl
  have h8378 : Residue 6 3753751 8378 1827817 := h4189.sq (t:=32) rfl
  have h16757 : Residue 6 3753751 16757 1615312 := h8378.bit (t:=5340122) rfl
  have h33515 : Residue 6 3753751 33515 3223464 := h16757.bit (t:=4170600) rfl
  have h67031 : Residue 6 3753751 67031 1075987 := h33515.bit (t:=16608539) rfl
  have h134062 : Residue 6 3753751 134062 1125745 := h67031.sq (t:=308424) rfl
  have h268125 : Residue 6 3753751 268125 2594494 := h134062.bit (t:=2025656) rfl
  have h536250 : Residue 6 3753751 536250 150290 := h268125.sq (t:=1793246) rfl
  have f7 : Tests 6 3753751 3753750 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=536250) rfl
    (h536250.miss (by decide) (by decide) (by decide))
  have h10 : Residue 6 3753751 10 406160 := h5.sq (t:=16) rfl
  have h20 : Residue 6 3753751 20 3604154 := h10.sq (t:=43946) rfl
  have h41 : Residue 6 3753751 41 147433 := h20.bit (t:=20763113) rfl
  have h83 : Residue 6 3753751 83 2365941 := h41.bit (t:=34743) rfl
  have h166 : Residue 6 3753751 166 741759 := h83.sq (t:=1491222) rfl
  have h333 : Residue 6 3753751 333 2167536 := h166.bit (t:=879450) rfl
  have h666 : Residue 6 3753751 666 2544692 := h333.sq (t:=1251604) rfl
  have h1333 : Residue 6 3753751 1333 2481306 := h666.bit (t:=10350378) rfl
  have h2666 : Residue 6 3753751 2666 3351693 := h1333.sq (t:=1640193) rfl
  have h5332 : Residue 6 3753751 5332 2856051 := h2666.sq (t:=2992698) rfl
  have h10664 : Residue 6 3753751 10664 2517818 := h5332.sq (t:=2173033) rfl
  have h21328 : Residue 6 3753751 21328 1471055 := h10664.sq (t:=1688819) rfl
  have h42656 : Residue 6 3753751 42656 2899035 := h21328.sq (t:=576490) rfl
  have h85312 : Residue 6 3753751 85312 3189791 := h42656.sq (t:=2238934) rfl
  have h170625 : Residue 6 3753751 170625 3386228 := h85312.bit (t:=16263358) rfl
  have h341250 : Residue 6 3753751 341250 1933296 := h170625.sq (t:=3054688) rfl
  have f11 : Tests 6 3753751 3753750 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=341250) rfl
    (h341250.miss (by decide) (by decide) (by decide))
  have h17 : Residue 6 3753751 17 1441721 := h8.bit (t:=4509265) rfl
  have h35 : Residue 6 3753751 35 3187425 := h17.bit (t:=3322371) rfl
  have h70 : Residue 6 3753751 70 899085 := h35.sq (t:=2706540) rfl
  have h140 : Residue 6 3753751 140 2328130 := h70.sq (t:=215345) rfl
  have h281 : Residue 6 3753751 281 3482764 := h140.bit (t:=8663636) rfl
  have h563 : Residue 6 3753751 563 3447638 := h281.bit (t:=19388038) rfl
  have h1127 : Residue 6 3753751 1127 1695336 := h563.bit (t:=18998928) rfl
  have h2255 : Residue 6 3753751 2255 1322059 := h1127.bit (t:=4594067) rfl
  have h4511 : Residue 6 3753751 4511 1894387 := h2255.bit (t:=2793749) rfl
  have h9023 : Residue 6 3753751 9023 2454679 := h4511.bit (t:=5736185) rfl
  have h18046 : Residue 6 3753751 18046 2962861 := h9023.sq (t:=1605180) rfl
  have h36093 : Residue 6 3753751 36093 411539 := h18046.bit (t:=14031637) rfl
  have h72187 : Residue 6 3753751 72187 650414 := h36093.bit (t:=270712) rfl
  have h144375 : Residue 6 3753751 144375 108441 := h72187.bit (t:=676185) rfl
  have h288750 : Residue 6 3753751 288750 2702349 := h144375.sq (t:=3132) rfl
  have f13 : Tests 6 3753751 3753750 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=288750) rfl
    (h288750.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3753750 (((f2.pair f3).pair (f5.pair f5)).pair ((f5.pair f5).pair (f7.pair (f11.pair f13))))

theorem prime_3753751 : Prime 3753751 := lucas (a:=6) (k:=3753750) (by decide) rfl ord_6_3753751_3753750

theorem test_192_3753751 : Case 720719999 Allowed 3753751 192 1 := by
  have h0 := Residue.one 3753751 193
  have h1 : Residue 3753751 193 1 94 := h0.bit (t:=19449) rfl
  have h2 : Residue 3753751 193 2 151 := h1.sq (t:=45) rfl
  have h4 : Residue 3753751 193 4 27 := h2.sq (t:=118) rfl
  have h8 : Residue 3753751 193 8 150 := h4.sq (t:=3) rfl
  have h16 : Residue 3753751 193 16 112 := h8.sq (t:=116) rfl
  have h32 : Residue 3753751 193 32 192 := h16.sq (t:=64) rfl
  have h64 : Residue 3753751 193 64 1 := h32.sq (t:=191) rfl
  exact early (i:=64) (by decide) (by decide) h64

theorem node_192_3753750_1 : Node 720719999 26847 Allowed 192 3753750 1 :=
  leaf (major (b:=1) prime_3753751 rfl test_192_3753751)
theorem node_192_288750_13 : Node 720719999 26847 Allowed 192 288750 13 :=
  fork (r:=13) (m:=1) (a:=192) (b:=288750) Spectrum.Records.prime_13 node_2496_288750_1 node_192_3753750_1
theorem node_192_26250_143 : Node 720719999 26847 Allowed 192 26250 143 :=
  fork (r:=11) (m:=13) (a:=192) (b:=26250) Spectrum.Records.prime_11 node_2112_26250_13 node_192_288750_13
theorem node_192_3750_1001 : Node 720719999 26847 Allowed 192 3750 1001 :=
  fork (r:=7) (m:=143) (a:=192) (b:=3750) Spectrum.Records.prime_7 node_1344_3750_143 node_192_26250_143
theorem node_192_750_5005 : Node 720719999 26847 Allowed 192 750 5005 :=
  fork (r:=5) (m:=1001) (a:=192) (b:=750) five_prime node_960_750_1001 node_192_3750_1001
theorem node_192_150_25025 : Node 720719999 26847 Allowed 192 150 25025 :=
  fork (r:=5) (m:=5005) (a:=192) (b:=150) five_prime node_960_150_5005 node_192_750_5005
theorem node_192_30_125125 : Node 720719999 26847 Allowed 192 30 125125 :=
  fork (r:=5) (m:=25025) (a:=192) (b:=30) five_prime node_960_30_25025 node_192_150_25025
theorem node_192_6_625625 : Node 720719999 26847 Allowed 192 6 625625 :=
  fork (r:=5) (m:=125125) (a:=192) (b:=6) five_prime node_960_6_125125 node_192_30_125125
theorem node_192_2_1876875 : Node 720719999 26847 Allowed 192 2 1876875 :=
  fork (r:=3) (m:=625625) (a:=192) (b:=2) primeThree node_576_2_625625 node_192_6_625625
theorem node_40000_18_1001 : Node 720719999 26847 Allowed 40000 18 1001 :=
  prune (by decide) (by decide)
theorem node_56000_90_143 : Node 720719999 26847 Allowed 56000 90 143 :=
  prune (by decide) (by decide)
theorem node_88000_630_13 : Node 720719999 26847 Allowed 88000 630 13 :=
  prune (by decide) (by decide)
theorem node_104000_6930_1 : Node 720719999 26847 Allowed 104000 6930 1 :=
  prune (by decide) (by decide)
theorem node_8000_90090_1 : Node 720719999 26847 Allowed 8000 90090 1 :=
  leaf (split_factor (a:=23) (b:=3917) (tiny (r:=23) (by decide) (by decide)) (tiny (r:=3917) (by decide) (by decide)))
theorem node_8000_6930_13 : Node 720719999 26847 Allowed 8000 6930 13 :=
  fork (r:=13) (m:=1) (a:=8000) (b:=6930) Spectrum.Records.prime_13 node_104000_6930_1 node_8000_90090_1
theorem node_8000_630_143 : Node 720719999 26847 Allowed 8000 630 143 :=
  fork (r:=11) (m:=13) (a:=8000) (b:=630) Spectrum.Records.prime_11 node_88000_630_13 node_8000_6930_13
theorem node_8000_90_1001 : Node 720719999 26847 Allowed 8000 90 1001 :=
  fork (r:=7) (m:=143) (a:=8000) (b:=90) Spectrum.Records.prime_7 node_56000_90_143 node_8000_630_143
theorem node_8000_18_5005 : Node 720719999 26847 Allowed 8000 18 5005 :=
  fork (r:=5) (m:=1001) (a:=8000) (b:=18) five_prime node_40000_18_1001 node_8000_90_1001
theorem node_123200_450_13 : Node 720719999 26847 Allowed 123200 450 13 :=
  prune (by decide) (by decide)
theorem node_145600_4950_1 : Node 720719999 26847 Allowed 145600 4950 1 :=
  prune (by decide) (by decide)
theorem node_11200_64350_1 : Node 720719999 26847 Allowed 11200 64350 1 :=
  leaf (split_factor (a:=203) (b:=317) (tiny (r:=203) (by decide) (by decide)) (tiny (r:=317) (by decide) (by decide)))
theorem node_11200_4950_13 : Node 720719999 26847 Allowed 11200 4950 13 :=
  fork (r:=13) (m:=1) (a:=11200) (b:=4950) Spectrum.Records.prime_13 node_145600_4950_1 node_11200_64350_1
theorem node_11200_450_143 : Node 720719999 26847 Allowed 11200 450 143 :=
  fork (r:=11) (m:=13) (a:=11200) (b:=450) Spectrum.Records.prime_11 node_123200_450_13 node_11200_4950_13
theorem node_228800_3150_1 : Node 720719999 26847 Allowed 228800 3150 1 :=
  prune (by decide) (by decide)
theorem node_17600_40950_1 : Node 720719999 26847 Allowed 17600 40950 1 :=
  leaf (split_factor (a:=31) (b:=1321) (tiny (r:=31) (by decide) (by decide)) (tiny (r:=1321) (by decide) (by decide)))
theorem node_17600_3150_13 : Node 720719999 26847 Allowed 17600 3150 13 :=
  fork (r:=13) (m:=1) (a:=17600) (b:=3150) Spectrum.Records.prime_13 node_228800_3150_1 node_17600_40950_1
theorem ord_2_34651_34650 : Order 2 34651 34650 := by
  have h0 := Residue.one 2 34651
  have h1 : Residue 2 34651 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 34651 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 34651 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 34651 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 34651 16 30885 := h8.sq (t:=1) rfl
  have h33 : Residue 2 34651 33 20994 := h16.bit (t:=55056) rfl
  have h67 : Residue 2 34651 67 9283 := h33.bit (t:=25439) rfl
  have h135 : Residue 2 34651 135 28755 := h67.bit (t:=4973) rfl
  have h270 : Residue 2 34651 270 7863 := h135.sq (t:=23862) rfl
  have h541 : Residue 2 34651 541 18770 := h270.bit (t:=3568) rfl
  have h1082 : Residue 2 34651 1082 16183 := h541.sq (t:=10167) rfl
  have h2165 : Residue 2 34651 2165 29113 := h1082.bit (t:=15115) rfl
  have h4331 : Residue 2 34651 4331 6618 := h2165.bit (t:=48920) rfl
  have h8662 : Residue 2 34651 8662 33711 := h4331.sq (t:=1263) rfl
  have h17325 : Residue 2 34651 17325 34650 := h8662.bit (t:=65592) rfl
  have h34650 : Residue 2 34651 34650 1 := h17325.sq (t:=34649) rfl
  have f2 : Tests 2 34651 34650 2 := Tests.leaf primeTwo.arith (t:=17325) rfl
    (h17325.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 34651 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 34651 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 34651 22 1533 := h11.sq (t:=121) rfl
  have h45 : Residue 2 34651 45 22293 := h22.bit (t:=135) rfl
  have h90 : Residue 2 34651 90 13207 := h45.sq (t:=14342) rfl
  have h180 : Residue 2 34651 180 26366 := h90.sq (t:=5033) rfl
  have h360 : Residue 2 34651 360 32245 := h180.sq (t:=20061) rfl
  have h721 : Residue 2 34651 721 4238 := h360.bit (t:=60012) rfl
  have h1443 : Residue 2 34651 1443 22852 := h721.bit (t:=1036) rfl
  have h2887 : Residue 2 34651 2887 12017 := h1443.bit (t:=30141) rfl
  have h5775 : Residue 2 34651 5775 493 := h2887.bit (t:=8335) rfl
  have h11550 : Residue 2 34651 11550 492 := h5775.sq (t:=7) rfl
  have f3 : Tests 2 34651 34650 3 := Tests.leaf primeThree.arith (t:=11550) rfl
    (h11550.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 34651 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 34651 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 34651 13 8192 := h6.bit (t:=0) rfl
  have h27 : Residue 2 34651 27 14405 := h13.bit (t:=3873) rfl
  have h54 : Residue 2 34651 54 13837 := h27.sq (t:=5988) rfl
  have h108 : Residue 2 34651 108 15794 := h54.sq (t:=5525) rfl
  have h216 : Residue 2 34651 216 32538 := h108.sq (t:=7198) rfl
  have h433 : Residue 2 34651 433 24231 := h216.bit (t:=61107) rfl
  have h866 : Residue 2 34651 866 14817 := h433.sq (t:=16944) rfl
  have h1732 : Residue 2 34651 1732 29404 := h866.sq (t:=6335) rfl
  have h3465 : Residue 2 34651 3465 1579 := h1732.bit (t:=49903) rfl
  have h6930 : Residue 2 34651 6930 33020 := h3465.sq (t:=71) rfl
  have f5 : Tests 2 34651 34650 5 := Tests.leaf five_prime.arith (t:=6930) rfl
    (h6930.miss (by decide) (by decide) (by decide))
  have h9 : Residue 2 34651 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 34651 19 4523 := h9.bit (t:=15) rfl
  have h38 : Residue 2 34651 38 13439 := h19.sq (t:=590) rfl
  have h77 : Residue 2 34651 77 11418 := h38.bit (t:=10424) rfl
  have h154 : Residue 2 34651 154 13662 := h77.sq (t:=3762) rfl
  have h309 : Residue 2 34651 309 5265 := h154.bit (t:=10773) rfl
  have h618 : Residue 2 34651 618 34076 := h309.sq (t:=799) rfl
  have h1237 : Residue 2 34651 1237 2881 := h618.bit (t:=67021) rfl
  have h2475 : Residue 2 34651 2475 2493 := h1237.bit (t:=479) rfl
  have h4950 : Residue 2 34651 4950 12520 := h2475.sq (t:=179) rfl
  have f7 : Tests 2 34651 34650 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=4950) rfl
    (h4950.miss (by decide) (by decide) (by decide))
  have h12 : Residue 2 34651 12 4096 := h6.sq (t:=0) rfl
  have h24 : Residue 2 34651 24 6132 := h12.sq (t:=484) rfl
  have h49 : Residue 2 34651 49 10178 := h24.bit (t:=2170) rfl
  have h98 : Residue 2 34651 98 19845 := h49.sq (t:=2989) rfl
  have h196 : Residue 2 34651 196 15410 := h98.sq (t:=11365) rfl
  have h393 : Residue 2 34651 393 9594 := h196.bit (t:=13706) rfl
  have h787 : Residue 2 34651 787 23560 := h393.bit (t:=5312) rfl
  have h1575 : Residue 2 34651 1575 33113 := h787.bit (t:=32037) rfl
  have h3150 : Residue 2 34651 3150 9176 := h1575.sq (t:=31643) rfl
  have f11 : Tests 2 34651 34650 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=3150) rfl
    (h3150.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h34650 ((f2.pair (f3.pair f3)).pair ((f5.pair f5).pair (f7.pair f11)))

theorem prime_34651 : Prime 34651 := lucas (a:=2) (k:=34650) (by decide) rfl ord_2_34651_34650

theorem test_20800_34651 : Case 720719999 Allowed 34651 20800 1 := by
  exact lower_tail (by decide)

theorem node_20800_34650_1 : Node 720719999 26847 Allowed 20800 34650 1 :=
  leaf (major (b:=1) prime_34651 rfl test_20800_34651)
theorem test_1600_450451 : Case 720719999 Allowed 450451 1600 1 := by
  exact fun _ => ⟨6,by decide,rfl⟩

theorem node_1600_450450_1 : Node 720719999 26847 Allowed 1600 450450 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_450451 rfl test_1600_450451)
theorem node_1600_34650_13 : Node 720719999 26847 Allowed 1600 34650 13 :=
  fork (r:=13) (m:=1) (a:=1600) (b:=34650) Spectrum.Records.prime_13 node_20800_34650_1 node_1600_450450_1
theorem node_1600_3150_143 : Node 720719999 26847 Allowed 1600 3150 143 :=
  fork (r:=11) (m:=13) (a:=1600) (b:=3150) Spectrum.Records.prime_11 node_17600_3150_13 node_1600_34650_13
theorem node_1600_450_1001 : Node 720719999 26847 Allowed 1600 450 1001 :=
  fork (r:=7) (m:=143) (a:=1600) (b:=450) Spectrum.Records.prime_7 node_11200_450_143 node_1600_3150_143
theorem node_1600_90_5005 : Node 720719999 26847 Allowed 1600 90 5005 :=
  fork (r:=5) (m:=1001) (a:=1600) (b:=90) five_prime node_8000_90_1001 node_1600_450_1001
theorem node_1600_18_25025 : Node 720719999 26847 Allowed 1600 18 25025 :=
  fork (r:=5) (m:=5005) (a:=1600) (b:=18) five_prime node_8000_18_5005 node_1600_90_5005
theorem node_320320_2250_1 : Node 720719999 26847 Allowed 320320 2250 1 :=
  prune (by decide) (by decide)
theorem ord_2_29251_29250 : Order 2 29251 29250 := by
  have h0 := Residue.one 2 29251
  have h1 : Residue 2 29251 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 29251 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 29251 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 29251 14 16384 := h7.sq (t:=0) rfl
  have h28 : Residue 2 29251 28 28280 := h14.sq (t:=9176) rfl
  have h57 : Residue 2 29251 57 13618 := h28.bit (t:=54682) rfl
  have h114 : Residue 2 29251 114 27835 := h57.sq (t:=6339) rfl
  have h228 : Residue 2 29251 228 15988 := h114.sq (t:=26487) rfl
  have h457 : Residue 2 29251 457 12561 := h228.bit (t:=17477) rfl
  have h914 : Residue 2 29251 914 28078 := h457.sq (t:=5393) rfl
  have h1828 : Residue 2 29251 1828 1132 := h914.sq (t:=26952) rfl
  have h3656 : Residue 2 29251 3656 23631 := h1828.sq (t:=43) rfl
  have h7312 : Residue 2 29251 7312 22571 := h3656.sq (t:=19090) rfl
  have h14625 : Residue 2 29251 14625 29250 := h7312.bit (t:=34832) rfl
  have h29250 : Residue 2 29251 29250 1 := h14625.sq (t:=29249) rfl
  have f2 : Tests 2 29251 29250 2 := Tests.leaf primeTwo.arith (t:=14625) rfl
    (h14625.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 29251 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 29251 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 29251 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 29251 19 27021 := h9.bit (t:=17) rfl
  have h38 : Residue 2 29251 38 230 := h19.sq (t:=24961) rfl
  have h76 : Residue 2 29251 76 23649 := h38.sq (t:=1) rfl
  have h152 : Residue 2 29251 152 25332 := h76.sq (t:=19119) rfl
  have h304 : Residue 2 29251 304 1786 := h152.sq (t:=21938) rfl
  have h609 : Residue 2 29251 609 2874 := h304.bit (t:=218) rfl
  have h1218 : Residue 2 29251 1218 11094 := h609.sq (t:=282) rfl
  have h2437 : Residue 2 29251 2437 6507 := h1218.bit (t:=8415) rfl
  have h4875 : Residue 2 29251 4875 453 := h2437.bit (t:=2895) rfl
  have h9750 : Residue 2 29251 9750 452 := h4875.sq (t:=7) rfl
  have f3 : Tests 2 29251 29250 3 := Tests.leaf primeThree.arith (t:=9750) rfl
    (h9750.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 29251 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 29251 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 29251 22 11411 := h11.sq (t:=143) rfl
  have h45 : Residue 2 29251 45 189 := h22.bit (t:=8903) rfl
  have h91 : Residue 2 29251 91 12940 := h45.bit (t:=2) rfl
  have h182 : Residue 2 29251 182 10876 := h91.sq (t:=5724) rfl
  have h365 : Residue 2 29251 365 21915 := h182.bit (t:=8087) rfl
  have h731 : Residue 2 29251 731 19363 := h365.bit (t:=32837) rfl
  have h1462 : Residue 2 29251 1462 15702 := h731.sq (t:=12817) rfl
  have h2925 : Residue 2 29251 2925 21501 := h1462.bit (t:=16857) rfl
  have h5850 : Residue 2 29251 5850 10197 := h2925.sq (t:=15804) rfl
  have f5 : Tests 2 29251 29250 5 := Tests.leaf five_prime.arith (t:=5850) rfl
    (h5850.miss (by decide) (by decide) (by decide))
  have h8 : Residue 2 29251 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 29251 17 14068 := h8.bit (t:=4) rfl
  have h35 : Residue 2 29251 35 21967 := h17.bit (t:=13531) rfl
  have h70 : Residue 2 29251 70 24593 := h35.sq (t:=16496) rfl
  have h140 : Residue 2 29251 140 21973 := h70.sq (t:=20676) rfl
  have h281 : Residue 2 29251 281 20697 := h140.bit (t:=33011) rfl
  have h562 : Residue 2 29251 562 14165 := h281.sq (t:=14644) rfl
  have h1125 : Residue 2 29251 1125 29232 := h562.bit (t:=13718) rfl
  have h2250 : Residue 2 29251 2250 361 := h1125.sq (t:=29213) rfl
  have f13 : Tests 2 29251 29250 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=2250) rfl
    (h2250.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h29250 ((f2.pair (f3.pair f3)).pair ((f5.pair f5).pair (f5.pair f13)))

theorem prime_29251 : Prime 29251 := lucas (a:=2) (k:=29250) (by decide) rfl ord_2_29251_29250

theorem test_24640_29251 : Case 720719999 Allowed 29251 24640 1 := by
  exact lower_tail (by decide)

theorem node_24640_29250_1 : Node 720719999 26847 Allowed 24640 29250 1 :=
  leaf (major (b:=1) prime_29251 rfl test_24640_29251)
theorem node_24640_2250_13 : Node 720719999 26847 Allowed 24640 2250 13 :=
  fork (r:=13) (m:=1) (a:=24640) (b:=2250) Spectrum.Records.prime_13 node_320320_2250_1 node_24640_29250_1
theorem node_29120_24750_1 : Node 720719999 26847 Allowed 29120 24750 1 :=
  prune (by decide) (by decide)
theorem ord_3_321751_321750 : Order 3 321751 321750 := by
  have h0 := Residue.one 3 321751
  have h1 : Residue 3 321751 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 321751 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 321751 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 321751 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 321751 19 96855 := h9.bit (t:=3612) rfl
  have h39 : Residue 3 321751 39 78358 := h19.bit (t:=87467) rfl
  have h78 : Residue 3 321751 78 1831 := h39.sq (t:=19083) rfl
  have h157 : Residue 3 321751 157 83402 := h78.bit (t:=31) rfl
  have h314 : Residue 3 321751 314 280486 := h157.sq (t:=21618) rfl
  have h628 : Residue 3 321751 628 93933 := h314.sq (t:=244513) rfl
  have h1256 : Residue 3 321751 1256 30816 := h628.sq (t:=27423) rfl
  have h2513 : Residue 3 321751 2513 94214 := h1256.bit (t:=8854) rfl
  have h5027 : Residue 3 321751 5027 77126 := h2513.bit (t:=82762) rfl
  have h10054 : Residue 3 321751 10054 209139 := h5027.sq (t:=18487) rfl
  have h20109 : Residue 3 321751 20109 227641 := h10054.bit (t:=407822) rfl
  have h40218 : Residue 3 321751 40218 174074 := h20109.sq (t:=161057) rfl
  have h80437 : Residue 3 321751 80437 318896 := h40218.bit (t:=282532) rfl
  have h160875 : Residue 3 321751 160875 321750 := h80437.bit (t:=948198) rfl
  have h321750 : Residue 3 321751 321750 1 := h160875.sq (t:=321749) rfl
  have f2 : Tests 3 321751 321750 2 := Tests.leaf primeTwo.arith (t:=160875) rfl
    (h160875.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 321751 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 321751 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 321751 13 307319 := h6.bit (t:=4) rfl
  have h26 : Residue 3 321751 26 109727 := h13.sq (t:=293534) rfl
  have h52 : Residue 3 321751 52 92109 := h26.sq (t:=37420) rfl
  have h104 : Residue 3 321751 104 137513 := h52.sq (t:=26368) rfl
  have h209 : Residue 3 321751 209 269693 := h104.bit (t:=176314) rfl
  have h418 : Residue 3 321751 418 248442 := h209.sq (t:=226057) rfl
  have h837 : Residue 3 321751 837 7584 := h418.bit (t:=575508) rfl
  have h1675 : Residue 3 321751 1675 92632 := h837.bit (t:=536) rfl
  have h3351 : Residue 3 321751 3351 51766 := h1675.bit (t:=80006) rfl
  have h6703 : Residue 3 321751 6703 207533 := h3351.bit (t:=24985) rfl
  have h13406 : Residue 3 321751 13406 35478 := h6703.sq (t:=133861) rfl
  have h26812 : Residue 3 321751 26812 320323 := h13406.sq (t:=3911) rfl
  have h53625 : Residue 3 321751 53625 4283 := h26812.bit (t:=956704) rfl
  have h107250 : Residue 3 321751 107250 4282 := h53625.sq (t:=57) rfl
  have f3 : Tests 3 321751 321750 3 := Tests.leaf primeThree.arith (t:=107250) rfl
    (h107250.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 321751 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 321751 15 191863 := h7.bit (t:=44) rfl
  have h31 : Residue 3 321751 31 280079 := h15.bit (t:=343228) rfl
  have h62 : Residue 3 321751 62 65437 := h31.sq (t:=243804) rfl
  have h125 : Residue 3 321751 125 94232 := h62.bit (t:=39925) rfl
  have h251 : Residue 3 321751 251 278929 := h125.bit (t:=82793) rfl
  have h502 : Residue 3 321751 502 64735 := h251.sq (t:=241806) rfl
  have h1005 : Residue 3 321751 1005 83852 := h502.bit (t:=39073) rfl
  have h2010 : Residue 3 321751 2010 255052 := h1005.sq (t:=21852) rfl
  have h4021 : Residue 3 321751 4021 38323 := h2010.bit (t:=606539) rfl
  have h8043 : Residue 3 321751 8043 220544 := h4021.bit (t:=13693) rfl
  have h16087 : Residue 3 321751 16087 63043 := h8043.bit (t:=453515) rfl
  have h32175 : Residue 3 321751 32175 132740 := h16087.bit (t:=37057) rfl
  have h64350 : Residue 3 321751 64350 179338 := h32175.sq (t:=54762) rfl
  have f5 : Tests 3 321751 321750 5 := Tests.leaf five_prime.arith (t:=64350) rfl
    (h64350.miss (by decide) (by decide) (by decide))
  have h14 : Residue 3 321751 14 278455 := h7.sq (t:=14) rfl
  have h28 : Residue 3 321751 28 22290 := h14.sq (t:=240985) rfl
  have h57 : Residue 3 321751 57 181668 := h28.bit (t:=4632) rfl
  have h114 : Residue 3 321751 114 296901 := h57.sq (t:=102573) rfl
  have h228 : Residue 3 321751 228 82331 := h114.sq (t:=273970) rfl
  have h457 : Residue 3 321751 457 195732 := h228.bit (t:=63201) rfl
  have h914 : Residue 3 321751 914 124254 := h457.sq (t:=119070) rfl
  have h1828 : Residue 3 321751 1828 156532 := h914.sq (t:=47984) rfl
  have h3656 : Residue 3 321751 3656 284872 := h1828.sq (t:=76152) rfl
  have h7312 : Residue 3 321751 7312 19164 := h3656.sq (t:=252220) rfl
  have h14625 : Residue 3 321751 14625 101264 := h7312.bit (t:=3424) rfl
  have h29250 : Residue 3 321751 29250 193326 := h14625.sq (t:=31870) rfl
  have f11 : Tests 3 321751 321750 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=29250) rfl
    (h29250.miss (by decide) (by decide) (by decide))
  have h12 : Residue 3 321751 12 209690 := h6.sq (t:=1) rfl
  have h24 : Residue 3 321751 24 47942 := h12.sq (t:=136658) rfl
  have h48 : Residue 3 321751 48 167971 := h24.sq (t:=7143) rfl
  have h96 : Residue 3 321751 96 233402 := h48.sq (t:=87689) rfl
  have h193 : Residue 3 321751 193 243125 := h96.bit (t:=507937) rfl
  have h386 : Residue 3 321751 386 245913 := h193.sq (t:=183712) rfl
  have h773 : Residue 3 321751 773 309357 := h386.bit (t:=563850) rfl
  have h1546 : Residue 3 321751 1546 136009 := h773.sq (t:=297440) rfl
  have h3093 : Residue 3 321751 3093 53514 := h1546.bit (t:=172479) rfl
  have h6187 : Residue 3 321751 6187 171137 := h3093.bit (t:=26701) rfl
  have h12375 : Residue 3 321751 12375 176978 := h6187.bit (t:=273079) rfl
  have h24750 : Residue 3 321751 24750 39638 := h12375.sq (t:=97346) rfl
  have f13 : Tests 3 321751 321750 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=24750) rfl
    (h24750.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h321750 (((f2.pair f3).pair (f3.pair f5)).pair ((f5.pair f5).pair (f11.pair f13)))

theorem prime_321751 : Prime 321751 := lucas (a:=3) (k:=321750) (by decide) rfl ord_3_321751_321750

theorem test_2240_321751 : Case 720719999 Allowed 321751 2240 1 := by
  exact composite_q (nonprime (a:=3) (b:=747) (by decide) (by decide) rfl)

theorem node_2240_321750_1 : Node 720719999 26847 Allowed 2240 321750 1 :=
  leaf (major (b:=1) prime_321751 rfl test_2240_321751)
theorem node_2240_24750_13 : Node 720719999 26847 Allowed 2240 24750 13 :=
  fork (r:=13) (m:=1) (a:=2240) (b:=24750) Spectrum.Records.prime_13 node_29120_24750_1 node_2240_321750_1
theorem node_2240_2250_143 : Node 720719999 26847 Allowed 2240 2250 143 :=
  fork (r:=11) (m:=13) (a:=2240) (b:=2250) Spectrum.Records.prime_11 node_24640_2250_13 node_2240_24750_13
theorem node_45760_15750_1 : Node 720719999 26847 Allowed 45760 15750 1 :=
  prune (by decide) (by decide)
theorem ord_3_204751_204750 : Order 3 204751 204750 := by
  have h0 := Residue.one 3 204751
  have h1 : Residue 3 204751 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 204751 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 204751 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 204751 12 121939 := h6.sq (t:=2) rfl
  have h24 : Residue 3 204751 24 102101 := h12.sq (t:=72620) rfl
  have h49 : Residue 3 204751 49 174863 := h24.bit (t:=152740) rfl
  have h99 : Residue 3 204751 99 96544 := h49.bit (t:=448013) rfl
  have h199 : Residue 3 204751 199 1991 := h99.bit (t:=136567) rfl
  have h399 : Residue 3 204751 399 16685 := h199.bit (t:=58) rfl
  have h799 : Residue 3 204751 799 193097 := h399.bit (t:=4078) rfl
  have h1599 : Residue 3 204751 1599 197409 := h799.bit (t:=546318) rfl
  have h3199 : Residue 3 204751 3199 166353 := h1599.bit (t:=570990) rfl
  have h6398 : Residue 3 204751 6398 199204 := h3199.sq (t:=135155) rfl
  have h12796 : Residue 3 204751 12796 56559 := h6398.sq (t:=193807) rfl
  have h25593 : Residue 3 204751 25593 82073 := h12796.bit (t:=46870) rfl
  have h51187 : Residue 3 204751 51187 32042 := h25593.bit (t:=98695) rfl
  have h102375 : Residue 3 204751 102375 204750 := h51187.bit (t:=15042) rfl
  have h204750 : Residue 3 204751 204750 1 := h102375.sq (t:=204749) rfl
  have f2 : Tests 3 204751 204750 2 := Tests.leaf primeTwo.arith (t:=102375) rfl
    (h102375.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 204751 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 204751 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 204751 8 6561 := h4.sq (t:=0) rfl
  have h16 : Residue 3 204751 16 49011 := h8.sq (t:=210) rfl
  have h33 : Residue 3 204751 33 22918 := h16.bit (t:=35195) rfl
  have h66 : Residue 3 204751 66 48409 := h33.sq (t:=2565) rfl
  have h133 : Residue 3 204751 133 168258 := h66.bit (t:=34335) rfl
  have h266 : Residue 3 204751 266 38545 := h133.sq (t:=138269) rfl
  have h533 : Residue 3 204751 533 131307 := h266.bit (t:=21768) rfl
  have h1066 : Residue 3 204751 1066 60792 := h533.sq (t:=84207) rfl
  have h2132 : Residue 3 204751 2132 116465 := h1066.sq (t:=18049) rfl
  have h4265 : Residue 3 204751 4265 74935 := h2132.bit (t:=198740) rfl
  have h8531 : Residue 3 204751 8531 78901 := h4265.bit (t:=82274) rfl
  have h17062 : Residue 3 204751 17062 118397 := h8531.sq (t:=30404) rfl
  have h34125 : Residue 3 204751 34125 150439 := h17062.bit (t:=205388) rfl
  have h68250 : Residue 3 204751 68250 150438 := h34125.sq (t:=110533) rfl
  have f3 : Tests 3 204751 204750 3 := Tests.leaf primeThree.arith (t:=68250) rfl
    (h68250.miss (by decide) (by decide) (by decide))
  have h9 : Residue 3 204751 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 204751 19 94791 := h9.bit (t:=5676) rfl
  have h39 : Residue 3 204751 39 122391 := h19.bit (t:=131652) rfl
  have h79 : Residue 3 204751 79 125914 := h39.bit (t:=219479) rfl
  have h159 : Residue 3 204751 159 167892 := h79.bit (t:=232296) rfl
  have h319 : Residue 3 204751 319 188988 := h159.bit (t:=413004) rfl
  have h639 : Residue 3 204751 639 122867 := h319.bit (t:=523315) rfl
  have h1279 : Residue 3 204751 1279 25377 := h639.bit (t:=221190) rfl
  have h2559 : Residue 3 204751 2559 150702 := h1279.bit (t:=9435) rfl
  have h5118 : Residue 3 204751 5118 111884 := h2559.sq (t:=110920) rfl
  have h10237 : Residue 3 204751 10237 93205 := h5118.bit (t:=183413) rfl
  have h20475 : Residue 3 204751 20475 194542 := h10237.bit (t:=127283) rfl
  have h40950 : Residue 3 204751 40950 5422 := h20475.sq (t:=184842) rfl
  have f5 : Tests 3 204751 204750 5 := Tests.leaf five_prime.arith (t:=40950) rfl
    (h40950.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 204751 7 2187 := h3.bit (t:=0) rfl
  have h14 : Residue 3 204751 14 73696 := h7.sq (t:=23) rfl
  have h28 : Residue 3 204751 28 80141 := h14.sq (t:=26525) rfl
  have h57 : Residue 3 204751 57 56290 := h28.bit (t:=94103) rfl
  have h114 : Residue 3 204751 114 42375 := h57.sq (t:=15475) rfl
  have h228 : Residue 3 204751 228 179106 := h114.sq (t:=8769) rfl
  have h457 : Residue 3 204751 457 17439 := h228.bit (t:=470019) rfl
  have h914 : Residue 3 204751 914 63486 := h457.sq (t:=1485) rfl
  have h1828 : Residue 3 204751 1828 153512 := h914.sq (t:=19684) rfl
  have h3656 : Residue 3 204751 3656 117799 := h1828.sq (t:=115095) rfl
  have h7312 : Residue 3 204751 7312 14878 := h3656.sq (t:=67773) rfl
  have h14625 : Residue 3 204751 14625 57159 := h7312.bit (t:=3243) rfl
  have h29250 : Residue 3 204751 29250 144325 := h14625.sq (t:=15956) rfl
  have f7 : Tests 3 204751 204750 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=29250) rfl
    (h29250.miss (by decide) (by decide) (by decide))
  have h15 : Residue 3 204751 15 16337 := h7.bit (t:=70) rfl
  have h30 : Residue 3 204751 30 107016 := h15.sq (t:=1303) rfl
  have h61 : Residue 3 204751 61 54968 := h30.bit (t:=167800) rfl
  have h123 : Residue 3 204751 123 116302 := h61.bit (t:=44270) rfl
  have h246 : Residue 3 204751 246 99393 := h123.sq (t:=66061) rfl
  have h492 : Residue 3 204751 492 142201 := h246.sq (t:=48248) rfl
  have h984 : Residue 3 204751 984 120392 := h492.sq (t:=98759) rfl
  have h1968 : Residue 3 204751 1968 115125 := h984.sq (t:=70789) rfl
  have h3937 : Residue 3 204751 3937 85932 := h1968.bit (t:=194193) rfl
  have h7875 : Residue 3 204751 7875 96178 := h3937.bit (t:=108194) rfl
  have h15750 : Residue 3 204751 15750 171757 := h7875.sq (t:=45177) rfl
  have f13 : Tests 3 204751 204750 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=15750) rfl
    (h15750.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h204750 (((f2.pair f3).pair (f3.pair f5)).pair ((f5.pair f5).pair (f7.pair f13)))

theorem prime_204751 : Prime 204751 := lucas (a:=3) (k:=204750) (by decide) rfl ord_3_204751_204750

theorem test_3520_204751 : Case 720719999 Allowed 204751 3520 1 := by
  exact composite_q (nonprime (a:=7) (b:=503) (by decide) (by decide) rfl)

theorem node_3520_204750_1 : Node 720719999 26847 Allowed 3520 204750 1 :=
  leaf (major (b:=1) prime_204751 rfl test_3520_204751)
theorem node_3520_15750_13 : Node 720719999 26847 Allowed 3520 15750 13 :=
  fork (r:=13) (m:=1) (a:=3520) (b:=15750) Spectrum.Records.prime_13 node_45760_15750_1 node_3520_204750_1
theorem node_4160_173250_1 : Node 720719999 26847 Allowed 4160 173250 1 :=
  leaf (split_factor (a:=13) (b:=13327) (tiny (r:=13) (by decide) (by decide)) (tiny (r:=13327) (by decide) (by decide)))
theorem ord_7_2252251_2252250 : Order 7 2252251 2252250 := by
  have h0 := Residue.one 7 2252251
  have h1 : Residue 7 2252251 1 7 := h0.bit (t:=0) rfl
  have h2 : Residue 7 2252251 2 49 := h1.sq (t:=0) rfl
  have h4 : Residue 7 2252251 4 2401 := h2.sq (t:=0) rfl
  have h8 : Residue 7 2252251 8 1260299 := h4.sq (t:=2) rfl
  have h17 : Residue 7 2252251 17 1437952 := h8.bit (t:=4936605) rfl
  have h34 : Residue 7 2252251 34 2148993 := h17.sq (t:=918061) rfl
  have h68 : Residue 7 2252251 68 58330 := h34.sq (t:=2050469) rfl
  have h137 : Residue 7 2252251 137 1420226 := h68.bit (t:=10574) rfl
  have h274 : Residue 7 2252251 274 219759 := h137.sq (t:=895567) rfl
  have h549 : Residue 7 2252251 549 2008220 := h274.bit (t:=150097) rfl
  have h1099 : Residue 7 2252251 1099 26392 := h549.bit (t:=12534408) rfl
  have h2199 : Residue 7 2252251 2199 1892484 := h1099.bit (t:=2164) rfl
  have h4398 : Residue 7 2252251 4398 2186072 := h2199.sq (t:=1590184) rfl
  have h8797 : Residue 7 2252251 8797 2231926 := h4398.bit (t:=14852862) rfl
  have h17595 : Residue 7 2252251 17595 2101342 := h8797.bit (t:=15482490) rfl
  have h35191 : Residue 7 2252251 35191 358187 := h17595.bit (t:=13723811) rfl
  have h70382 : Residue 7 2252251 70382 701005 := h35191.sq (t:=56964) rfl
  have h140765 : Residue 7 2252251 140765 2126879 := h70382.bit (t:=1527296) rfl
  have h281531 : Residue 7 2252251 281531 2836 := h140765.bit (t:=14059401) rfl
  have h563062 : Residue 7 2252251 563062 1286143 := h281531.sq (t:=3) rfl
  have h1126125 : Residue 7 2252251 1126125 2252250 := h563062.bit (t:=5141143) rfl
  have h2252250 : Residue 7 2252251 2252250 1 := h1126125.sq (t:=2252249) rfl
  have f2 : Tests 7 2252251 2252250 2 := Tests.leaf primeTwo.arith (t:=1126125) rfl
    (h1126125.miss (by decide) (by decide) (by decide))
  have h5 : Residue 7 2252251 5 16807 := h2.bit (t:=0) rfl
  have h11 : Residue 7 2252251 11 2102616 := h5.bit (t:=877) rfl
  have h22 : Residue 7 2252251 22 1006034 := h11.sq (t:=1962922) rfl
  have h45 : Residue 7 2252251 45 568970 := h22.bit (t:=3145622) rfl
  have h91 : Residue 7 2252251 91 1448407 := h45.bit (t:=1006143) rfl
  have h183 : Residue 7 2252251 183 1091570 := h91.bit (t:=6520223) rfl
  have h366 : Residue 7 2252251 366 952613 := h183.sq (t:=529037) rfl
  have h733 : Residue 7 2252251 733 172210 := h366.bit (t:=2820423) rfl
  have h1466 : Residue 7 2252251 1466 895183 := h733.sq (t:=13167) rfl
  have h2932 : Residue 7 2252251 2932 1697689 := h1466.sq (t:=355800) rfl
  have h5865 : Residue 7 2252251 5865 1757327 := h2932.bit (t:=8957720) rfl
  have h11730 : Residue 7 2252251 11730 1703769 := h5865.sq (t:=1371160) rfl
  have h23460 : Residue 7 2252251 23460 1590505 := h11730.sq (t:=1288856) rfl
  have h46921 : Residue 7 2252251 46921 228094 := h23460.bit (t:=7862331) rfl
  have h93843 : Residue 7 2252251 93843 1375403 := h46921.bit (t:=161699) rfl
  have h187687 : Residue 7 2252251 187687 1609853 := h93843.bit (t:=5879510) rfl
  have h375375 : Residue 7 2252251 375375 461483 := h187687.bit (t:=8054780) rfl
  have h750750 : Residue 7 2252251 750750 461482 := h375375.sq (t:=94557) rfl
  have f3 : Tests 7 2252251 2252250 3 := Tests.leaf primeThree.arith (t:=750750) rfl
    (h750750.miss (by decide) (by decide) (by decide))
  have h3 : Residue 7 2252251 3 343 := h1.bit (t:=0) rfl
  have h6 : Residue 7 2252251 6 117649 := h3.sq (t:=0) rfl
  have h13 : Residue 7 2252251 13 1676889 := h6.bit (t:=43018) rfl
  have h27 : Residue 7 2252251 27 765181 := h13.bit (t:=8739566) rfl
  have h54 : Residue 7 2252251 54 36048 := h27.sq (t:=259963) rfl
  have h109 : Residue 7 2252251 109 1618590 := h54.bit (t:=4038) rfl
  have h219 : Residue 7 2252251 219 718503 := h109.bit (t:=8142447) rfl
  have h439 : Residue 7 2252251 439 458818 := h219.bit (t:=1604495) rfl
  have h879 : Residue 7 2252251 879 1672341 := h439.bit (t:=654277) rfl
  have h1759 : Residue 7 2252251 1759 745743 := h879.bit (t:=8692224) rfl
  have h3519 : Residue 7 2252251 3519 338632 := h1759.bit (t:=1728461) rfl
  have h7038 : Residue 7 2252251 7038 524010 := h3519.sq (t:=50914) rfl
  have h14076 : Residue 7 2252251 14076 1047184 := h7038.sq (t:=121916) rfl
  have h28153 : Residue 7 2252251 28153 162525 := h14076.bit (t:=3408217) rfl
  have h56306 : Residue 7 2252251 56306 2228148 := h28153.sq (t:=11727) rfl
  have h112612 : Residue 7 2252251 112612 2126102 := h56306.sq (t:=2204302) rfl
  have h225225 : Residue 7 2252251 225225 909198 := h112612.bit (t:=14049130) rfl
  have h450450 : Residue 7 2252251 450450 1823176 := h225225.sq (t:=367028) rfl
  have f5 : Tests 7 2252251 2252250 5 := Tests.leaf five_prime.arith (t:=450450) rfl
    (h450450.miss (by decide) (by decide) (by decide))
  have h9 : Residue 7 2252251 9 2065340 := h4.bit (t:=17) rfl
  have h19 : Residue 7 2252251 19 639867 := h9.bit (t:=13257583) rfl
  have h39 : Residue 7 2252251 39 1028315 := h19.bit (t:=1272508) rfl
  have h78 : Residue 7 2252251 78 2146976 := h39.sq (t:=469499) rfl
  have h157 : Residue 7 2252251 157 993680 := h78.bit (t:=14326352) rfl
  have h314 : Residue 7 2252251 314 1842745 := h157.sq (t:=438405) rfl
  have h628 : Residue 7 2252251 628 1563580 := h314.sq (t:=1507695) rfl
  have h1256 : Residue 7 2252251 1256 2244167 := h628.sq (t:=1085483) rfl
  have h2513 : Residue 7 2252251 2513 250439 := h1256.bit (t:=15652784) rfl
  have h5027 : Residue 7 2252251 5027 2057115 := h2513.bit (t:=194932) rfl
  have h10054 : Residue 7 2252251 10054 1503090 := h5027.sq (t:=1878885) rfl
  have h20109 : Residue 7 2252251 20109 1665856 := h10054.bit (t:=7021844) rfl
  have h40218 : Residue 7 2252251 40218 1179102 := h20109.sq (t:=1232134) rfl
  have h80437 : Residue 7 2252251 80437 870581 := h40218.bit (t:=4320997) rfl
  have h160875 : Residue 7 2252251 160875 1262088 := h80437.bit (t:=2355589) rfl
  have h321750 : Residue 7 2252251 321750 2140512 := h160875.sq (t:=707232) rfl
  have f7 : Tests 7 2252251 2252250 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=321750) rfl
    (h321750.miss (by decide) (by decide) (by decide))
  have h12 : Residue 7 2252251 12 1204806 := h6.sq (t:=6145) rfl
  have h24 : Residue 7 2252251 24 1998395 := h12.sq (t:=644491) rfl
  have h49 : Residue 7 2252251 49 1232864 := h24.bit (t:=12412061) rfl
  have h99 : Residue 7 2252251 99 1232954 := h49.bit (t:=4724018) rfl
  have h199 : Residue 7 2252251 199 645104 := h99.bit (t:=4724708) rfl
  have h399 : Residue 7 2252251 399 950539 := h199.bit (t:=1293423) rfl
  have h799 : Residue 7 2252251 799 826742 := h399.bit (t:=2808155) rfl
  have h1599 : Residue 7 2252251 1599 984122 := h799.bit (t:=2124326) rfl
  have h3199 : Residue 7 2252251 3199 1320351 := h1599.bit (t:=3010087) rfl
  have h6398 : Residue 7 2252251 6398 1155914 := h3199.sq (t:=774037) rfl
  have h12796 : Residue 7 2252251 12796 530901 := h6398.sq (t:=593245) rfl
  have h25593 : Residue 7 2252251 25593 1208599 := h12796.bit (t:=876008) rfl
  have h51187 : Residue 7 2252251 51187 2250464 := h25593.bit (t:=4539893) rfl
  have h102375 : Residue 7 2252251 102375 2083324 := h51187.bit (t:=15740748) rfl
  have h204750 : Residue 7 2252251 204750 311159 := h102375.sq (t:=1927067) rfl
  have f11 : Tests 7 2252251 2252250 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=204750) rfl
    (h204750.miss (by decide) (by decide) (by decide))
  have h10 : Residue 7 2252251 10 943874 := h5.sq (t:=125) rfl
  have h21 : Residue 7 2252251 21 2074220 := h10.bit (t:=2768912) rfl
  have h42 : Residue 7 2252251 42 1360889 := h21.sq (t:=1910261) rfl
  have h84 : Residue 7 2252251 84 1882025 := h42.sq (t:=822296) rfl
  have h169 : Residue 7 2252251 169 850277 := h84.bit (t:=11008598) rfl
  have h338 : Residue 7 2252251 338 657980 := h169.sq (t:=320999) rfl
  have h676 : Residue 7 2252251 676 984176 := h338.sq (t:=192224) rfl
  have h1353 : Residue 7 2252251 1353 2094165 := h676.bit (t:=3010417) rfl
  have h2707 : Residue 7 2252251 2707 1444100 := h1353.bit (t:=13630225) rfl
  have h5414 : Residue 7 2252251 5414 293821 := h2707.sq (t:=925929) rfl
  have h10828 : Residue 7 2252251 10828 1999211 := h5414.sq (t:=38330) rfl
  have h21656 : Residue 7 2252251 21656 2250172 := h10828.sq (t:=1774599) rfl
  have h43312 : Residue 7 2252251 43312 2069990 := h21656.sq (t:=2248094) rfl
  have h86625 : Residue 7 2252251 86625 2102603 := h43312.bit (t:=13317347) rfl
  have h173250 : Residue 7 2252251 173250 392211 := h86625.sq (t:=1962898) rfl
  have f13 : Tests 7 2252251 2252250 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=173250) rfl
    (h173250.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2252250 (((f2.pair f3).pair (f3.pair f5)).pair ((f5.pair f5).pair (f7.pair (f11.pair f13))))

theorem prime_2252251 : Prime 2252251 := lucas (a:=7) (k:=2252250) (by decide) rfl ord_7_2252251_2252250

theorem test_320_2252251 : Case 720719999 Allowed 2252251 320 1 := by
  exact composite_q (nonprime (a:=3) (b:=107) (by decide) (by decide) rfl)

theorem node_320_2252250_1 : Node 720719999 26847 Allowed 320 2252250 1 :=
  leaf (major (b:=1) prime_2252251 rfl test_320_2252251)
theorem node_320_173250_13 : Node 720719999 26847 Allowed 320 173250 13 :=
  fork (r:=13) (m:=1) (a:=320) (b:=173250) Spectrum.Records.prime_13 node_4160_173250_1 node_320_2252250_1
theorem node_320_15750_143 : Node 720719999 26847 Allowed 320 15750 143 :=
  fork (r:=11) (m:=13) (a:=320) (b:=15750) Spectrum.Records.prime_11 node_3520_15750_13 node_320_173250_13
theorem node_320_2250_1001 : Node 720719999 26847 Allowed 320 2250 1001 :=
  fork (r:=7) (m:=143) (a:=320) (b:=2250) Spectrum.Records.prime_7 node_2240_2250_143 node_320_15750_143
theorem node_320_450_5005 : Node 720719999 26847 Allowed 320 450 5005 :=
  fork (r:=5) (m:=1001) (a:=320) (b:=450) five_prime node_1600_450_1001 node_320_2250_1001
theorem node_320_90_25025 : Node 720719999 26847 Allowed 320 90 25025 :=
  fork (r:=5) (m:=5005) (a:=320) (b:=90) five_prime node_1600_90_5005 node_320_450_5005
theorem node_320_18_125125 : Node 720719999 26847 Allowed 320 18 125125 :=
  fork (r:=5) (m:=25025) (a:=320) (b:=18) five_prime node_1600_18_25025 node_320_90_25025
theorem node_64064_11250_1 : Node 720719999 26847 Allowed 64064 11250 1 :=
  prune (by decide) (by decide)
theorem node_4928_146250_1 : Node 720719999 26847 Allowed 4928 146250 1 :=
  leaf (split_factor (a:=119) (b:=1229) (tiny (r:=119) (by decide) (by decide)) (tiny (r:=1229) (by decide) (by decide)))
theorem node_4928_11250_13 : Node 720719999 26847 Allowed 4928 11250 13 :=
  fork (r:=13) (m:=1) (a:=4928) (b:=11250) Spectrum.Records.prime_13 node_64064_11250_1 node_4928_146250_1
theorem node_5824_123750_1 : Node 720719999 26847 Allowed 5824 123750 1 :=
  leaf (split_factor (a:=47) (b:=2633) (tiny (r:=47) (by decide) (by decide)) (tiny (r:=2633) (by decide) (by decide)))
theorem ord_6_1608751_1608750 : Order 6 1608751 1608750 := by
  have h0 := Residue.one 6 1608751
  have h1 : Residue 6 1608751 1 6 := h0.bit (t:=0) rfl
  have h3 : Residue 6 1608751 3 216 := h1.bit (t:=0) rfl
  have h6 : Residue 6 1608751 6 46656 := h3.sq (t:=0) rfl
  have h12 : Residue 6 1608751 12 142233 := h6.sq (t:=1353) rfl
  have h24 : Residue 6 1608751 24 182464 := h12.sq (t:=12575) rfl
  have h49 : Residue 6 1608751 49 56106 := h24.bit (t:=124170) rfl
  have h98 : Residue 6 1608751 98 1166280 := h49.sq (t:=1956) rfl
  have h196 : Residue 6 1608751 196 415394 := h98.sq (t:=845506) rfl
  have h392 : Residue 6 1608751 392 760478 := h196.sq (t:=107258) rfl
  have h785 : Residue 6 1608751 785 653976 := h392.bit (t:=2156928) rfl
  have h1571 : Residue 6 1608751 1571 192613 := h785.bit (t:=1595093) rfl
  have h3142 : Residue 6 1608751 3142 360958 := h1571.sq (t:=23061) rfl
  have h6284 : Residue 6 1608751 6284 1151776 := h3142.sq (t:=80988) rfl
  have h12568 : Residue 6 1608751 12568 618319 := h6284.sq (t:=824607) rfl
  have h25136 : Residue 6 1608751 25136 319362 := h12568.sq (t:=237649) rfl
  have h50273 : Residue 6 1608751 50273 1338125 := h25136.bit (t:=380389) rfl
  have h100546 : Residue 6 1608751 100546 42601 := h50273.sq (t:=1113024) rfl
  have h201093 : Residue 6 1608751 201093 1044438 := h100546.bit (t:=6768) rfl
  have h402187 : Residue 6 1608751 402187 714126 := h201093.bit (t:=4068438) rfl
  have h804375 : Residue 6 1608751 804375 1608750 := h402187.bit (t:=1902006) rfl
  have h1608750 : Residue 6 1608751 1608750 1 := h804375.sq (t:=1608749) rfl
  have f2 : Tests 6 1608751 1608750 2 := Tests.leaf primeTwo.arith (t:=804375) rfl
    (h804375.miss (by decide) (by decide) (by decide))
  have h2 : Residue 6 1608751 2 36 := h1.sq (t:=0) rfl
  have h4 : Residue 6 1608751 4 1296 := h2.sq (t:=0) rfl
  have h8 : Residue 6 1608751 8 70865 := h4.sq (t:=1) rfl
  have h16 : Residue 6 1608751 16 936354 := h8.sq (t:=3121) rfl
  have h32 : Residue 6 1608751 32 779573 := h16.sq (t:=544993) rfl
  have h65 : Residue 6 1608751 65 1313619 := h32.bit (t:=2266605) rfl
  have h130 : Residue 6 1608751 130 292031 := h65.sq (t:=1072630) rfl
  have h261 : Residue 6 1608751 261 416698 := h130.bit (t:=318068) rfl
  have h523 : Residue 6 1608751 523 1017877 := h261.bit (t:=647597) rfl
  have h1047 : Residue 6 1608751 1047 824883 := h523.bit (t:=3864141) rfl
  have h2094 : Residue 6 1608751 2094 1075733 := h1047.sq (t:=422956) rfl
  have h4189 : Residue 6 1608751 4189 482834 := h2094.bit (t:=4315900) rfl
  have h8378 : Residue 6 1608751 8378 1346644 := h4189.sq (t:=144912) rfl
  have h16757 : Residue 6 1608751 16757 1469221 := h8378.bit (t:=6763445) rfl
  have h33515 : Residue 6 1608751 33515 315290 := h16757.bit (t:=8050756) rfl
  have h67031 : Residue 6 1608751 67031 662599 := h33515.bit (t:=370751) rfl
  have h134062 : Residue 6 1608751 134062 1243146 := h67031.sq (t:=272905) rfl
  have h268125 : Residue 6 1608751 268125 1112626 := h134062.bit (t:=5763770) rfl
  have h536250 : Residue 6 1608751 536250 1112625 := h268125.sq (t:=769501) rfl
  have f3 : Tests 6 1608751 1608750 3 := Tests.leaf primeThree.arith (t:=536250) rfl
    (h536250.miss (by decide) (by decide) (by decide))
  have h9 : Residue 6 1608751 9 425190 := h4.bit (t:=6) rfl
  have h19 : Residue 6 1608751 19 1158589 := h9.bit (t:=674261) rfl
  have h39 : Residue 6 1608751 39 256676 := h19.bit (t:=5006350) rfl
  have h78 : Residue 6 1608751 78 998024 := h39.sq (t:=40952) rfl
  have h157 : Residue 6 1608751 157 947580 := h78.bit (t:=3714876) rfl
  have h314 : Residue 6 1608751 314 1182011 := h157.sq (t:=558139) rfl
  have h628 : Residue 6 1608751 628 1240653 := h314.sq (t:=868468) rfl
  have h1256 : Residue 6 1608751 1256 693380 := h628.sq (t:=956779) rfl
  have h2513 : Residue 6 1608751 2513 310798 := h1256.bit (t:=1793102) rfl
  have h5027 : Residue 6 1608751 5027 528062 := h2513.bit (t:=360262) rfl
  have h10054 : Residue 6 1608751 10054 1447512 := h5027.sq (t:=173332) rfl
  have h20109 : Residue 6 1608751 20109 376264 := h10054.bit (t:=7814600) rfl
  have h40218 : Residue 6 1608751 40218 1292194 := h20109.sq (t:=88002) rfl
  have h80437 : Residue 6 1608751 80437 233007 := h40218.bit (t:=6227559) rfl
  have h160875 : Residue 6 1608751 160875 799806 := h80437.bit (t:=202488) rfl
  have h321750 : Residue 6 1608751 321750 368755 := h160875.sq (t:=397631) rfl
  have f5 : Tests 6 1608751 1608750 5 := Tests.leaf five_prime.arith (t:=321750) rfl
    (h321750.miss (by decide) (by decide) (by decide))
  have h17 : Residue 6 1608751 17 791871 := h8.bit (t:=18729) rfl
  have h35 : Residue 6 1608751 35 1077664 := h17.bit (t:=2338682) rfl
  have h71 : Residue 6 1608751 71 1229968 := h35.bit (t:=4331408) rfl
  have h142 : Residue 6 1608751 142 103154 := h71.sq (t:=940370) rfl
  have h285 : Residue 6 1608751 285 1202861 := h142.bit (t:=39685) rfl
  have h571 : Residue 6 1608751 571 796911 := h285.bit (t:=5396265) rfl
  have h1142 : Residue 6 1608751 1142 1423414 := h571.sq (t:=394757) rfl
  have h2285 : Residue 6 1608751 2285 122053 := h1142.bit (t:=7556573) rfl
  have h4570 : Residue 6 1608751 4570 1509300 := h2285.sq (t:=9259) rfl
  have h9140 : Residue 6 1608751 9140 1509004 := h4570.sq (t:=1415996) rfl
  have h18281 : Residue 6 1608751 18281 860697 := h9140.bit (t:=8492649) rfl
  have h36562 : Residue 6 1608751 36562 56578 := h18281.sq (t:=460481) rfl
  have h73125 : Residue 6 1608751 73125 1151066 := h36562.bit (t:=11938) rfl
  have h146250 : Residue 6 1608751 146250 91515 := h73125.sq (t:=823591) rfl
  have f11 : Tests 6 1608751 1608750 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=146250) rfl
    (h146250.miss (by decide) (by decide) (by decide))
  have h7 : Residue 6 1608751 7 279936 := h3.bit (t:=0) rfl
  have h15 : Residue 6 1608751 15 156059 := h7.bit (t:=292267) rfl
  have h30 : Residue 6 1608751 30 1138843 := h15.sq (t:=15138) rfl
  have h60 : Residue 6 1608751 60 1192457 := h30.sq (t:=806192) rfl
  have h120 : Residue 6 1608751 120 1210463 := h60.sq (t:=883886) rfl
  have h241 : Residue 6 1608751 241 152775 := h120.bit (t:=5464689) rfl
  have h483 : Residue 6 1608751 483 1037951 := h241.bit (t:=87049) rfl
  have h966 : Residue 6 1608751 966 343725 := h483.sq (t:=669676) rfl
  have h1933 : Residue 6 1608751 1933 1213110 := h966.bit (t:=440640) rfl
  have h3867 : Residue 6 1608751 3867 362735 := h1933.bit (t:=5488615) rfl
  have h7734 : Residue 6 1608751 7734 153437 := h3867.sq (t:=81788) rfl
  have h15468 : Residue 6 1608751 15468 450835 := h7734.sq (t:=14634) rfl
  have h30937 : Residue 6 1608751 30937 1096551 := h15468.bit (t:=758049) rfl
  have h61875 : Residue 6 1608751 61875 971544 := h30937.bit (t:=4484562) rfl
  have h123750 : Residue 6 1608751 123750 95959 := h61875.sq (t:=586727) rfl
  have f13 : Tests 6 1608751 1608750 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=123750) rfl
    (h123750.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1608750 (((f2.pair f3).pair (f3.pair f5)).pair ((f5.pair f5).pair (f5.pair (f11.pair f13))))

theorem prime_1608751 : Prime 1608751 := lucas (a:=6) (k:=1608750) (by decide) rfl ord_6_1608751_1608750

theorem test_448_1608751 : Case 720719999 Allowed 1608751 448 1 := by
  have h0 := Residue.one 1608751 449
  have h1 : Residue 1608751 449 1 433 := h0.bit (t:=3582) rfl
  have h3 : Residue 1608751 449 3 394 := h1.bit (t:=671766405) rfl
  have h7 : Residue 1608751 449 7 92 := h3.bit (t:=556205056) rfl
  have h14 : Residue 1608751 449 14 382 := h7.sq (t:=18) rfl
  have h28 : Residue 1608751 449 28 448 := h14.sq (t:=324) rfl
  have h56 : Residue 1608751 449 56 1 := h28.sq (t:=447) rfl
  have h112 : Residue 1608751 449 112 1 := h56.sq (t:=0) rfl
  have h224 : Residue 1608751 449 224 1 := h112.sq (t:=0) rfl
  exact early (i:=224) (by decide) (by decide) h224

theorem node_448_1608750_1 : Node 720719999 26847 Allowed 448 1608750 1 :=
  leaf (major (b:=1) prime_1608751 rfl test_448_1608751)
theorem node_448_123750_13 : Node 720719999 26847 Allowed 448 123750 13 :=
  fork (r:=13) (m:=1) (a:=448) (b:=123750) Spectrum.Records.prime_13 node_5824_123750_1 node_448_1608750_1
theorem node_448_11250_143 : Node 720719999 26847 Allowed 448 11250 143 :=
  fork (r:=11) (m:=13) (a:=448) (b:=11250) Spectrum.Records.prime_11 node_4928_11250_13 node_448_123750_13
theorem node_9152_78750_1 : Node 720719999 26847 Allowed 9152 78750 1 :=
  leaf (split_factor (a:=61) (b:=1291) (tiny (r:=61) (by decide) (by decide)) (tiny (r:=1291) (by decide) (by decide)))
theorem ord_3_1023751_1023750 : Order 3 1023751 1023750 := by
  have h0 := Residue.one 3 1023751
  have h1 : Residue 3 1023751 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 1023751 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 1023751 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 1023751 15 16393 := h7.bit (t:=14) rfl
  have h31 : Residue 3 1023751 31 499310 := h15.bit (t:=787) rfl
  have h62 : Residue 3 1023751 62 490074 := h31.sq (t:=243526) rfl
  have h124 : Residue 3 1023751 124 540876 := h62.sq (t:=234600) rfl
  have h249 : Residue 3 1023751 249 308599 := h124.bit (t:=857279) rfl
  have h499 : Residue 3 1023751 499 813082 := h249.bit (t:=279071) rfl
  have h999 : Residue 3 1023751 999 346378 := h499.bit (t:=1937294) rfl
  have h1999 : Residue 3 1023751 1999 732570 := h999.bit (t:=351582) rfl
  have h3999 : Residue 3 1023751 3999 1022076 := h1999.bit (t:=1572624) rfl
  have h7998 : Residue 3 1023751 7998 758123 := h3999.sq (t:=1020403) rfl
  have h15996 : Residue 3 1023751 15996 291713 := h7998.sq (t:=561416) rfl
  have h31992 : Residue 3 1023751 31992 243747 := h15996.sq (t:=83122) rfl
  have h63984 : Residue 3 1023751 63984 234475 := h31992.sq (t:=58034) rfl
  have h127968 : Residue 3 1023751 127968 25672 := h63984.sq (t:=53703) rfl
  have h255937 : Residue 3 1023751 255937 291571 := h127968.bit (t:=1931) rfl
  have h511875 : Residue 3 1023751 511875 1023750 := h255937.bit (t:=249123) rfl
  have h1023750 : Residue 3 1023751 1023750 1 := h511875.sq (t:=1023749) rfl
  have f2 : Tests 3 1023751 1023750 2 := Tests.leaf primeTwo.arith (t:=511875) rfl
    (h511875.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 1023751 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 1023751 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 1023751 10 59049 := h5.sq (t:=0) rfl
  have h20 : Residue 3 1023751 20 912246 := h10.sq (t:=3405) rfl
  have h41 : Residue 3 1023751 41 751141 := h20.bit (t:=2438657) rfl
  have h83 : Residue 3 1023751 83 238524 := h41.bit (t:=1653369) rfl
  have h166 : Residue 3 1023751 166 784253 := h83.sq (t:=55573) rfl
  have h333 : Residue 3 1023751 333 689177 := h166.bit (t:=1802350) rfl
  have h666 : Residue 3 1023751 666 779634 := h333.sq (t:=463945) rfl
  have h1333 : Residue 3 1023751 1333 668186 := h666.bit (t:=1781182) rfl
  have h2666 : Residue 3 1023751 2666 386982 := h1333.sq (t:=436114) rfl
  have h5332 : Residue 3 1023751 5332 772044 := h2666.sq (t:=146280) rfl
  have h10664 : Residue 3 1023751 10664 559463 := h5332.sq (t:=582223) rfl
  have h21328 : Residue 3 1023751 21328 288882 := h10664.sq (t:=305737) rfl
  have h42656 : Residue 3 1023751 42656 723408 := h21328.sq (t:=81516) rfl
  have h85312 : Residue 3 1023751 85312 145786 := h42656.sq (t:=511178) rfl
  have h170625 : Residue 3 1023751 170625 437357 := h85312.bit (t:=62281) rfl
  have h341250 : Residue 3 1023751 341250 437356 := h170625.sq (t:=186843) rfl
  have f3 : Tests 3 1023751 1023750 3 := Tests.leaf primeThree.arith (t:=341250) rfl
    (h341250.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 1023751 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 1023751 12 531441 := h6.sq (t:=0) rfl
  have h24 : Residue 3 1023751 24 181854 := h12.sq (t:=275877) rfl
  have h49 : Residue 3 1023751 49 922538 := h24.bit (t:=96910) rfl
  have h99 : Residue 3 1023751 99 232838 := h49.bit (t:=2493994) rfl
  have h199 : Residue 3 1023751 199 352615 := h99.bit (t:=158867) rfl
  have h399 : Residue 3 1023751 399 147817 := h199.bit (t:=364358) rfl
  have h799 : Residue 3 1023751 799 867439 := h399.bit (t:=64028) rfl
  have h1599 : Residue 3 1023751 1599 776183 := h799.bit (t:=2204980) rfl
  have h3199 : Residue 3 1023751 3199 993019 := h1599.bit (t:=1765448) rfl
  have h6398 : Residue 3 1023751 6398 557402 := h3199.sq (t:=963209) rfl
  have h12796 : Residue 3 1023751 12796 846116 := h6398.sq (t:=303488) rfl
  have h25593 : Residue 3 1023751 25593 419709 := h12796.bit (t:=2097909) rfl
  have h51187 : Residue 3 1023751 51187 525337 := h25593.bit (t:=516206) rfl
  have h102375 : Residue 3 1023751 102375 791979 := h51187.bit (t:=808728) rfl
  have h204750 : Residue 3 1023751 204750 1021263 := h102375.sq (t:=612678) rfl
  have f5 : Tests 3 1023751 1023750 5 := Tests.leaf five_prime.arith (t:=204750) rfl
    (h204750.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 1023751 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 1023751 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 1023751 17 147537 := h8.bit (t:=126) rfl
  have h35 : Residue 3 1023751 35 517821 := h17.bit (t:=63786) rfl
  have h71 : Residue 3 1023751 71 344620 := h35.bit (t:=785753) rfl
  have h142 : Residue 3 1023751 142 662143 := h71.sq (t:=116007) rfl
  have h285 : Residue 3 1023751 285 128812 := h142.bit (t:=1284785) rfl
  have h571 : Residue 3 1023751 571 772910 := h285.bit (t:=48622) rfl
  have h1142 : Residue 3 1023751 1142 447070 := h571.sq (t:=583530) rfl
  have h2285 : Residue 3 1023751 2285 722747 := h1142.bit (t:=585703) rfl
  have h4570 : Residue 3 1023751 4570 420765 := h2285.sq (t:=510244) rfl
  have h9140 : Residue 3 1023751 9140 806040 := h4570.sq (t:=172935) rfl
  have h18281 : Residue 3 1023751 18281 343418 := h9140.bit (t:=1903882) rfl
  have h36562 : Residue 3 1023751 36562 831275 := h18281.sq (t:=115199) rfl
  have h73125 : Residue 3 1023751 73125 575666 := h36562.bit (t:=2024959) rfl
  have h146250 : Residue 3 1023751 146250 73603 := h73125.sq (t:=323703) rfl
  have f7 : Tests 3 1023751 1023750 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=146250) rfl
    (h146250.miss (by decide) (by decide) (by decide))
  have h9 : Residue 3 1023751 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 1023751 19 304082 := h9.bit (t:=1135) rfl
  have h38 : Residue 3 1023751 38 672404 := h19.sq (t:=90320) rfl
  have h76 : Residue 3 1023751 76 818829 := h38.sq (t:=441637) rfl
  have h153 : Residue 3 1023751 153 375196 := h76.bit (t:=1964777) rfl
  have h307 : Residue 3 1023751 307 400230 := h153.bit (t:=412518) rfl
  have h615 : Residue 3 1023751 615 368047 := h307.bit (t:=469403) rfl
  have h1230 : Residue 3 1023751 1230 980644 := h615.sq (t:=132315) rfl
  have h2460 : Residue 3 1023751 2460 105384 := h1230.sq (t:=939352) rfl
  have h4921 : Residue 3 1023751 4921 409824 := h2460.bit (t:=32544) rfl
  have h9843 : Residue 3 1023751 9843 437001 := h4921.bit (t:=492177) rfl
  have h19687 : Residue 3 1023751 19687 134885 := h9843.bit (t:=559618) rfl
  have h39375 : Residue 3 1023751 39375 605110 := h19687.bit (t:=53315) rfl
  have h78750 : Residue 3 1023751 78750 258187 := h39375.sq (t:=357663) rfl
  have f13 : Tests 3 1023751 1023750 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=78750) rfl
    (h78750.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1023750 (((f2.pair f3).pair (f3.pair f5)).pair ((f5.pair f5).pair (f5.pair (f7.pair f13))))

theorem prime_1023751 : Prime 1023751 := lucas (a:=3) (k:=1023750) (by decide) rfl ord_3_1023751_1023750

theorem test_704_1023751 : Case 720719999 Allowed 1023751 704 1 := by
  exact composite_q (nonprime (a:=3) (b:=235) (by decide) (by decide) rfl)

theorem node_704_1023750_1 : Node 720719999 26847 Allowed 704 1023750 1 :=
  leaf (major (b:=1) prime_1023751 rfl test_704_1023751)
theorem node_704_78750_13 : Node 720719999 26847 Allowed 704 78750 13 :=
  fork (r:=13) (m:=1) (a:=704) (b:=78750) Spectrum.Records.prime_13 node_9152_78750_1 node_704_1023750_1
theorem node_832_866250_1 : Node 720719999 26847 Allowed 832 866250 1 :=
  leaf (split_factor (a:=137) (b:=6323) (tiny (r:=137) (by decide) (by decide)) (tiny (r:=6323) (by decide) (by decide)))
theorem ord_5_433_432 : Order 5 433 432 := by
  have h0 := Residue.one 5 433
  have h1 : Residue 5 433 1 5 := h0.bit (t:=0) rfl
  have h3 : Residue 5 433 3 125 := h1.bit (t:=0) rfl
  have h6 : Residue 5 433 6 37 := h3.sq (t:=36) rfl
  have h13 : Residue 5 433 13 350 := h6.bit (t:=15) rfl
  have h27 : Residue 5 433 27 238 := h13.bit (t:=1414) rfl
  have h54 : Residue 5 433 54 354 := h27.sq (t:=130) rfl
  have h108 : Residue 5 433 108 179 := h54.sq (t:=289) rfl
  have h216 : Residue 5 433 216 432 := h108.sq (t:=73) rfl
  have h432 : Residue 5 433 432 1 := h216.sq (t:=431) rfl
  have f2 : Tests 5 433 432 2 := Tests.leaf primeTwo.arith (t:=216) rfl
    (h216.miss (by decide) (by decide) (by decide))
  have h2 : Residue 5 433 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 433 4 192 := h2.sq (t:=1) rfl
  have h9 : Residue 5 433 9 295 := h4.bit (t:=425) rfl
  have h18 : Residue 5 433 18 425 := h9.sq (t:=200) rfl
  have h36 : Residue 5 433 36 64 := h18.sq (t:=417) rfl
  have h72 : Residue 5 433 72 199 := h36.sq (t:=9) rfl
  have h144 : Residue 5 433 144 198 := h72.sq (t:=91) rfl
  have f3 : Tests 5 433 432 3 := Tests.leaf primeThree.arith (t:=144) rfl
    (h144.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h432 ((f2.pair (f2.pair f2)).pair ((f2.pair f3).pair (f3.pair f3)))

theorem prime_433 : Prime 433 := lucas (a:=5) (k:=432) (by decide) rfl ord_5_433_432

theorem ord_2_1733_1732 : Order 2 1733 1732 := by
  have h0 := Residue.one 2 1733
  have h1 : Residue 2 1733 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 1733 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 1733 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 1733 13 1260 := h6.bit (t:=4) rfl
  have h27 : Residue 2 1733 27 344 := h13.bit (t:=1832) rfl
  have h54 : Residue 2 1733 54 492 := h27.sq (t:=68) rfl
  have h108 : Residue 2 1733 108 1177 := h54.sq (t:=139) rfl
  have h216 : Residue 2 1733 216 662 := h108.sq (t:=799) rfl
  have h433 : Residue 2 1733 433 1323 := h216.bit (t:=505) rfl
  have h866 : Residue 2 1733 866 1732 := h433.sq (t:=1009) rfl
  have h1732 : Residue 2 1733 1732 1 := h866.sq (t:=1731) rfl
  have f2 : Tests 2 1733 1732 2 := Tests.leaf primeTwo.arith (t:=866) rfl
    (h866.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 1733 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 1733 4 16 := h2.sq (t:=0) rfl
  have f433 : Tests 2 1733 1732 433 := Tests.leaf prime_433.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1732 (f2.pair (f2.pair f433))

theorem prime_1733 : Prime 1733 := lucas (a:=2) (k:=1732) (by decide) rfl ord_2_1733_1732

theorem ord_2_3467_3466 : Order 2 3467 3466 := by
  have h0 := Residue.one 2 3467
  have h1 : Residue 2 3467 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 3467 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 3467 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 3467 13 1258 := h6.bit (t:=2) rfl
  have h27 : Residue 2 3467 27 3224 := h13.bit (t:=912) rfl
  have h54 : Residue 2 3467 54 110 := h27.sq (t:=2998) rfl
  have h108 : Residue 2 3467 108 1699 := h54.sq (t:=3) rfl
  have h216 : Residue 2 3467 216 2057 := h108.sq (t:=832) rfl
  have h433 : Residue 2 3467 433 3018 := h216.bit (t:=2440) rfl
  have h866 : Residue 2 3467 866 515 := h433.sq (t:=2627) rfl
  have h1733 : Residue 2 3467 1733 3466 := h866.bit (t:=152) rfl
  have h3466 : Residue 2 3467 3466 1 := h1733.sq (t:=3465) rfl
  have f2 : Tests 2 3467 3466 2 := Tests.leaf primeTwo.arith (t:=1733) rfl
    (h1733.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 3467 2 4 := h1.sq (t:=0) rfl
  have f1733 : Tests 2 3467 3466 1733 := Tests.leaf prime_1733.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h3466 (f2.pair f1733)

theorem prime_3467 : Prime 3467 := lucas (a:=2) (k:=3466) (by decide) rfl ord_2_3467_3466

theorem ord_3_27737_27736 : Order 3 27737 27736 := by
  have h0 := Residue.one 3 27737
  have h1 : Residue 3 27737 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 27737 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 27737 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 27737 13 13314 := h6.bit (t:=57) rfl
  have h27 : Residue 3 27737 27 14024 := h13.bit (t:=19172) rfl
  have h54 : Residue 3 27737 54 17246 := h27.sq (t:=7090) rfl
  have h108 : Residue 3 27737 108 665 := h54.sq (t:=10723) rfl
  have h216 : Residue 3 27737 216 26170 := h108.sq (t:=15) rfl
  have h433 : Residue 3 27737 433 16162 := h216.bit (t:=74074) rfl
  have h866 : Residue 3 27737 866 10915 := h433.sq (t:=9417) rfl
  have h1733 : Residue 3 27737 1733 20430 := h866.bit (t:=12885) rfl
  have h3467 : Residue 3 27737 3467 23309 := h1733.bit (t:=45143) rfl
  have h6934 : Residue 3 27737 6934 24862 := h3467.sq (t:=19587) rfl
  have h13868 : Residue 3 27737 13868 27736 := h6934.sq (t:=22284) rfl
  have h27736 : Residue 3 27737 27736 1 := h13868.sq (t:=27735) rfl
  have f2 : Tests 3 27737 27736 2 := Tests.leaf primeTwo.arith (t:=13868) rfl
    (h13868.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 27737 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 27737 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 27737 8 6561 := h4.sq (t:=0) rfl
  have f3467 : Tests 3 27737 27736 3467 := Tests.leaf prime_3467.arith (t:=8) rfl
    (h8.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h27736 ((f2.pair f2).pair (f2.pair f3467))

theorem prime_27737 : Prime 27737 := lucas (a:=3) (k:=27736) (by decide) rfl ord_3_27737_27736

theorem ord_7_388319_388318 : Order 7 388319 388318 := by
  have h0 := Residue.one 7 388319
  have h1 : Residue 7 388319 1 7 := h0.bit (t:=0) rfl
  have h2 : Residue 7 388319 2 49 := h1.sq (t:=0) rfl
  have h5 : Residue 7 388319 5 16807 := h2.bit (t:=0) rfl
  have h11 : Residue 7 388319 11 6395 := h5.bit (t:=5092) rfl
  have h23 : Residue 7 388319 23 81072 := h11.bit (t:=737) rfl
  have h47 : Residue 7 388319 47 260849 := h23.bit (t:=118481) rfl
  have h94 : Residue 7 388319 94 168983 := h47.sq (t:=175222) rfl
  have h189 : Residue 7 388319 189 351411 := h94.bit (t:=514748) rfl
  have h379 : Residue 7 388319 379 230203 := h189.bit (t:=2226076) rfl
  have h758 : Residue 7 388319 758 303917 := h379.sq (t:=136468) rfl
  have h1516 : Residue 7 388319 1516 373868 := h758.sq (t:=237859) rfl
  have h3033 : Residue 7 388319 3033 187091 := h1516.bit (t:=2519683) rfl
  have h6067 : Residue 7 388319 6067 161666 := h3033.bit (t:=630979) rfl
  have h12134 : Residue 7 388319 12134 85261 := h6067.sq (t:=67305) rfl
  have h24269 : Residue 7 388319 24269 356768 := h12134.bit (t:=131041) rfl
  have h48539 : Residue 7 388319 48539 263071 := h24269.bit (t:=2294463) rfl
  have h97079 : Residue 7 388319 97079 195389 := h48539.bit (t:=1247542) rfl
  have h194159 : Residue 7 388319 194159 388318 := h97079.bit (t:=688191) rfl
  have h388318 : Residue 7 388319 388318 1 := h194159.sq (t:=388317) rfl
  have f2 : Tests 7 388319 388318 2 := Tests.leaf primeTwo.arith (t:=194159) rfl
    (h194159.miss (by decide) (by decide) (by decide))
  have h3 : Residue 7 388319 3 343 := h1.bit (t:=0) rfl
  have h6 : Residue 7 388319 6 117649 := h3.sq (t:=0) rfl
  have h13 : Residue 7 388319 13 313355 := h6.bit (t:=249508) rfl
  have h27 : Residue 7 388319 27 106053 := h13.bit (t:=1770038) rfl
  have h54 : Residue 7 388319 54 355612 := h27.sq (t:=28963) rfl
  have h108 : Residue 7 388319 108 317323 := h54.sq (t:=325659) rfl
  have h216 : Residue 7 388319 216 51396 := h108.sq (t:=259307) rfl
  have h433 : Residue 7 388319 433 255889 := h216.bit (t:=47617) rfl
  have h866 : Residue 7 388319 866 53903 := h433.sq (t:=168622) rfl
  have h1733 : Residue 7 388319 1733 137919 := h866.bit (t:=52376) rfl
  have h3467 : Residue 7 388319 3467 75379 := h1733.bit (t:=342892) rfl
  have h6934 : Residue 7 388319 6934 110033 := h3467.sq (t:=14632) rfl
  have h13868 : Residue 7 388319 13868 251307 := h6934.sq (t:=31178) rfl
  have h27737 : Residue 7 388319 27737 32365 := h13868.bit (t:=1138462) rfl
  have h55474 : Residue 7 388319 55474 196882 := h27737.sq (t:=2697) rfl
  have f7 : Tests 7 388319 388318 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=55474) rfl
    (h55474.miss (by decide) (by decide) (by decide))
  have h7 : Residue 7 388319 7 46905 := h3.bit (t:=2) rfl
  have h14 : Residue 7 388319 14 251890 := h7.sq (t:=5665) rfl
  have f27737 : Tests 7 388319 388318 27737 := Tests.leaf prime_27737.arith (t:=14) rfl
    (h14.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h388318 (f2.pair (f7.pair f27737))

theorem prime_388319 : Prime 388319 := lucas (a:=7) (k:=388318) (by decide) rfl ord_7_388319_388318

theorem test_64_388319 : Case 720719999 Allowed 388319 64 29 := by
  exact composite_q (nonprime (a:=3) (b:=619) (by decide) (by decide) rfl)

theorem node_64_11261250_1 : Node 720719999 26847 Allowed 64 11261250 1 :=
  leaf (split_factor (a:=388319) (b:=29) (major (b:=29) prime_388319 rfl test_64_388319) (tiny (r:=29) (by decide) (by decide)))
theorem node_64_866250_13 : Node 720719999 26847 Allowed 64 866250 13 :=
  fork (r:=13) (m:=1) (a:=64) (b:=866250) Spectrum.Records.prime_13 node_832_866250_1 node_64_11261250_1
theorem node_64_78750_143 : Node 720719999 26847 Allowed 64 78750 143 :=
  fork (r:=11) (m:=13) (a:=64) (b:=78750) Spectrum.Records.prime_11 node_704_78750_13 node_64_866250_13
theorem node_64_11250_1001 : Node 720719999 26847 Allowed 64 11250 1001 :=
  fork (r:=7) (m:=143) (a:=64) (b:=11250) Spectrum.Records.prime_7 node_448_11250_143 node_64_78750_143
theorem node_64_2250_5005 : Node 720719999 26847 Allowed 64 2250 5005 :=
  fork (r:=5) (m:=1001) (a:=64) (b:=2250) five_prime node_320_2250_1001 node_64_11250_1001
theorem node_64_450_25025 : Node 720719999 26847 Allowed 64 450 25025 :=
  fork (r:=5) (m:=5005) (a:=64) (b:=450) five_prime node_320_450_5005 node_64_2250_5005
theorem node_64_90_125125 : Node 720719999 26847 Allowed 64 90 125125 :=
  fork (r:=5) (m:=25025) (a:=64) (b:=90) five_prime node_320_90_25025 node_64_450_25025
theorem node_64_18_625625 : Node 720719999 26847 Allowed 64 18 625625 :=
  fork (r:=5) (m:=125125) (a:=64) (b:=18) five_prime node_320_18_125125 node_64_90_125125
theorem node_64_6_1876875 : Node 720719999 26847 Allowed 64 6 1876875 :=
  fork (r:=3) (m:=625625) (a:=64) (b:=6) primeThree node_192_6_625625 node_64_18_625625
theorem node_64_2_5630625 : Node 720719999 26847 Allowed 64 2 5630625 :=
  fork (r:=3) (m:=1876875) (a:=64) (b:=2) primeThree node_192_2_1876875 node_64_6_1876875
theorem node_64_1_11261250 : Node 720719999 26847 Allowed 64 1 11261250 :=
  fork (r:=2) (m:=5630625) (a:=64) (b:=1) primeTwo node_128_1_5630625 node_64_2_5630625
theorem node_36000_4_5005 : Node 720719999 26847 Allowed 36000 4 5005 :=
  prune (by decide) (by decide)
theorem node_36000_20_1001 : Node 720719999 26847 Allowed 36000 20 1001 :=
  prune (by decide) (by decide)
theorem node_50400_100_143 : Node 720719999 26847 Allowed 50400 100 143 :=
  prune (by decide) (by decide)
theorem node_79200_700_13 : Node 720719999 26847 Allowed 79200 700 13 :=
  prune (by decide) (by decide)
theorem node_93600_7700_1 : Node 720719999 26847 Allowed 93600 7700 1 :=
  prune (by decide) (by decide)
theorem node_7200_100100_1 : Node 720719999 26847 Allowed 7200 100100 1 :=
  leaf (split_factor (a:=183) (b:=547) (tiny (r:=183) (by decide) (by decide)) (tiny (r:=547) (by decide) (by decide)))
theorem node_7200_7700_13 : Node 720719999 26847 Allowed 7200 7700 13 :=
  fork (r:=13) (m:=1) (a:=7200) (b:=7700) Spectrum.Records.prime_13 node_93600_7700_1 node_7200_100100_1
theorem node_7200_700_143 : Node 720719999 26847 Allowed 7200 700 143 :=
  fork (r:=11) (m:=13) (a:=7200) (b:=700) Spectrum.Records.prime_11 node_79200_700_13 node_7200_7700_13
theorem node_7200_100_1001 : Node 720719999 26847 Allowed 7200 100 1001 :=
  fork (r:=7) (m:=143) (a:=7200) (b:=100) Spectrum.Records.prime_7 node_50400_100_143 node_7200_700_143
theorem node_7200_20_5005 : Node 720719999 26847 Allowed 7200 20 5005 :=
  fork (r:=5) (m:=1001) (a:=7200) (b:=20) five_prime node_36000_20_1001 node_7200_100_1001
theorem node_7200_4_25025 : Node 720719999 26847 Allowed 7200 4 25025 :=
  fork (r:=5) (m:=5005) (a:=7200) (b:=4) five_prime node_36000_4_5005 node_7200_20_5005
theorem node_110880_500_13 : Node 720719999 26847 Allowed 110880 500 13 :=
  prune (by decide) (by decide)
theorem node_131040_5500_1 : Node 720719999 26847 Allowed 131040 5500 1 :=
  prune (by decide) (by decide)
theorem node_10080_71500_1 : Node 720719999 26847 Allowed 10080 71500 1 :=
  leaf (split_factor (a:=127) (b:=563) (tiny (r:=127) (by decide) (by decide)) (tiny (r:=563) (by decide) (by decide)))
theorem node_10080_5500_13 : Node 720719999 26847 Allowed 10080 5500 13 :=
  fork (r:=13) (m:=1) (a:=10080) (b:=5500) Spectrum.Records.prime_13 node_131040_5500_1 node_10080_71500_1
theorem node_10080_500_143 : Node 720719999 26847 Allowed 10080 500 143 :=
  fork (r:=11) (m:=13) (a:=10080) (b:=500) Spectrum.Records.prime_11 node_110880_500_13 node_10080_5500_13
theorem node_205920_3500_1 : Node 720719999 26847 Allowed 205920 3500 1 :=
  prune (by decide) (by decide)
theorem node_15840_45500_1 : Node 720719999 26847 Allowed 15840 45500 1 :=
  leaf (split_factor (a:=87) (b:=523) (tiny (r:=87) (by decide) (by decide)) (tiny (r:=523) (by decide) (by decide)))
theorem node_15840_3500_13 : Node 720719999 26847 Allowed 15840 3500 13 :=
  fork (r:=13) (m:=1) (a:=15840) (b:=3500) Spectrum.Records.prime_13 node_205920_3500_1 node_15840_45500_1
theorem ord_2_38501_38500 : Order 2 38501 38500 := by
  have h0 := Residue.one 2 38501
  have h1 : Residue 2 38501 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 38501 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 38501 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 38501 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 38501 18 31138 := h9.sq (t:=6) rfl
  have h37 : Residue 2 38501 37 8722 := h18.bit (t:=50366) rfl
  have h75 : Residue 2 38501 75 29117 := h37.bit (t:=3951) rfl
  have h150 : Residue 2 38501 150 7669 := h75.sq (t:=22020) rfl
  have h300 : Residue 2 38501 300 22534 := h150.sq (t:=1527) rfl
  have h601 : Residue 2 38501 601 21435 := h300.bit (t:=26377) rfl
  have h1203 : Residue 2 38501 1203 15083 := h601.bit (t:=23867) rfl
  have h2406 : Residue 2 38501 2406 32981 := h1203.sq (t:=5908) rfl
  have h4812 : Residue 2 38501 4812 16109 := h2406.sq (t:=28252) rfl
  have h9625 : Residue 2 38501 9625 6282 := h4812.bit (t:=13480) rfl
  have h19250 : Residue 2 38501 19250 38500 := h9625.sq (t:=1024) rfl
  have h38500 : Residue 2 38501 38500 1 := h19250.sq (t:=38499) rfl
  have f2 : Tests 2 38501 38500 2 := Tests.leaf primeTwo.arith (t:=19250) rfl
    (h19250.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 38501 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 38501 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 38501 15 32768 := h7.bit (t:=0) rfl
  have h30 : Residue 2 38501 30 25936 := h15.sq (t:=27888) rfl
  have h60 : Residue 2 38501 60 25125 := h30.sq (t:=17471) rfl
  have h120 : Residue 2 38501 120 3229 := h60.sq (t:=16396) rfl
  have h240 : Residue 2 38501 240 31171 := h120.sq (t:=270) rfl
  have h481 : Residue 2 38501 481 1509 := h240.bit (t:=50473) rfl
  have h962 : Residue 2 38501 962 5522 := h481.sq (t:=59) rfl
  have h1925 : Residue 2 38501 1925 37885 := h962.bit (t:=1583) rfl
  have h3850 : Residue 2 38501 3850 32947 := h1925.sq (t:=37278) rfl
  have h7700 : Residue 2 38501 7700 7615 := h3850.sq (t:=28194) rfl
  have f5 : Tests 2 38501 38500 5 := Tests.leaf five_prime.arith (t:=7700) rfl
    (h7700.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 38501 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 38501 10 1024 := h5.sq (t:=0) rfl
  have h21 : Residue 2 38501 21 18098 := h10.bit (t:=54) rfl
  have h42 : Residue 2 38501 42 9597 := h21.sq (t:=8507) rfl
  have h85 : Residue 2 38501 85 16034 := h42.bit (t:=4784) rfl
  have h171 : Residue 2 38501 171 35958 := h85.bit (t:=13354) rfl
  have h343 : Residue 2 38501 343 35863 := h171.bit (t:=67165) rfl
  have h687 : Residue 2 38501 687 19227 := h343.bit (t:=66811) rfl
  have h1375 : Residue 2 38501 1375 20355 := h687.bit (t:=19203) rfl
  have h2750 : Residue 2 38501 2750 16764 := h1375.sq (t:=10761) rfl
  have h5500 : Residue 2 38501 5500 12897 := h2750.sq (t:=7299) rfl
  have f7 : Tests 2 38501 38500 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=5500) rfl
    (h5500.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2 38501 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 38501 13 8192 := h6.bit (t:=0) rfl
  have h27 : Residue 2 38501 27 3242 := h13.bit (t:=3486) rfl
  have h54 : Residue 2 38501 54 38292 := h27.sq (t:=272) rfl
  have h109 : Residue 2 38501 109 10360 := h54.bit (t:=76168) rfl
  have h218 : Residue 2 38501 218 27313 := h109.sq (t:=2787) rfl
  have h437 : Residue 2 38501 437 9186 := h218.bit (t:=38752) rfl
  have h875 : Residue 2 38501 875 15309 := h437.bit (t:=4383) rfl
  have h1750 : Residue 2 38501 1750 9894 := h875.sq (t:=6087) rfl
  have h3500 : Residue 2 38501 3500 21694 := h1750.sq (t:=2542) rfl
  have f11 : Tests 2 38501 38500 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=3500) rfl
    (h3500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h38500 ((f2.pair (f2.pair f5)).pair ((f5.pair f5).pair (f7.pair f11)))

theorem prime_38501 : Prime 38501 := lucas (a:=2) (k:=38500) (by decide) rfl ord_2_38501_38500

theorem test_18720_38501 : Case 720719999 Allowed 38501 18720 1 := by
  exact lower_tail (by decide)

theorem node_18720_38500_1 : Node 720719999 26847 Allowed 18720 38500 1 :=
  leaf (major (b:=1) prime_38501 rfl test_18720_38501)
theorem ord_14_500501_500500 : Order 14 500501 500500 := by
  have h0 := Residue.one 14 500501
  have h1 : Residue 14 500501 1 14 := h0.bit (t:=0) rfl
  have h3 : Residue 14 500501 3 2744 := h1.bit (t:=0) rfl
  have h7 : Residue 14 500501 7 308294 := h3.bit (t:=210) rfl
  have h15 : Residue 14 500501 15 207003 := h7.bit (t:=2658601) rfl
  have h30 : Residue 14 500501 30 349395 := h15.sq (t:=85614) rfl
  have h61 : Residue 14 500501 61 344620 := h30.bit (t:=3414730) rfl
  have h122 : Residue 14 500501 122 63112 := h61.sq (t:=237288) rfl
  have h244 : Residue 14 500501 244 137586 := h122.sq (t:=7958) rfl
  have h488 : Residue 14 500501 488 459075 := h244.sq (t:=37821) rfl
  have h977 : Residue 14 500501 977 39161 := h488.bit (t:=5895089) rfl
  have h1955 : Residue 14 500501 1955 183497 := h977.bit (t:=42897) rfl
  have h3910 : Residue 14 500501 3910 444735 := h1955.sq (t:=67274) rfl
  have h7820 : Residue 14 500501 7820 234043 := h3910.sq (t:=395182) rfl
  have h15640 : Residue 14 500501 15640 295407 := h7820.sq (t:=109442) rfl
  have h31281 : Residue 14 500501 31281 207104 := h15640.bit (t:=2440982) rfl
  have h62562 : Residue 14 500501 62562 132118 := h31281.sq (t:=85698) rfl
  have h125125 : Residue 14 500501 125125 207181 := h62562.bit (t:=488255) rfl
  have h250250 : Residue 14 500501 250250 500500 := h125125.sq (t:=85761) rfl
  have h500500 : Residue 14 500501 500500 1 := h250250.sq (t:=500499) rfl
  have f2 : Tests 14 500501 500500 2 := Tests.leaf primeTwo.arith (t:=250250) rfl
    (h250250.miss (by decide) (by decide) (by decide))
  have h6 : Residue 14 500501 6 22021 := h3.sq (t:=15) rfl
  have h12 : Residue 14 500501 12 439473 := h6.sq (t:=968) rfl
  have h24 : Residue 14 500501 24 188843 := h12.sq (t:=385886) rfl
  have h48 : Residue 14 500501 48 481898 := h24.sq (t:=71251) rfl
  have h97 : Residue 14 500501 97 152846 := h48.bit (t:=6495810) rfl
  have h195 : Residue 14 500501 195 203546 := h97.bit (t:=653478) rfl
  have h391 : Residue 14 500501 391 25718 := h195.bit (t:=1158906) rfl
  have h782 : Residue 14 500501 782 253703 := h391.sq (t:=1321) rfl
  have h1564 : Residue 14 500501 1564 283108 := h782.sq (t:=128601) rfl
  have h3128 : Residue 14 500501 3128 410025 := h1564.sq (t:=160139) rfl
  have h6256 : Residue 14 500501 6256 212721 := h3128.sq (t:=335904) rfl
  have h12512 : Residue 14 500501 12512 428932 := h6256.sq (t:=90409) rfl
  have h25025 : Residue 14 500501 25025 423879 := h12512.bit (t:=5146357) rfl
  have h50050 : Residue 14 500501 50050 54154 := h25025.sq (t:=358987) rfl
  have h100100 : Residue 14 500501 100100 220357 := h50050.sq (t:=5859) rfl
  have f5 : Tests 14 500501 500500 5 := Tests.leaf five_prime.arith (t:=100100) rfl
    (h100100.miss (by decide) (by decide) (by decide))
  have h2 : Residue 14 500501 2 196 := h1.sq (t:=0) rfl
  have h4 : Residue 14 500501 4 38416 := h2.sq (t:=0) rfl
  have h8 : Residue 14 500501 8 312108 := h4.sq (t:=2948) rfl
  have h17 : Residue 14 500501 17 32007 := h8.bit (t:=2724789) rfl
  have h34 : Residue 14 500501 34 423003 := h17.sq (t:=2046) rfl
  have h69 : Residue 14 500501 69 493559 := h34.bit (t:=5005067) rfl
  have h139 : Residue 14 500501 139 3748 := h69.bit (t:=6813986) rfl
  have h279 : Residue 14 500501 279 468664 := h139.bit (t:=392) rfl
  have h558 : Residue 14 500501 558 80044 := h279.sq (t:=438852) rfl
  have h1117 : Residue 14 500501 1117 299387 := h558.bit (t:=179217) rfl
  have h2234 : Residue 14 500501 2234 354184 := h1117.sq (t:=179085) rfl
  have h4468 : Residue 14 500501 4468 234715 := h2234.sq (t:=250641) rfl
  have h8937 : Residue 14 500501 8937 292643 := h4468.bit (t:=1541007) rfl
  have h17875 : Residue 14 500501 17875 302269 := h8937.bit (t:=2395517) rfl
  have h35750 : Residue 14 500501 35750 90811 := h17875.sq (t:=182550) rfl
  have h71500 : Residue 14 500501 71500 383245 := h35750.sq (t:=16476) rfl
  have f7 : Tests 14 500501 500500 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=71500) rfl
    (h71500.miss (by decide) (by decide) (by decide))
  have h5 : Residue 14 500501 5 37323 := h2.bit (t:=1) rfl
  have h11 : Residue 14 500501 11 67141 := h5.bit (t:=38965) rfl
  have h22 : Residue 14 500501 22 401875 := h11.sq (t:=9006) rfl
  have h44 : Residue 14 500501 44 351442 := h22.sq (t:=322683) rfl
  have h88 : Residue 14 500501 88 345089 := h44.sq (t:=246775) rfl
  have h177 : Residue 14 500501 177 479313 := h88.bit (t:=3331081) rfl
  have h355 : Residue 14 500501 355 247759 := h177.bit (t:=6426307) rfl
  have h710 : Residue 14 500501 710 76435 := h355.sq (t:=122646) rfl
  have h1421 : Residue 14 500501 1421 455730 := h710.bit (t:=163420) rfl
  have h2843 : Residue 14 500501 2843 104106 := h1421.bit (t:=5809494) rfl
  have h5687 : Residue 14 500501 5687 445643 := h2843.bit (t:=303161) rfl
  have h11375 : Residue 14 500501 11375 429118 := h5687.bit (t:=5555168) rfl
  have h22750 : Residue 14 500501 22750 432509 := h11375.sq (t:=367915) rfl
  have h45500 : Residue 14 500501 45500 284828 := h22750.sq (t:=373753) rfl
  have f11 : Tests 14 500501 500500 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=45500) rfl
    (h45500.miss (by decide) (by decide) (by decide))
  have h9 : Residue 14 500501 9 365504 := h4.bit (t:=41280) rfl
  have h18 : Residue 14 500501 18 448098 := h9.sq (t:=266918) rfl
  have h37 : Residue 14 500501 37 58413 := h18.bit (t:=5616543) rfl
  have h75 : Residue 14 500501 75 283524 := h37.bit (t:=95442) rfl
  have h150 : Residue 14 500501 150 392966 := h75.sq (t:=160610) rfl
  have h300 : Residue 14 500501 300 201121 := h150.sq (t:=308535) rfl
  have h601 : Residue 14 500501 601 333518 := h300.bit (t:=1131456) rfl
  have h1203 : Residue 14 500501 1203 256595 := h601.bit (t:=3111441) rfl
  have h2406 : Residue 14 500501 2406 87475 := h1203.sq (t:=131550) rfl
  have h4812 : Residue 14 500501 4812 216337 := h2406.sq (t:=15288) rfl
  have h9625 : Residue 14 500501 9625 389331 := h4812.bit (t:=1309135) rfl
  have h19250 : Residue 14 500501 19250 398208 := h9625.sq (t:=302853) rfl
  have h38500 : Residue 14 500501 38500 383943 := h19250.sq (t:=316821) rfl
  have f13 : Tests 14 500501 500500 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=38500) rfl
    (h38500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h500500 (((f2.pair f2).pair (f5.pair f5)).pair ((f5.pair f7).pair (f11.pair f13)))

theorem prime_500501 : Prime 500501 := lucas (a:=14) (k:=500500) (by decide) rfl ord_14_500501_500500

theorem test_1440_500501 : Case 720719999 Allowed 500501 1440 1 := by
  exact composite_q (nonprime (a:=11) (b:=131) (by decide) (by decide) rfl)

theorem node_1440_500500_1 : Node 720719999 26847 Allowed 1440 500500 1 :=
  leaf (major (b:=1) prime_500501 rfl test_1440_500501)
theorem node_1440_38500_13 : Node 720719999 26847 Allowed 1440 38500 13 :=
  fork (r:=13) (m:=1) (a:=1440) (b:=38500) Spectrum.Records.prime_13 node_18720_38500_1 node_1440_500500_1
theorem node_1440_3500_143 : Node 720719999 26847 Allowed 1440 3500 143 :=
  fork (r:=11) (m:=13) (a:=1440) (b:=3500) Spectrum.Records.prime_11 node_15840_3500_13 node_1440_38500_13
theorem node_1440_500_1001 : Node 720719999 26847 Allowed 1440 500 1001 :=
  fork (r:=7) (m:=143) (a:=1440) (b:=500) Spectrum.Records.prime_7 node_10080_500_143 node_1440_3500_143
theorem node_1440_100_5005 : Node 720719999 26847 Allowed 1440 100 5005 :=
  fork (r:=5) (m:=1001) (a:=1440) (b:=100) five_prime node_7200_100_1001 node_1440_500_1001
theorem node_1440_20_25025 : Node 720719999 26847 Allowed 1440 20 25025 :=
  fork (r:=5) (m:=5005) (a:=1440) (b:=20) five_prime node_7200_20_5005 node_1440_100_5005
theorem node_1440_4_125125 : Node 720719999 26847 Allowed 1440 4 125125 :=
  fork (r:=5) (m:=25025) (a:=1440) (b:=4) five_prime node_7200_4_25025 node_1440_20_25025
theorem node_288288_2500_1 : Node 720719999 26847 Allowed 288288 2500 1 :=
  prune (by decide) (by decide)
theorem node_22176_32500_1 : Node 720719999 26847 Allowed 22176 32500 1 :=
  leaf (split_factor (a:=7) (b:=4643) (tiny (r:=7) (by decide) (by decide)) (tiny (r:=4643) (by decide) (by decide)))
theorem node_22176_2500_13 : Node 720719999 26847 Allowed 22176 2500 13 :=
  fork (r:=13) (m:=1) (a:=22176) (b:=2500) Spectrum.Records.prime_13 node_288288_2500_1 node_22176_32500_1
theorem node_26208_27500_1 : Node 720719999 26847 Allowed 26208 27500 1 :=
  leaf (split_factor (a:=267) (b:=103) (tiny (r:=267) (by decide) (by decide)) (tiny (r:=103) (by decide) (by decide)))
theorem node_2016_357500_1 : Node 720719999 26847 Allowed 2016 357500 1 :=
  leaf (split_factor (a:=807) (b:=443) (tiny (r:=807) (by decide) (by decide)) (tiny (r:=443) (by decide) (by decide)))
theorem node_2016_27500_13 : Node 720719999 26847 Allowed 2016 27500 13 :=
  fork (r:=13) (m:=1) (a:=2016) (b:=27500) Spectrum.Records.prime_13 node_26208_27500_1 node_2016_357500_1
theorem node_2016_2500_143 : Node 720719999 26847 Allowed 2016 2500 143 :=
  fork (r:=11) (m:=13) (a:=2016) (b:=2500) Spectrum.Records.prime_11 node_22176_2500_13 node_2016_27500_13
theorem node_41184_17500_1 : Node 720719999 26847 Allowed 41184 17500 1 :=
  prune (by decide) (by decide)
theorem ord_3_227501_227500 : Order 3 227501 227500 := by
  have h0 := Residue.one 3 227501
  have h1 : Residue 3 227501 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 227501 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 227501 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 227501 13 1816 := h6.bit (t:=7) rfl
  have h27 : Residue 3 227501 27 111025 := h13.bit (t:=43) rfl
  have h55 : Residue 3 227501 55 46828 := h27.bit (t:=162547) rfl
  have h111 : Residue 3 227501 111 165836 := h55.bit (t:=28916) rfl
  have h222 : Residue 3 227501 222 120511 := h111.sq (t:=120885) rfl
  have h444 : Residue 3 227501 444 147285 := h222.sq (t:=63836) rfl
  have h888 : Residue 3 227501 888 195873 := h444.sq (t:=95352) rfl
  have h1777 : Residue 3 227501 1777 25461 := h888.bit (t:=505926) rfl
  have h3554 : Residue 3 227501 3554 112172 := h1777.sq (t:=2849) rfl
  have h7109 : Residue 3 227501 7109 24329 := h3554.bit (t:=165923) rfl
  have h14218 : Residue 3 227501 14218 170140 := h7109.sq (t:=2601) rfl
  have h28437 : Residue 3 227501 28437 39575 := h14218.bit (t:=381725) rfl
  have h56875 : Residue 3 227501 56875 191223 := h28437.bit (t:=20652) rfl
  have h113750 : Residue 3 227501 113750 227500 := h56875.sq (t:=160729) rfl
  have h227500 : Residue 3 227501 227500 1 := h113750.sq (t:=227499) rfl
  have f2 : Tests 3 227501 227500 2 := Tests.leaf primeTwo.arith (t:=113750) rfl
    (h113750.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 227501 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 227501 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 227501 11 177147 := h5.bit (t:=0) rfl
  have h22 : Residue 3 227501 22 26671 := h11.sq (t:=137938) rfl
  have h44 : Residue 3 227501 44 174115 := h22.sq (t:=3126) rfl
  have h88 : Residue 3 227501 88 159969 := h44.sq (t:=133256) rfl
  have h177 : Residue 3 227501 177 30433 := h88.bit (t:=337450) rfl
  have h355 : Residue 3 227501 355 32754 := h177.bit (t:=12213) rfl
  have h710 : Residue 3 227501 710 157301 := h355.sq (t:=4715) rfl
  have h1421 : Residue 3 227501 1421 195016 := h710.bit (t:=326287) rfl
  have h2843 : Residue 3 227501 2843 149260 := h1421.bit (t:=501508) rfl
  have h5687 : Residue 3 227501 5687 171519 := h2843.bit (t:=293781) rfl
  have h11375 : Residue 3 227501 11375 19145 := h5687.bit (t:=387938) rfl
  have h22750 : Residue 3 227501 22750 26914 := h11375.sq (t:=1611) rfl
  have h45500 : Residue 3 227501 45500 212 := h22750.sq (t:=3184) rfl
  have f5 : Tests 3 227501 227500 5 := Tests.leaf five_prime.arith (t:=45500) rfl
    (h45500.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 227501 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 227501 15 16344 := h7.bit (t:=63) rfl
  have h31 : Residue 3 227501 31 120486 := h15.bit (t:=3522) rfl
  have h63 : Residue 3 227501 63 112158 := h31.bit (t:=191430) rfl
  have h126 : Residue 3 227501 126 204171 := h63.sq (t:=55293) rfl
  have h253 : Residue 3 227501 253 92023 := h126.bit (t:=549700) rfl
  have h507 : Residue 3 227501 507 115919 := h253.bit (t:=111668) rfl
  have h1015 : Residue 3 227501 1015 58990 := h507.bit (t:=177193) rfl
  have h2031 : Residue 3 227501 2031 121913 := h1015.bit (t:=45887) rfl
  have h4062 : Residue 3 227501 4062 139239 := h2031.sq (t:=65330) rfl
  have h8125 : Residue 3 227501 8125 46705 := h4062.bit (t:=255658) rfl
  have h16250 : Residue 3 227501 16250 77437 := h8125.sq (t:=9588) rfl
  have h32500 : Residue 3 227501 32500 17611 := h16250.sq (t:=26358) rfl
  have f7 : Tests 3 227501 227500 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=32500) rfl
    (h32500.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 227501 4 81 := h2.sq (t:=0) rfl
  have h8 : Residue 3 227501 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 227501 17 147096 := h8.bit (t:=567) rfl
  have h34 : Residue 3 227501 34 68108 := h17.sq (t:=95108) rfl
  have h68 : Residue 3 227501 68 181775 := h34.sq (t:=20389) rfl
  have h136 : Residue 3 227501 136 132886 := h68.sq (t:=145239) rfl
  have h273 : Residue 3 227501 273 184128 := h136.bit (t:=232860) rfl
  have h546 : Residue 3 227501 546 11360 := h273.sq (t:=149024) rfl
  have h1093 : Residue 3 227501 1093 169599 := h546.bit (t:=1701) rfl
  have h2187 : Residue 3 227501 2187 105602 := h1093.bit (t:=379301) rfl
  have h4375 : Residue 3 227501 4375 187657 := h2187.bit (t:=147055) rfl
  have h8750 : Residue 3 227501 8750 42358 := h4375.sq (t:=154791) rfl
  have h17500 : Residue 3 227501 17500 127278 := h8750.sq (t:=7886) rfl
  have f13 : Tests 3 227501 227500 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=17500) rfl
    (h17500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h227500 (((f2.pair f2).pair (f5.pair f5)).pair ((f5.pair f5).pair (f7.pair f13)))

theorem prime_227501 : Prime 227501 := lucas (a:=3) (k:=227500) (by decide) rfl ord_3_227501_227500

theorem test_3168_227501 : Case 720719999 Allowed 227501 3168 1 := by
  have h0 := Residue.one 227501 3169
  have h1 : Residue 227501 3169 1 2502 := h0.bit (t:=71) rfl
  have h2 : Residue 227501 3169 2 1229 := h1.sq (t:=1975) rfl
  have h4 : Residue 227501 3169 4 1997 := h2.sq (t:=476) rfl
  have h8 : Residue 227501 3169 8 1407 := h4.sq (t:=1258) rfl
  have h16 : Residue 227501 3169 16 2193 := h8.sq (t:=624) rfl
  have h33 : Residue 227501 3169 33 463 := h16.bit (t:=345253694) rfl
  have h66 : Residue 227501 3169 66 2046 := h33.sq (t:=67) rfl
  have h132 : Residue 227501 3169 132 3036 := h66.sq (t:=1320) rfl
  have h264 : Residue 227501 3169 264 1844 := h132.sq (t:=2908) rfl
  have h528 : Residue 227501 3169 528 3168 := h264.sq (t:=1072) rfl
  have h1056 : Residue 227501 3169 1056 1 := h528.sq (t:=3167) rfl
  exact early (i:=1056) (by decide) (by decide) h1056

theorem node_3168_227500_1 : Node 720719999 26847 Allowed 3168 227500 1 :=
  leaf (major (b:=1) prime_227501 rfl test_3168_227501)
theorem node_3168_17500_13 : Node 720719999 26847 Allowed 3168 17500 13 :=
  fork (r:=13) (m:=1) (a:=3168) (b:=17500) Spectrum.Records.prime_13 node_41184_17500_1 node_3168_227500_1
theorem node_3744_192500_1 : Node 720719999 26847 Allowed 3744 192500 1 :=
  leaf (split_factor (a:=657) (b:=293) (tiny (r:=657) (by decide) (by decide)) (tiny (r:=293) (by decide) (by decide)))
theorem node_288_2502500_1 : Node 720719999 26847 Allowed 288 2502500 1 :=
  leaf (split_factor (a:=159) (b:=15739) (tiny (r:=159) (by decide) (by decide)) (tiny (r:=15739) (by decide) (by decide)))
theorem node_288_192500_13 : Node 720719999 26847 Allowed 288 192500 13 :=
  fork (r:=13) (m:=1) (a:=288) (b:=192500) Spectrum.Records.prime_13 node_3744_192500_1 node_288_2502500_1
theorem node_288_17500_143 : Node 720719999 26847 Allowed 288 17500 143 :=
  fork (r:=11) (m:=13) (a:=288) (b:=17500) Spectrum.Records.prime_11 node_3168_17500_13 node_288_192500_13
theorem node_288_2500_1001 : Node 720719999 26847 Allowed 288 2500 1001 :=
  fork (r:=7) (m:=143) (a:=288) (b:=2500) Spectrum.Records.prime_7 node_2016_2500_143 node_288_17500_143
theorem node_288_500_5005 : Node 720719999 26847 Allowed 288 500 5005 :=
  fork (r:=5) (m:=1001) (a:=288) (b:=500) five_prime node_1440_500_1001 node_288_2500_1001
theorem node_288_100_25025 : Node 720719999 26847 Allowed 288 100 25025 :=
  fork (r:=5) (m:=5005) (a:=288) (b:=100) five_prime node_1440_100_5005 node_288_500_5005
theorem node_288_20_125125 : Node 720719999 26847 Allowed 288 20 125125 :=
  fork (r:=5) (m:=25025) (a:=288) (b:=20) five_prime node_1440_20_25025 node_288_100_25025
theorem node_288_4_625625 : Node 720719999 26847 Allowed 288 4 625625 :=
  fork (r:=5) (m:=125125) (a:=288) (b:=4) five_prime node_1440_4_125125 node_288_20_125125
theorem node_60000_12_1001 : Node 720719999 26847 Allowed 60000 12 1001 :=
  prune (by decide) (by decide)
theorem node_84000_60_143 : Node 720719999 26847 Allowed 84000 60 143 :=
  prune (by decide) (by decide)
theorem node_132000_420_13 : Node 720719999 26847 Allowed 132000 420 13 :=
  prune (by decide) (by decide)
theorem node_156000_4620_1 : Node 720719999 26847 Allowed 156000 4620 1 :=
  prune (by decide) (by decide)
theorem node_12000_60060_1 : Node 720719999 26847 Allowed 12000 60060 1 :=
  leaf (split_factor (a:=17) (b:=3533) (tiny (r:=17) (by decide) (by decide)) (tiny (r:=3533) (by decide) (by decide)))
theorem node_12000_4620_13 : Node 720719999 26847 Allowed 12000 4620 13 :=
  fork (r:=13) (m:=1) (a:=12000) (b:=4620) Spectrum.Records.prime_13 node_156000_4620_1 node_12000_60060_1
theorem node_12000_420_143 : Node 720719999 26847 Allowed 12000 420 143 :=
  fork (r:=11) (m:=13) (a:=12000) (b:=420) Spectrum.Records.prime_11 node_132000_420_13 node_12000_4620_13
theorem node_12000_60_1001 : Node 720719999 26847 Allowed 12000 60 1001 :=
  fork (r:=7) (m:=143) (a:=12000) (b:=60) Spectrum.Records.prime_7 node_84000_60_143 node_12000_420_143
theorem node_12000_12_5005 : Node 720719999 26847 Allowed 12000 12 5005 :=
  fork (r:=5) (m:=1001) (a:=12000) (b:=12) five_prime node_60000_12_1001 node_12000_60_1001
theorem node_184800_300_13 : Node 720719999 26847 Allowed 184800 300 13 :=
  prune (by decide) (by decide)
theorem node_218400_3300_1 : Node 720719999 26847 Allowed 218400 3300 1 :=
  prune (by decide) (by decide)
theorem ord_6_42901_42900 : Order 6 42901 42900 := by
  have h0 := Residue.one 6 42901
  have h1 : Residue 6 42901 1 6 := h0.bit (t:=0) rfl
  have h2 : Residue 6 42901 2 36 := h1.sq (t:=0) rfl
  have h5 : Residue 6 42901 5 7776 := h2.bit (t:=0) rfl
  have h10 : Residue 6 42901 10 18667 := h5.sq (t:=1409) rfl
  have h20 : Residue 6 42901 20 14967 := h10.sq (t:=8122) rfl
  have h41 : Residue 6 42901 41 21105 := h20.bit (t:=31329) rfl
  have h83 : Residue 6 42901 83 8355 := h41.bit (t:=62295) rfl
  have h167 : Residue 6 42901 167 36588 := h83.bit (t:=9762) rfl
  have h335 : Residue 6 42901 335 36541 := h167.bit (t:=187223) rfl
  have h670 : Residue 6 42901 670 36858 := h335.sq (t:=31123) rfl
  have h1340 : Residue 6 42901 1340 9098 := h670.sq (t:=31666) rfl
  have h2681 : Residue 6 42901 2681 19648 := h1340.bit (t:=11576) rfl
  have h5362 : Residue 6 42901 5362 20706 := h2681.sq (t:=8998) rfl
  have h10725 : Residue 6 42901 10725 854 := h5362.bit (t:=59962) rfl
  have h21450 : Residue 6 42901 21450 42900 := h10725.sq (t:=16) rfl
  have h42900 : Residue 6 42901 42900 1 := h21450.sq (t:=42899) rfl
  have f2 : Tests 6 42901 42900 2 := Tests.leaf primeTwo.arith (t:=21450) rfl
    (h21450.miss (by decide) (by decide) (by decide))
  have h3 : Residue 6 42901 3 216 := h1.bit (t:=0) rfl
  have h6 : Residue 6 42901 6 3755 := h3.sq (t:=1) rfl
  have h13 : Residue 6 42901 13 42279 := h6.bit (t:=1971) rfl
  have h27 : Residue 6 42901 27 4650 := h13.bit (t:=249996) rfl
  have h55 : Residue 6 42901 55 2376 := h27.bit (t:=3024) rfl
  have h111 : Residue 6 42901 111 23367 := h55.bit (t:=789) rfl
  have h223 : Residue 6 42901 223 8170 := h111.bit (t:=76364) rfl
  have h446 : Residue 6 42901 446 37845 := h223.sq (t:=1555) rfl
  have h893 : Residue 6 42901 893 7741 := h446.bit (t:=200309) rfl
  have h1787 : Residue 6 42901 1787 28106 := h893.bit (t:=8380) rfl
  have h3575 : Residue 6 42901 3575 23837 := h1787.bit (t:=110479) rfl
  have h7150 : Residue 6 42901 7150 21725 := h3575.sq (t:=13244) rfl
  have h14300 : Residue 6 42901 14300 21724 := h7150.sq (t:=11001) rfl
  have f3 : Tests 6 42901 42900 3 := Tests.leaf primeThree.arith (t:=14300) rfl
    (h14300.miss (by decide) (by decide) (by decide))
  have h4 : Residue 6 42901 4 1296 := h2.sq (t:=0) rfl
  have h8 : Residue 6 42901 8 6477 := h4.sq (t:=39) rfl
  have h16 : Residue 6 42901 16 37252 := h8.sq (t:=977) rfl
  have h33 : Residue 6 42901 33 43 := h16.bit (t:=194081) rfl
  have h67 : Residue 6 42901 67 11094 := h33.bit (t:=0) rfl
  have h134 : Residue 6 42901 134 36768 := h67.sq (t:=2868) rfl
  have h268 : Residue 6 42901 268 32413 := h134.sq (t:=31511) rfl
  have h536 : Residue 6 42901 536 42881 := h268.sq (t:=24488) rfl
  have h1072 : Residue 6 42901 1072 400 := h536.sq (t:=42861) rfl
  have h2145 : Residue 6 42901 2145 16178 := h1072.bit (t:=22) rfl
  have h4290 : Residue 6 42901 4290 31584 := h2145.sq (t:=6100) rfl
  have h8580 : Residue 6 42901 8580 15004 := h4290.sq (t:=23252) rfl
  have f5 : Tests 6 42901 42900 5 := Tests.leaf five_prime.arith (t:=8580) rfl
    (h8580.miss (by decide) (by decide) (by decide))
  have h7 : Residue 6 42901 7 22530 := h3.bit (t:=6) rfl
  have h15 : Residue 6 42901 15 20509 := h7.bit (t:=70991) rfl
  have h30 : Residue 6 42901 30 17677 := h15.sq (t:=9804) rfl
  have h60 : Residue 6 42901 60 28346 := h30.sq (t:=7283) rfl
  have h121 : Residue 6 42901 121 17322 := h60.bit (t:=112374) rfl
  have h243 : Residue 6 42901 243 12540 := h121.bit (t:=41964) rfl
  have h487 : Residue 6 42901 487 30808 := h243.bit (t:=21992) rfl
  have h975 : Residue 6 42901 975 32642 := h487.bit (t:=132742) rfl
  have h1950 : Residue 6 42901 1950 10928 := h975.sq (t:=24836) rfl
  have h3900 : Residue 6 42901 3900 27701 := h1950.sq (t:=2783) rfl
  have f11 : Tests 6 42901 42900 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=3900) rfl
    (h3900.miss (by decide) (by decide) (by decide))
  have h12 : Residue 6 42901 12 28497 := h6.sq (t:=328) rfl
  have h25 : Residue 6 42901 25 35880 := h12.bit (t:=113574) rfl
  have h51 : Residue 6 42901 51 7152 := h25.bit (t:=180048) rfl
  have h103 : Residue 6 42901 103 35771 := h51.bit (t:=7153) rfl
  have h206 : Residue 6 42901 206 42116 := h103.sq (t:=29825) rfl
  have h412 : Residue 6 42901 412 15611 := h206.sq (t:=41345) rfl
  have h825 : Residue 6 42901 825 25143 := h412.bit (t:=34083) rfl
  have h1650 : Residue 6 42901 1650 24214 := h825.sq (t:=14735) rfl
  have h3300 : Residue 6 42901 3300 32730 := h1650.sq (t:=13666) rfl
  have f13 : Tests 6 42901 42900 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=3300) rfl
    (h3300.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h42900 ((f2.pair (f2.pair f3)).pair ((f5.pair f5).pair (f11.pair f13)))

theorem prime_42901 : Prime 42901 := lucas (a:=6) (k:=42900) (by decide) rfl ord_6_42901_42900

theorem test_16800_42901 : Case 720719999 Allowed 42901 16800 1 := by
  exact lower_tail (by decide)

theorem node_16800_42900_1 : Node 720719999 26847 Allowed 16800 42900 1 :=
  leaf (major (b:=1) prime_42901 rfl test_16800_42901)
theorem node_16800_3300_13 : Node 720719999 26847 Allowed 16800 3300 13 :=
  fork (r:=13) (m:=1) (a:=16800) (b:=3300) Spectrum.Records.prime_13 node_218400_3300_1 node_16800_42900_1
theorem node_16800_300_143 : Node 720719999 26847 Allowed 16800 300 143 :=
  fork (r:=11) (m:=13) (a:=16800) (b:=300) Spectrum.Records.prime_11 node_184800_300_13 node_16800_3300_13
theorem node_343200_2100_1 : Node 720719999 26847 Allowed 343200 2100 1 :=
  prune (by decide) (by decide)
theorem node_26400_27300_1 : Node 720719999 26847 Allowed 26400 27300 1 :=
  leaf (split_factor (a:=23) (b:=1187) (tiny (r:=23) (by decide) (by decide)) (tiny (r:=1187) (by decide) (by decide)))
theorem node_26400_2100_13 : Node 720719999 26847 Allowed 26400 2100 13 :=
  fork (r:=13) (m:=1) (a:=26400) (b:=2100) Spectrum.Records.prime_13 node_343200_2100_1 node_26400_27300_1
theorem node_31200_23100_1 : Node 720719999 26847 Allowed 31200 23100 1 :=
  prune (by decide) (by decide)
theorem ord_2_300301_300300 : Order 2 300301 300300 := by
  have h0 := Residue.one 2 300301
  have h1 : Residue 2 300301 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 300301 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 300301 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 300301 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 300301 18 262144 := h9.sq (t:=0) rfl
  have h36 : Residue 2 300301 36 97401 := h18.sq (t:=228835) rfl
  have h73 : Residue 2 300301 73 291820 := h36.bit (t:=63182) rfl
  have h146 : Residue 2 300301 146 155422 := h73.sq (t:=283578) rfl
  have h293 : Residue 2 300301 293 171890 := h146.bit (t:=160878) rfl
  have h586 : Residue 2 300301 586 157312 := h293.sq (t:=98388) rfl
  have h1173 : Residue 2 300301 1173 21373 := h586.bit (t:=164815) rfl
  have h2346 : Residue 2 300301 2346 47308 := h1173.sq (t:=1521) rfl
  have h4692 : Residue 2 300301 4692 203812 := h2346.sq (t:=7452) rfl
  have h9384 : Residue 2 300301 9384 195519 := h4692.sq (t:=138325) rfl
  have h18768 : Residue 2 300301 18768 262964 := h9384.sq (t:=127297) rfl
  have h37537 : Residue 2 300301 37537 108654 := h18768.bit (t:=460538) rfl
  have h75075 : Residue 2 300301 75075 217307 := h37537.bit (t:=78625) rfl
  have h150150 : Residue 2 300301 150150 300300 := h75075.sq (t:=157249) rfl
  have h300300 : Residue 2 300301 300300 1 := h150150.sq (t:=300299) rfl
  have f2 : Tests 2 300301 300300 2 := Tests.leaf primeTwo.arith (t:=150150) rfl
    (h150150.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 300301 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 300301 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 300301 12 4096 := h6.sq (t:=0) rfl
  have h24 : Residue 2 300301 24 260661 := h12.sq (t:=55) rfl
  have h48 : Residue 2 300301 48 154768 := h24.sq (t:=226253) rfl
  have h97 : Residue 2 300301 97 150021 := h48.bit (t:=159527) rfl
  have h195 : Residue 2 300301 195 183691 := h97.bit (t:=149891) rfl
  have h391 : Residue 2 300301 391 225339 := h195.bit (t:=224723) rfl
  have h782 : Residue 2 300301 782 69132 := h391.sq (t:=169089) rfl
  have h1564 : Residue 2 300301 1564 243310 := h782.sq (t:=15914) rfl
  have h3128 : Residue 2 300301 3128 218766 := h1564.sq (t:=197134) rfl
  have h6256 : Residue 2 300301 6256 192988 := h3128.sq (t:=159368) rfl
  have h12512 : Residue 2 300301 12512 137221 := h6256.sq (t:=124023) rfl
  have h25025 : Residue 2 300301 25025 259078 := h12512.bit (t:=125404) rfl
  have h50050 : Residue 2 300301 50050 232671 := h25025.sq (t:=223513) rfl
  have h100100 : Residue 2 300301 100100 232670 := h50050.sq (t:=180271) rfl
  have f3 : Tests 2 300301 300300 3 := Tests.leaf primeThree.arith (t:=100100) rfl
    (h100100.miss (by decide) (by decide) (by decide))
  have h7 : Residue 2 300301 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 300301 14 16384 := h7.sq (t:=0) rfl
  have h29 : Residue 2 300301 29 233025 := h14.bit (t:=1787) rfl
  have h58 : Residue 2 300301 58 223805 := h29.sq (t:=180820) rfl
  have h117 : Residue 2 300301 117 245761 := h58.bit (t:=333589) rfl
  have h234 : Residue 2 300301 234 130195 := h117.sq (t:=201126) rfl
  have h469 : Residue 2 300301 469 195859 := h234.bit (t:=112891) rfl
  have h938 : Residue 2 300301 938 298141 := h469.sq (t:=127740) rfl
  have h1876 : Residue 2 300301 1876 161085 := h938.sq (t:=295996) rfl
  have h3753 : Residue 2 300301 3753 237135 := h1876.bit (t:=172815) rfl
  have h7507 : Residue 2 300301 7507 288940 := h3753.bit (t:=374510) rfl
  have h15015 : Residue 2 300301 15015 186083 := h7507.bit (t:=556017) rfl
  have h30030 : Residue 2 300301 30030 75482 := h15015.sq (t:=115307) rfl
  have h60060 : Residue 2 300301 60060 221752 := h30030.sq (t:=18972) rfl
  have f5 : Tests 2 300301 300300 5 := Tests.leaf five_prime.arith (t:=60060) rfl
    (h60060.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 300301 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 300301 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 300301 20 147673 := h10.sq (t:=3) rfl
  have h41 : Residue 2 300301 41 113822 := h20.bit (t:=145236) rfl
  have h83 : Residue 2 300301 83 24185 := h41.bit (t:=86283) rfl
  have h167 : Residue 2 300301 167 156055 := h83.bit (t:=3895) rfl
  have h335 : Residue 2 300301 335 206559 := h167.bit (t:=162191) rfl
  have h670 : Residue 2 300301 670 154702 := h335.sq (t:=142079) rfl
  have h1340 : Residue 2 300301 1340 220609 := h670.sq (t:=79695) rfl
  have h2681 : Residue 2 300301 2681 98632 := h1340.bit (t:=324130) rfl
  have h5362 : Residue 2 300301 5362 20529 := h2681.sq (t:=32395) rfl
  have h10725 : Residue 2 300301 10725 235076 := h5362.bit (t:=2806) rfl
  have h21450 : Residue 2 300301 21450 236659 := h10725.sq (t:=184017) rfl
  have h42900 : Residue 2 300301 42900 144577 := h21450.sq (t:=186504) rfl
  have f7 : Tests 2 300301 300300 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=42900) rfl
    (h42900.miss (by decide) (by decide) (by decide))
  have h13 : Residue 2 300301 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 300301 26 141741 := h13.sq (t:=223) rfl
  have h53 : Residue 2 300301 53 147760 := h26.bit (t:=133802) rfl
  have h106 : Residue 2 300301 106 233997 := h53.sq (t:=72703) rfl
  have h213 : Residue 2 300301 213 228154 := h106.bit (t:=364664) rfl
  have h426 : Residue 2 300301 426 72376 := h213.sq (t:=173340) rfl
  have h853 : Residue 2 300301 853 270066 := h426.bit (t:=34886) rfl
  have h1706 : Residue 2 300301 1706 38981 := h853.sq (t:=242875) rfl
  have h3412 : Residue 2 300301 3412 295602 := h1706.sq (t:=5059) rfl
  have h6825 : Residue 2 300301 6825 16955 := h3412.bit (t:=581953) rfl
  have h13650 : Residue 2 300301 13650 83968 := h6825.sq (t:=957) rfl
  have h27300 : Residue 2 300301 27300 158146 := h13650.sq (t:=23478) rfl
  have f11 : Tests 2 300301 300300 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=27300) rfl
    (h27300.miss (by decide) (by decide) (by decide))
  have h11 : Residue 2 300301 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 300301 22 290391 := h11.sq (t:=13) rfl
  have h45 : Residue 2 300301 45 19346 := h22.bit (t:=561616) rfl
  have h90 : Residue 2 300301 90 92670 := h45.sq (t:=1246) rfl
  have h180 : Residue 2 300301 180 21203 := h90.sq (t:=28597) rfl
  have h360 : Residue 2 300301 360 16612 := h180.sq (t:=1497) rfl
  have h721 : Residue 2 300301 721 264151 := h360.bit (t:=1837) rfl
  have h1443 : Residue 2 300301 1443 125397 := h721.bit (t:=464705) rfl
  have h2887 : Residue 2 300301 2887 93294 := h1443.bit (t:=104724) rfl
  have h5775 : Residue 2 300301 5775 293106 := h2887.bit (t:=57966) rfl
  have h11550 : Residue 2 300301 11550 116253 := h5775.sq (t:=286083) rfl
  have h23100 : Residue 2 300301 23100 13805 := h11550.sq (t:=45004) rfl
  have f13 : Tests 2 300301 300300 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=23100) rfl
    (h23100.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h300300 (((f2.pair f2).pair (f3.pair f5)).pair ((f5.pair f7).pair (f11.pair f13)))

theorem prime_300301 : Prime 300301 := lucas (a:=2) (k:=300300) (by decide) rfl ord_2_300301_300300

theorem test_2400_300301 : Case 720719999 Allowed 300301 2400 1 := by
  exact composite_q (nonprime (a:=7) (b:=343) (by decide) (by decide) rfl)

theorem node_2400_300300_1 : Node 720719999 26847 Allowed 2400 300300 1 :=
  leaf (major (b:=1) prime_300301 rfl test_2400_300301)
theorem node_2400_23100_13 : Node 720719999 26847 Allowed 2400 23100 13 :=
  fork (r:=13) (m:=1) (a:=2400) (b:=23100) Spectrum.Records.prime_13 node_31200_23100_1 node_2400_300300_1
theorem node_2400_2100_143 : Node 720719999 26847 Allowed 2400 2100 143 :=
  fork (r:=11) (m:=13) (a:=2400) (b:=2100) Spectrum.Records.prime_11 node_26400_2100_13 node_2400_23100_13
theorem node_2400_300_1001 : Node 720719999 26847 Allowed 2400 300 1001 :=
  fork (r:=7) (m:=143) (a:=2400) (b:=300) Spectrum.Records.prime_7 node_16800_300_143 node_2400_2100_143
theorem node_2400_60_5005 : Node 720719999 26847 Allowed 2400 60 5005 :=
  fork (r:=5) (m:=1001) (a:=2400) (b:=60) five_prime node_12000_60_1001 node_2400_300_1001
theorem node_2400_12_25025 : Node 720719999 26847 Allowed 2400 12 25025 :=
  fork (r:=5) (m:=5005) (a:=2400) (b:=12) five_prime node_12000_12_5005 node_2400_60_5005
theorem node_36960_1500_13 : Node 720719999 26847 Allowed 36960 1500 13 :=
  prune (by decide) (by decide)
theorem node_43680_16500_1 : Node 720719999 26847 Allowed 43680 16500 1 :=
  prune (by decide) (by decide)
theorem ord_2_5107_5106 : Order 2 5107 5106 := by
  have h0 := Residue.one 2 5107
  have h1 : Residue 2 5107 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 5107 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 5107 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 5107 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 5107 19 3374 := h9.bit (t:=102) rfl
  have h39 : Residue 2 5107 39 746 := h19.bit (t:=4458) rfl
  have h79 : Residue 2 5107 79 4813 := h39.bit (t:=217) rfl
  have h159 : Residue 2 5107 159 4341 := h79.bit (t:=9071) rfl
  have h319 : Residue 2 5107 319 4009 := h159.bit (t:=7379) rfl
  have h638 : Residue 2 5107 638 352 := h319.sq (t:=3147) rfl
  have h1276 : Residue 2 5107 1276 1336 := h638.sq (t:=24) rfl
  have h2553 : Residue 2 5107 2553 5106 := h1276.bit (t:=698) rfl
  have h5106 : Residue 2 5107 5106 1 := h2553.sq (t:=5105) rfl
  have f2 : Tests 2 5107 5106 2 := Tests.leaf primeTwo.arith (t:=2553) rfl
    (h2553.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 5107 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 5107 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 5107 13 3085 := h6.bit (t:=1) rfl
  have h26 : Residue 2 5107 26 2884 := h13.sq (t:=1863) rfl
  have h53 : Residue 2 5107 53 1413 := h26.bit (t:=3257) rfl
  have h106 : Residue 2 5107 106 4839 := h53.sq (t:=390) rfl
  have h212 : Residue 2 5107 212 326 := h106.sq (t:=4585) rfl
  have h425 : Residue 2 5107 425 3165 := h212.bit (t:=41) rfl
  have h851 : Residue 2 5107 851 4796 := h425.bit (t:=3922) rfl
  have h1702 : Residue 2 5107 1702 4795 := h851.sq (t:=4503) rfl
  have f3 : Tests 2 5107 5106 3 := Tests.leaf primeThree.arith (t:=1702) rfl
    (h1702.miss (by decide) (by decide) (by decide))
  have h27 : Residue 2 5107 27 661 := h13.bit (t:=3727) rfl
  have h55 : Residue 2 5107 55 545 := h27.bit (t:=171) rfl
  have h111 : Residue 2 5107 111 1638 := h55.bit (t:=116) rfl
  have h222 : Residue 2 5107 222 1869 := h111.sq (t:=525) rfl
  have f23 : Tests 2 5107 5106 23 := Tests.leaf Spectrum.Records.prime_23.arith (t:=222) rfl
    (h222.miss (by decide) (by decide) (by decide))
  have h8 : Residue 2 5107 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 5107 17 3397 := h8.bit (t:=25) rfl
  have h34 : Residue 2 5107 34 2896 := h17.sq (t:=2259) rfl
  have h69 : Residue 2 5107 69 2244 := h34.bit (t:=3284) rfl
  have h138 : Residue 2 5107 138 34 := h69.sq (t:=986) rfl
  have f37 : Tests 2 5107 5106 37 := Tests.leaf Spectrum.Records.prime_37.arith (t:=138) rfl
    (h138.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h5106 ((f2.pair f3).pair (f23.pair f37))

theorem prime_5107 : Prime 5107 := lucas (a:=2) (k:=5106) (by decide) rfl ord_2_5107_5106

theorem ord_2_30643_30642 : Order 2 30643 30642 := by
  have h0 := Residue.one 2 30643
  have h1 : Residue 2 30643 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 30643 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 30643 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 30643 14 16384 := h7.sq (t:=0) rfl
  have h29 : Residue 2 30643 29 5552 := h14.bit (t:=17520) rfl
  have h59 : Residue 2 30643 59 26335 := h29.bit (t:=2011) rfl
  have h119 : Residue 2 30643 119 9055 := h59.bit (t:=45265) rfl
  have h239 : Residue 2 30643 239 15357 := h119.bit (t:=5351) rfl
  have h478 : Residue 2 30643 478 8921 := h239.sq (t:=7696) rfl
  have h957 : Residue 2 30643 957 8740 := h478.bit (t:=5194) rfl
  have h1915 : Residue 2 30643 1915 19845 := h957.bit (t:=4985) rfl
  have h3830 : Residue 2 30643 3830 189 := h1915.sq (t:=12852) rfl
  have h7660 : Residue 2 30643 7660 5078 := h3830.sq (t:=1) rfl
  have h15321 : Residue 2 30643 15321 30642 := h7660.bit (t:=1682) rfl
  have h30642 : Residue 2 30643 30642 1 := h15321.sq (t:=30641) rfl
  have f2 : Tests 2 30643 30642 2 := Tests.leaf primeTwo.arith (t:=15321) rfl
    (h15321.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 30643 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 30643 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 30643 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 30643 19 3357 := h9.bit (t:=17) rfl
  have h39 : Residue 2 30643 39 16293 := h19.bit (t:=735) rfl
  have h79 : Residue 2 30643 79 3080 := h39.bit (t:=17326) rfl
  have h159 : Residue 2 30643 159 4783 := h79.bit (t:=619) rfl
  have h319 : Residue 2 30643 319 4179 := h159.bit (t:=1493) rfl
  have h638 : Residue 2 30643 638 28174 := h319.sq (t:=569) rfl
  have h1276 : Residue 2 30643 1276 28647 := h638.sq (t:=25903) rfl
  have h2553 : Residue 2 30643 2553 852 := h1276.bit (t:=53562) rfl
  have h5107 : Residue 2 30643 5107 11587 := h2553.bit (t:=47) rfl
  have h10214 : Residue 2 30643 10214 11586 := h5107.sq (t:=4381) rfl
  have f3 : Tests 2 30643 30642 3 := Tests.leaf primeThree.arith (t:=10214) rfl
    (h10214.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2 30643 6 64 := h3.sq (t:=0) rfl
  have f5107 : Tests 2 30643 30642 5107 := Tests.leaf prime_5107.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h30642 (f2.pair (f3.pair f5107))

theorem prime_30643 : Prime 30643 := lucas (a:=2) (k:=30642) (by decide) rfl ord_2_30643_30642

theorem test_3360_30643 : Case 720719999 Allowed 30643 3360 7 := by
  exact lower_tail (by decide)

theorem node_3360_214500_1 : Node 720719999 26847 Allowed 3360 214500 1 :=
  leaf (split_factor (a:=30643) (b:=7) (major (b:=7) prime_30643 rfl test_3360_30643) (tiny (r:=7) (by decide) (by decide)))
theorem node_3360_16500_13 : Node 720719999 26847 Allowed 3360 16500 13 :=
  fork (r:=13) (m:=1) (a:=3360) (b:=16500) Spectrum.Records.prime_13 node_43680_16500_1 node_3360_214500_1
theorem node_3360_1500_143 : Node 720719999 26847 Allowed 3360 1500 143 :=
  fork (r:=11) (m:=13) (a:=3360) (b:=1500) Spectrum.Records.prime_11 node_36960_1500_13 node_3360_16500_13
theorem node_68640_10500_1 : Node 720719999 26847 Allowed 68640 10500 1 :=
  prune (by decide) (by decide)
theorem ord_2_136501_136500 : Order 2 136501 136500 := by
  have h0 := Residue.one 2 136501
  have h1 : Residue 2 136501 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 136501 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 136501 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 136501 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 136501 16 65536 := h8.sq (t:=0) rfl
  have h33 : Residue 2 136501 33 63163 := h16.bit (t:=62929) rfl
  have h66 : Residue 2 136501 66 49842 := h33.sq (t:=29227) rfl
  have h133 : Residue 2 136501 133 86530 := h66.bit (t:=36398) rfl
  have h266 : Residue 2 136501 266 88048 := h133.sq (t:=54852) rfl
  have h533 : Residue 2 136501 533 25020 := h266.bit (t:=113588) rfl
  have h1066 : Residue 2 136501 1066 6814 := h533.sq (t:=4586) rfl
  have h2132 : Residue 2 136501 2132 20256 := h1066.sq (t:=340) rfl
  have h4265 : Residue 2 136501 4265 103561 := h2132.bit (t:=6011) rfl
  have h8531 : Residue 2 136501 8531 130803 := h4265.bit (t:=157139) rfl
  have h17062 : Residue 2 136501 17062 116467 := h8531.sq (t:=125342) rfl
  have h34125 : Residue 2 136501 34125 96432 := h17062.bit (t:=198746) rfl
  have h68250 : Residue 2 136501 68250 136500 := h34125.sq (t:=68124) rfl
  have h136500 : Residue 2 136501 136500 1 := h68250.sq (t:=136499) rfl
  have f2 : Tests 2 136501 136500 2 := Tests.leaf primeTwo.arith (t:=68250) rfl
    (h68250.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 136501 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 136501 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 136501 22 99274 := h11.sq (t:=30) rfl
  have h44 : Residue 2 136501 44 91377 := h22.sq (t:=72199) rfl
  have h88 : Residue 2 136501 88 126460 := h44.sq (t:=61169) rfl
  have h177 : Residue 2 136501 177 31385 := h88.bit (t:=234315) rfl
  have h355 : Residue 2 136501 355 54018 := h177.bit (t:=14432) rfl
  have h710 : Residue 2 136501 710 98948 := h355.sq (t:=21376) rfl
  have h1421 : Residue 2 136501 1421 71956 := h710.bit (t:=143452) rfl
  have h2843 : Residue 2 136501 2843 93010 := h1421.bit (t:=75862) rfl
  have h5687 : Residue 2 136501 5687 81949 := h2843.bit (t:=126751) rfl
  have h11375 : Residue 2 136501 11375 124806 := h5687.bit (t:=98396) rfl
  have h22750 : Residue 2 136501 22750 135524 := h11375.sq (t:=114112) rfl
  have h45500 : Residue 2 136501 45500 135523 := h22750.sq (t:=134553) rfl
  have f3 : Tests 2 136501 136500 3 := Tests.leaf primeThree.arith (t:=45500) rfl
    (h45500.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 136501 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 136501 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 136501 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 136501 26 86873 := h13.sq (t:=491) rfl
  have h53 : Residue 2 136501 53 101682 := h26.bit (t:=110576) rfl
  have h106 : Residue 2 136501 106 97380 := h53.sq (t:=75744) rfl
  have h213 : Residue 2 136501 213 6858 := h106.bit (t:=138942) rfl
  have h426 : Residue 2 136501 426 75820 := h213.sq (t:=344) rfl
  have h853 : Residue 2 136501 853 2071 := h426.bit (t:=84229) rfl
  have h1706 : Residue 2 136501 1706 57510 := h853.sq (t:=31) rfl
  have h3412 : Residue 2 136501 3412 117371 := h1706.sq (t:=24229) rfl
  have h6825 : Residue 2 136501 6825 131939 := h3412.bit (t:=201843) rfl
  have h13650 : Residue 2 136501 13650 63692 := h6825.sq (t:=127529) rfl
  have h27300 : Residue 2 136501 27300 134146 := h13650.sq (t:=29718) rfl
  have f5 : Tests 2 136501 136500 5 := Tests.leaf five_prime.arith (t:=27300) rfl
    (h27300.miss (by decide) (by decide) (by decide))
  have h9 : Residue 2 136501 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 136501 19 114785 := h9.bit (t:=3) rfl
  have h38 : Residue 2 136501 38 110202 := h19.sq (t:=96523) rfl
  have h76 : Residue 2 136501 76 123335 := h38.sq (t:=88969) rfl
  have h152 : Residue 2 136501 152 123787 := h76.sq (t:=111438) rfl
  have h304 : Residue 2 136501 304 28612 := h152.sq (t:=112257) rfl
  have h609 : Residue 2 136501 609 100094 := h304.bit (t:=11994) rfl
  have h1218 : Residue 2 136501 1218 44939 := h609.sq (t:=73397) rfl
  have h2437 : Residue 2 136501 2437 99353 := h1218.bit (t:=29589) rfl
  have h4875 : Residue 2 136501 4875 34089 := h2437.bit (t:=144629) rfl
  have h9750 : Residue 2 136501 9750 26908 := h4875.sq (t:=8513) rfl
  have h19500 : Residue 2 136501 19500 39160 := h9750.sq (t:=5304) rfl
  have f7 : Tests 2 136501 136500 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=19500) rfl
    (h19500.miss (by decide) (by decide) (by decide))
  have h10 : Residue 2 136501 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 136501 20 93069 := h10.sq (t:=7) rfl
  have h41 : Residue 2 136501 41 62610 := h20.bit (t:=126912) rfl
  have h82 : Residue 2 136501 82 112883 := h41.sq (t:=28717) rfl
  have h164 : Residue 2 136501 164 66838 := h82.sq (t:=93351) rfl
  have h328 : Residue 2 136501 328 50017 := h164.sq (t:=32727) rfl
  have h656 : Residue 2 136501 656 46462 := h328.sq (t:=18327) rfl
  have h1312 : Residue 2 136501 1312 90630 := h656.sq (t:=15814) rfl
  have h2625 : Residue 2 136501 2625 107953 := h1312.bit (t:=120347) rfl
  have h5250 : Residue 2 136501 5250 77334 := h2625.sq (t:=85375) rfl
  have h10500 : Residue 2 136501 10500 29243 := h5250.sq (t:=43813) rfl
  have f13 : Tests 2 136501 136500 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=10500) rfl
    (h10500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h136500 (((f2.pair f2).pair (f3.pair f5)).pair ((f5.pair f5).pair (f7.pair f13)))

theorem prime_136501 : Prime 136501 := lucas (a:=2) (k:=136500) (by decide) rfl ord_2_136501_136500

theorem test_5280_136501 : Case 720719999 Allowed 136501 5280 1 := by
  have h0 := Residue.one 136501 5281
  have h1 : Residue 136501 5281 1 4476 := h0.bit (t:=25) rfl
  have h2 : Residue 136501 5281 2 3743 := h1.sq (t:=3793) rfl
  have h5 : Residue 136501 5281 5 3593 := h2.bit (t:=362125676) rfl
  have h10 : Residue 136501 5281 10 2885 := h5.sq (t:=2444) rfl
  have h20 : Residue 136501 5281 20 369 := h10.sq (t:=1576) rfl
  have h41 : Residue 136501 5281 41 2831 := h20.bit (t:=3519430) rfl
  have h82 : Residue 136501 5281 82 3284 := h41.sq (t:=1517) rfl
  have h165 : Residue 136501 5281 165 4341 := h82.bit (t:=278757115) rfl
  have h330 : Residue 136501 5281 330 1673 := h165.sq (t:=3568) rfl
  have h660 : Residue 136501 5281 660 5280 := h330.sq (t:=529) rfl
  have h1320 : Residue 136501 5281 1320 1 := h660.sq (t:=5279) rfl
  have h2640 : Residue 136501 5281 2640 1 := h1320.sq (t:=0) rfl
  exact early (i:=2640) (by decide) (by decide) h2640

theorem node_5280_136500_1 : Node 720719999 26847 Allowed 5280 136500 1 :=
  leaf (major (b:=1) prime_136501 rfl test_5280_136501)
theorem node_5280_10500_13 : Node 720719999 26847 Allowed 5280 10500 13 :=
  fork (r:=13) (m:=1) (a:=5280) (b:=10500) Spectrum.Records.prime_13 node_68640_10500_1 node_5280_136500_1
theorem node_6240_115500_1 : Node 720719999 26847 Allowed 6240 115500 1 :=
  leaf (split_factor (a:=19) (b:=6079) (tiny (r:=19) (by decide) (by decide)) (tiny (r:=6079) (by decide) (by decide)))
theorem ord_2_1501501_1501500 : Order 2 1501501 1501500 := by
  have h0 := Residue.one 2 1501501
  have h1 : Residue 2 1501501 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 1501501 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 1501501 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 1501501 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 1501501 22 1191302 := h11.sq (t:=2) rfl
  have h45 : Residue 2 1501501 45 957533 := h22.bit (t:=1890375) rfl
  have h91 : Residue 2 1501501 91 765908 := h45.bit (t:=1221270) rfl
  have h183 : Residue 2 1501501 183 791057 := h91.bit (t:=781371) rfl
  have h366 : Residue 2 1501501 366 1115986 := h183.sq (t:=416763) rfl
  have h733 : Residue 2 1501501 733 486486 := h366.bit (t:=1658906) rfl
  have h1466 : Residue 2 1501501 1466 539075 := h733.sq (t:=157621) rfl
  have h2932 : Residue 2 1501501 2932 1352085 := h1466.sq (t:=193540) rfl
  have h5865 : Residue 2 1501501 5865 146875 := h2932.bit (t:=2435075) rfl
  have h11730 : Residue 2 1501501 11730 200758 := h5865.sq (t:=14367) rfl
  have h23460 : Residue 2 1501501 23460 484722 := h11730.sq (t:=26842) rfl
  have h46921 : Residue 2 1501501 46921 1081608 := h23460.bit (t:=312960) rfl
  have h93843 : Residue 2 1501501 93843 260553 := h46921.bit (t:=1558275) rfl
  have h187687 : Residue 2 1501501 187687 1002192 := h93843.bit (t:=90426) rfl
  have h375375 : Residue 2 1501501 375375 502882 := h187687.bit (t:=1337846) rfl
  have h750750 : Residue 2 1501501 750750 1501500 := h375375.sq (t:=168424) rfl
  have h1501500 : Residue 2 1501501 1501500 1 := h750750.sq (t:=1501499) rfl
  have f2 : Tests 2 1501501 1501500 2 := Tests.leaf primeTwo.arith (t:=750750) rfl
    (h750750.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 1501501 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 1501501 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 1501501 15 32768 := h7.bit (t:=0) rfl
  have h30 : Residue 2 1501501 30 168609 := h15.sq (t:=715) rfl
  have h61 : Residue 2 1501501 61 651395 := h30.bit (t:=37867) rfl
  have h122 : Residue 2 1501501 122 272431 := h61.sq (t:=282594) rfl
  have h244 : Residue 2 1501501 244 956832 := h122.sq (t:=49429) rfl
  have h488 : Residue 2 1501501 488 754983 := h244.sq (t:=609741) rfl
  have h977 : Residue 2 1501501 977 542839 := h488.bit (t:=759239) rfl
  have h1955 : Residue 2 1501501 1955 208336 := h977.bit (t:=392506) rfl
  have h3910 : Residue 2 1501501 3910 1500990 := h1955.sq (t:=28906) rfl
  have h7820 : Residue 2 1501501 7820 261121 := h3910.sq (t:=1500479) rfl
  have h15640 : Residue 2 1501501 15640 1016231 := h7820.sq (t:=45410) rfl
  have h31281 : Residue 2 1501501 31281 1130132 := h15640.bit (t:=1375590) rfl
  have h62562 : Residue 2 1501501 62562 565810 := h31281.sq (t:=850614) rfl
  have h125125 : Residue 2 1501501 125125 1345273 := h62562.bit (t:=426427) rfl
  have h250250 : Residue 2 1501501 250250 289229 := h125125.sq (t:=1205300) rfl
  have h500500 : Residue 2 1501501 500500 289228 := h250250.sq (t:=55713) rfl
  have f3 : Tests 2 1501501 1501500 3 := Tests.leaf primeThree.arith (t:=500500) rfl
    (h500500.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 1501501 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 1501501 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 1501501 18 262144 := h9.sq (t:=0) rfl
  have h36 : Residue 2 1501501 36 280469 := h18.sq (t:=45767) rfl
  have h73 : Residue 2 1501501 73 1448144 := h36.bit (t:=104778) rfl
  have h146 : Residue 2 1501501 146 123553 := h73.sq (t:=1396683) rfl
  have h293 : Residue 2 1501501 293 667785 := h146.bit (t:=20333) rfl
  have h586 : Residue 2 1501501 586 18231 := h293.sq (t:=296994) rfl
  have h1173 : Residue 2 1501501 1173 1075280 := h586.bit (t:=442) rfl
  have h2346 : Residue 2 1501501 2346 737853 := h1173.sq (t:=770047) rfl
  have h4692 : Residue 2 1501501 4692 805021 := h2346.sq (t:=362588) rfl
  have h9384 : Residue 2 1501501 9384 468334 := h4692.sq (t:=431607) rfl
  have h18768 : Residue 2 1501501 18768 472478 := h9384.sq (t:=146078) rfl
  have h37537 : Residue 2 1501501 37537 1100119 := h18768.bit (t:=297349) rfl
  have h75075 : Residue 2 1501501 75075 412753 := h37537.bit (t:=1612069) rfl
  have h150150 : Residue 2 1501501 150150 231046 := h75075.sq (t:=113463) rfl
  have h300300 : Residue 2 1501501 300300 890564 := h150150.sq (t:=35552) rfl
  have f5 : Tests 2 1501501 1501500 5 := Tests.leaf five_prime.arith (t:=300300) rfl
    (h300300.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2 1501501 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 1501501 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 1501501 26 1042820 := h13.sq (t:=44) rfl
  have h52 : Residue 2 1501501 52 942643 := h26.sq (t:=724257) rfl
  have h104 : Residue 2 1501501 104 1047158 := h52.sq (t:=591791) rfl
  have h209 : Residue 2 1501501 209 906837 := h104.bit (t:=1460591) rfl
  have h418 : Residue 2 1501501 418 766382 := h209.sq (t:=547687) rfl
  have h837 : Residue 2 1501501 837 1450510 := h418.bit (t:=782338) rfl
  have h1675 : Residue 2 1501501 1675 466199 := h837.bit (t:=2802501) rfl
  have h3351 : Residue 2 1501501 3351 1478704 := h1675.bit (t:=289498) rfl
  have h6703 : Residue 2 1501501 6703 367726 := h3351.bit (t:=2912506) rfl
  have h13406 : Residue 2 1501501 13406 234018 := h6703.sq (t:=90058) rfl
  have h26812 : Residue 2 1501501 26812 178351 := h13406.sq (t:=36473) rfl
  have h53625 : Residue 2 1501501 53625 1062533 := h26812.bit (t:=42369) rfl
  have h107250 : Residue 2 1501501 107250 777191 := h53625.sq (t:=751898) rfl
  have h214500 : Residue 2 1501501 214500 526700 := h107250.sq (t:=402281) rfl
  have f7 : Tests 2 1501501 1501500 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=214500) rfl
    (h214500.miss (by decide) (by decide) (by decide))
  have h8 : Residue 2 1501501 8 256 := h4.sq (t:=0) rfl
  have h16 : Residue 2 1501501 16 65536 := h8.sq (t:=0) rfl
  have h33 : Residue 2 1501501 33 1348872 := h16.bit (t:=5720) rfl
  have h66 : Residue 2 1501501 66 1325127 := h33.sq (t:=1211757) rfl
  have h133 : Residue 2 1501501 133 881817 := h66.bit (t:=2338941) rfl
  have h266 : Residue 2 1501501 266 880607 := h133.sq (t:=517882) rfl
  have h533 : Residue 2 1501501 533 957974 := h266.bit (t:=1032924) rfl
  have h1066 : Residue 2 1501501 1066 1277979 := h533.sq (t:=611197) rfl
  have h2132 : Residue 2 1501501 2132 1140210 := h1066.sq (t:=1087731) rfl
  have h4265 : Residue 2 1501501 4265 898995 := h2132.bit (t:=1731705) rfl
  have h8531 : Residue 2 1501501 8531 175538 := h4265.bit (t:=1076512) rfl
  have h17062 : Residue 2 1501501 17062 1287423 := h8531.sq (t:=20521) rfl
  have h34125 : Residue 2 1501501 34125 1153124 := h17062.bit (t:=2207734) rfl
  have h68250 : Residue 2 1501501 68250 208299 := h34125.sq (t:=885577) rfl
  have h136500 : Residue 2 1501501 136500 1100505 := h68250.sq (t:=28896) rfl
  have f11 : Tests 2 1501501 1501500 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=136500) rfl
    (h136500.miss (by decide) (by decide) (by decide))
  have h14 : Residue 2 1501501 14 16384 := h7.sq (t:=0) rfl
  have h28 : Residue 2 1501501 28 1168278 := h14.sq (t:=178) rfl
  have h56 : Residue 2 1501501 56 67278 := h28.sq (t:=909006) rfl
  have h112 : Residue 2 1501501 112 805270 := h56.sq (t:=3014) rfl
  have h225 : Residue 2 1501501 225 1060052 := h112.bit (t:=863748) rfl
  have h451 : Residue 2 1501501 451 815626 := h225.bit (t:=1496782) rfl
  have h902 : Residue 2 1501501 902 1249323 := h451.sq (t:=443053) rfl
  have h1804 : Residue 2 1501501 1804 671831 := h902.sq (t:=1039498) rfl
  have h3609 : Residue 2 1501501 3609 873415 := h1804.bit (t:=601207) rfl
  have h7218 : Residue 2 1501501 7218 1164165 := h3609.sq (t:=508060) rfl
  have h14437 : Residue 2 1501501 14437 1139717 := h7218.bit (t:=1805233) rfl
  have h28875 : Residue 2 1501501 28875 637970 := h14437.bit (t:=1730208) rfl
  have h57750 : Residue 2 1501501 57750 1352335 := h28875.sq (t:=271065) rfl
  have h115500 : Residue 2 1501501 115500 1253738 := h57750.sq (t:=1217987) rfl
  have f13 : Tests 2 1501501 1501500 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=115500) rfl
    (h115500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1501500 (((f2.pair f2).pair (f3.pair f5)).pair ((f5.pair f5).pair (f7.pair (f11.pair f13))))

theorem prime_1501501 : Prime 1501501 := lucas (a:=2) (k:=1501500) (by decide) rfl ord_2_1501501_1501500

theorem test_480_1501501 : Case 720719999 Allowed 1501501 480 1 := by
  exact composite_q (nonprime (a:=13) (b:=37) (by decide) (by decide) rfl)

theorem node_480_1501500_1 : Node 720719999 26847 Allowed 480 1501500 1 :=
  leaf (major (b:=1) prime_1501501 rfl test_480_1501501)
theorem node_480_115500_13 : Node 720719999 26847 Allowed 480 115500 13 :=
  fork (r:=13) (m:=1) (a:=480) (b:=115500) Spectrum.Records.prime_13 node_6240_115500_1 node_480_1501500_1
theorem node_480_10500_143 : Node 720719999 26847 Allowed 480 10500 143 :=
  fork (r:=11) (m:=13) (a:=480) (b:=10500) Spectrum.Records.prime_11 node_5280_10500_13 node_480_115500_13
theorem node_480_1500_1001 : Node 720719999 26847 Allowed 480 1500 1001 :=
  fork (r:=7) (m:=143) (a:=480) (b:=1500) Spectrum.Records.prime_7 node_3360_1500_143 node_480_10500_143
theorem node_480_300_5005 : Node 720719999 26847 Allowed 480 300 5005 :=
  fork (r:=5) (m:=1001) (a:=480) (b:=300) five_prime node_2400_300_1001 node_480_1500_1001
theorem node_480_60_25025 : Node 720719999 26847 Allowed 480 60 25025 :=
  fork (r:=5) (m:=5005) (a:=480) (b:=60) five_prime node_2400_60_5005 node_480_300_5005
theorem node_480_12_125125 : Node 720719999 26847 Allowed 480 12 125125 :=
  fork (r:=5) (m:=25025) (a:=480) (b:=12) five_prime node_2400_12_25025 node_480_60_25025
theorem node_96096_7500_1 : Node 720719999 26847 Allowed 96096 7500 1 :=
  prune (by decide) (by decide)
theorem ord_7_97501_97500 : Order 7 97501 97500 := by
  have h0 := Residue.one 7 97501
  have h1 : Residue 7 97501 1 7 := h0.bit (t:=0) rfl
  have h2 : Residue 7 97501 2 49 := h1.sq (t:=0) rfl
  have h5 : Residue 7 97501 5 16807 := h2.bit (t:=0) rfl
  have h11 : Residue 7 97501 11 6463 := h5.bit (t:=20280) rfl
  have h23 : Residue 7 97501 23 84585 := h11.bit (t:=2998) rfl
  have h47 : Residue 7 97501 47 89416 := h23.bit (t:=513659) rfl
  have h95 : Residue 7 97501 95 95883 := h47.bit (t:=574009) rfl
  have h190 : Residue 7 97501 190 82898 := h95.sq (t:=94291) rfl
  have h380 : Residue 7 97501 380 12922 := h190.sq (t:=70482) rfl
  have h761 : Residue 7 97501 761 4600 := h380.bit (t:=11988) rfl
  have h1523 : Residue 7 97501 1523 15981 := h761.bit (t:=1519) rfl
  have h3046 : Residue 7 97501 3046 37242 := h1523.sq (t:=2619) rfl
  have h6093 : Residue 7 97501 6093 6372 := h3046.bit (t:=99576) rfl
  have h12187 : Residue 7 97501 12187 1273 := h6093.bit (t:=2915) rfl
  have h24375 : Residue 7 97501 24375 33587 := h12187.bit (t:=116) rfl
  have h48750 : Residue 7 97501 48750 97500 := h24375.sq (t:=11569) rfl
  have h97500 : Residue 7 97501 97500 1 := h48750.sq (t:=97499) rfl
  have f2 : Tests 7 97501 97500 2 := Tests.leaf primeTwo.arith (t:=48750) rfl
    (h48750.miss (by decide) (by decide) (by decide))
  have h3 : Residue 7 97501 3 343 := h1.bit (t:=0) rfl
  have h7 : Residue 7 97501 7 43535 := h3.bit (t:=8) rfl
  have h15 : Residue 7 97501 15 15004 := h7.bit (t:=136071) rfl
  have h31 : Residue 7 97501 31 28950 := h15.bit (t:=16162) rfl
  have h63 : Residue 7 97501 63 82330 := h31.bit (t:=60170) rfl
  have h126 : Residue 7 97501 126 56881 := h63.sq (t:=69519) rfl
  have h253 : Residue 7 97501 253 19841 := h126.bit (t:=232286) rfl
  have h507 : Residue 7 97501 507 83705 := h253.bit (t:=28262) rfl
  have h1015 : Residue 7 97501 1015 53648 := h507.bit (t:=503027) rfl
  have h2031 : Residue 7 97501 2031 26197 := h1015.bit (t:=206631) rfl
  have h4062 : Residue 7 97501 4062 70771 := h2031.sq (t:=7038) rfl
  have h8125 : Residue 7 97501 8125 39004 := h4062.bit (t:=359583) rfl
  have h16250 : Residue 7 97501 16250 3913 := h8125.sq (t:=15603) rfl
  have h32500 : Residue 7 97501 32500 3912 := h16250.sq (t:=157) rfl
  have f3 : Tests 7 97501 97500 3 := Tests.leaf primeThree.arith (t:=32500) rfl
    (h32500.miss (by decide) (by decide) (by decide))
  have h4 : Residue 7 97501 4 2401 := h2.sq (t:=0) rfl
  have h9 : Residue 7 97501 9 85694 := h4.bit (t:=413) rfl
  have h19 : Residue 7 97501 19 46735 := h9.bit (t:=527217) rfl
  have h38 : Residue 7 97501 38 40324 := h19.sq (t:=22401) rfl
  have h76 : Residue 7 97501 76 799 := h38.sq (t:=16677) rfl
  have h152 : Residue 7 97501 152 53395 := h76.sq (t:=6) rfl
  have h304 : Residue 7 97501 304 96785 := h152.sq (t:=29240) rfl
  have h609 : Residue 7 97501 609 78556 := h304.bit (t:=672519) rfl
  have h1218 : Residue 7 97501 1218 11844 := h609.sq (t:=63292) rfl
  have h2437 : Residue 7 97501 2437 29781 := h1218.bit (t:=10071) rfl
  have h4875 : Residue 7 97501 4875 77053 := h2437.bit (t:=63674) rfl
  have h9750 : Residue 7 97501 9750 36416 := h4875.sq (t:=60893) rfl
  have h19500 : Residue 7 97501 19500 13955 := h9750.sq (t:=13601) rfl
  have f5 : Tests 7 97501 97500 5 := Tests.leaf five_prime.arith (t:=19500) rfl
    (h19500.miss (by decide) (by decide) (by decide))
  have h14 : Residue 7 97501 14 71787 := h7.sq (t:=19438) rfl
  have h29 : Residue 7 97501 29 96102 := h14.bit (t:=369981) rfl
  have h58 : Residue 7 97501 58 7181 := h29.sq (t:=94723) rfl
  have h117 : Residue 7 97501 117 18625 := h58.bit (t:=3702) rfl
  have h234 : Residue 7 97501 234 79568 := h117.sq (t:=3557) rfl
  have h468 : Residue 7 97501 468 34191 := h234.sq (t:=64933) rfl
  have h937 : Residue 7 97501 937 9938 := h468.bit (t:=83929) rfl
  have h1875 : Residue 7 97501 1875 64818 := h937.bit (t:=7090) rfl
  have h3750 : Residue 7 97501 3750 55034 := h1875.sq (t:=43090) rfl
  have h7500 : Residue 7 97501 7500 67593 := h3750.sq (t:=31063) rfl
  have f13 : Tests 7 97501 97500 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=7500) rfl
    (h7500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h97500 (((f2.pair f2).pair (f3.pair f5)).pair ((f5.pair f5).pair (f5.pair f13)))

theorem prime_97501 : Prime 97501 := lucas (a:=7) (k:=97500) (by decide) rfl ord_7_97501_97500

theorem test_7392_97501 : Case 720719999 Allowed 97501 7392 1 := by
  have h0 := Residue.one 97501 7393
  have h1 : Residue 97501 7393 1 1392 := h0.bit (t:=13) rfl
  have h2 : Residue 97501 7393 2 698 := h1.sq (t:=262) rfl
  have h4 : Residue 97501 7393 4 6659 := h2.sq (t:=65) rfl
  have h9 : Residue 97501 7393 9 2432 := h4.bit (t:=584798693) rfl
  have h19 : Residue 97501 7393 19 1302 := h9.bit (t:=78003754) rfl
  have h38 : Residue 97501 7393 38 2207 := h19.sq (t:=229) rfl
  have h77 : Residue 97501 7393 77 5399 := h38.bit (t:=64238150) rfl
  have h154 : Residue 97501 7393 154 5995 := h77.sq (t:=3942) rfl
  have h308 : Residue 97501 7393 308 2652 := h154.sq (t:=4861) rfl
  have h616 : Residue 97501 7393 616 2361 := h308.sq (t:=951) rfl
  have h1232 : Residue 97501 7393 1232 7392 := h616.sq (t:=753) rfl
  have h2464 : Residue 97501 7393 2464 1 := h1232.sq (t:=7391) rfl
  exact early (i:=2464) (by decide) (by decide) h2464

theorem node_7392_97500_1 : Node 720719999 26847 Allowed 7392 97500 1 :=
  leaf (major (b:=1) prime_97501 rfl test_7392_97501)
theorem node_7392_7500_13 : Node 720719999 26847 Allowed 7392 7500 13 :=
  fork (r:=13) (m:=1) (a:=7392) (b:=7500) Spectrum.Records.prime_13 node_96096_7500_1 node_7392_97500_1
theorem node_8736_82500_1 : Node 720719999 26847 Allowed 8736 82500 1 :=
  leaf (split_factor (a:=391) (b:=211) (tiny (r:=391) (by decide) (by decide)) (tiny (r:=211) (by decide) (by decide)))
theorem node_672_1072500_1 : Node 720719999 26847 Allowed 672 1072500 1 :=
  leaf (split_factor (a:=193) (b:=5557) (tiny (r:=193) (by decide) (by decide)) (tiny (r:=5557) (by decide) (by decide)))
theorem node_672_82500_13 : Node 720719999 26847 Allowed 672 82500 13 :=
  fork (r:=13) (m:=1) (a:=672) (b:=82500) Spectrum.Records.prime_13 node_8736_82500_1 node_672_1072500_1
theorem node_672_7500_143 : Node 720719999 26847 Allowed 672 7500 143 :=
  fork (r:=11) (m:=13) (a:=672) (b:=7500) Spectrum.Records.prime_11 node_7392_7500_13 node_672_82500_13
theorem ord_10_52501_52500 : Order 10 52501 52500 := by
  have h0 := Residue.one 10 52501
  have h1 : Residue 10 52501 1 10 := h0.bit (t:=0) rfl
  have h3 : Residue 10 52501 3 1000 := h1.bit (t:=0) rfl
  have h6 : Residue 10 52501 6 2481 := h3.sq (t:=19) rfl
  have h12 : Residue 10 52501 12 12744 := h6.sq (t:=117) rfl
  have h25 : Residue 10 52501 25 29426 := h12.bit (t:=30934) rfl
  have h51 : Residue 10 52501 51 9832 := h25.bit (t:=164928) rfl
  have h102 : Residue 10 52501 102 13883 := h51.sq (t:=1841) rfl
  have h205 : Residue 10 52501 205 12679 := h102.bit (t:=36711) rfl
  have h410 : Residue 10 52501 410 51480 := h205.sq (t:=3061) rfl
  have h820 : Residue 10 52501 820 44922 := h410.sq (t:=50478) rfl
  have h1640 : Residue 10 52501 1640 5147 := h820.sq (t:=38437) rfl
  have h3281 : Residue 10 52501 3281 48545 := h1640.bit (t:=5045) rfl
  have h6562 : Residue 10 52501 6562 4638 := h3281.sq (t:=44887) rfl
  have h13125 : Residue 10 52501 13125 13843 := h6562.bit (t:=4097) rfl
  have h26250 : Residue 10 52501 26250 52500 := h13125.sq (t:=3649) rfl
  have h52500 : Residue 10 52501 52500 1 := h26250.sq (t:=52499) rfl
  have f2 : Tests 10 52501 52500 2 := Tests.leaf primeTwo.arith (t:=26250) rfl
    (h26250.miss (by decide) (by decide) (by decide))
  have h2 : Residue 10 52501 2 100 := h1.sq (t:=0) rfl
  have h4 : Residue 10 52501 4 10000 := h2.sq (t:=0) rfl
  have h8 : Residue 10 52501 8 38096 := h4.sq (t:=1904) rfl
  have h17 : Residue 10 52501 17 43227 := h8.bit (t:=276433) rfl
  have h34 : Residue 10 52501 34 10438 := h17.sq (t:=35591) rfl
  have h68 : Residue 10 52501 68 12269 := h34.sq (t:=2075) rfl
  have h136 : Residue 10 52501 136 7994 := h68.sq (t:=2867) rfl
  have h273 : Residue 10 52501 273 50689 := h136.bit (t:=12171) rfl
  have h546 : Residue 10 52501 546 28282 := h273.sq (t:=48939) rfl
  have h1093 : Residue 10 52501 1093 30387 := h546.bit (t:=152353) rfl
  have h2187 : Residue 10 52501 2187 31814 := h1093.bit (t:=175876) rfl
  have h4375 : Residue 10 52501 4375 5677 := h2187.bit (t:=192783) rfl
  have h8750 : Residue 10 52501 8750 45216 := h4375.sq (t:=613) rfl
  have h17500 : Residue 10 52501 17500 45215 := h8750.sq (t:=38941) rfl
  have f3 : Tests 10 52501 52500 3 := Tests.leaf primeThree.arith (t:=17500) rfl
    (h17500.miss (by decide) (by decide) (by decide))
  have h5 : Residue 10 52501 5 47499 := h2.bit (t:=1) rfl
  have h10 : Residue 10 52501 10 29528 := h5.sq (t:=42973) rfl
  have h20 : Residue 10 52501 20 18677 := h10.sq (t:=16607) rfl
  have h41 : Residue 10 52501 41 31848 := h20.bit (t:=66442) rfl
  have h82 : Residue 10 52501 82 28285 := h41.sq (t:=19319) rfl
  have h164 : Residue 10 52501 164 30987 := h82.sq (t:=15238) rfl
  have h328 : Residue 10 52501 328 3380 := h164.sq (t:=18289) rfl
  have h656 : Residue 10 52501 656 31683 := h328.sq (t:=217) rfl
  have h1312 : Residue 10 52501 1312 45870 := h656.sq (t:=19119) rfl
  have h2625 : Residue 10 52501 2625 5735 := h1312.bit (t:=400765) rfl
  have h5250 : Residue 10 52501 5250 24599 := h2625.sq (t:=626) rfl
  have h10500 : Residue 10 52501 10500 36776 := h5250.sq (t:=11525) rfl
  have f5 : Tests 10 52501 52500 5 := Tests.leaf five_prime.arith (t:=10500) rfl
    (h10500.miss (by decide) (by decide) (by decide))
  have h7 : Residue 10 52501 7 24810 := h3.bit (t:=190) rfl
  have h14 : Residue 10 52501 14 14376 := h7.sq (t:=11724) rfl
  have h29 : Residue 10 52501 29 44396 := h14.bit (t:=39364) rfl
  have h58 : Residue 10 52501 58 12274 := h29.sq (t:=37542) rfl
  have h117 : Residue 10 52501 117 47066 := h58.bit (t:=28694) rfl
  have h234 : Residue 10 52501 234 33663 := h117.sq (t:=42193) rfl
  have h468 : Residue 10 52501 468 15985 := h234.sq (t:=21584) rfl
  have h937 : Residue 10 52501 937 31081 := h468.bit (t:=48669) rfl
  have h1875 : Residue 10 52501 1875 49109 := h937.bit (t:=184001) rfl
  have h3750 : Residue 10 52501 3750 7945 := h1875.sq (t:=45936) rfl
  have h7500 : Residue 10 52501 7500 16823 := h3750.sq (t:=1202) rfl
  have f7 : Tests 10 52501 52500 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=7500) rfl
    (h7500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h52500 (((f2.pair f2).pair (f3.pair f5)).pair ((f5.pair f5).pair (f5.pair f7)))

theorem prime_52501 : Prime 52501 := lucas (a:=10) (k:=52500) (by decide) rfl ord_10_52501_52500

theorem test_13728_52501 : Case 720719999 Allowed 52501 13728 1 := by
  exact lower_tail (by decide)

theorem node_13728_52500_1 : Node 720719999 26847 Allowed 13728 52500 1 :=
  leaf (major (b:=1) prime_52501 rfl test_13728_52501)
theorem node_1056_682500_1 : Node 720719999 26847 Allowed 1056 682500 1 :=
  leaf (split_factor (a:=317) (b:=2153) (tiny (r:=317) (by decide) (by decide)) (tiny (r:=2153) (by decide) (by decide)))
theorem node_1056_52500_13 : Node 720719999 26847 Allowed 1056 52500 13 :=
  fork (r:=13) (m:=1) (a:=1056) (b:=52500) Spectrum.Records.prime_13 node_13728_52500_1 node_1056_682500_1
theorem node_1248_577500_1 : Node 720719999 26847 Allowed 1248 577500 1 :=
  leaf (split_factor (a:=271) (b:=2131) (tiny (r:=271) (by decide) (by decide)) (tiny (r:=2131) (by decide) (by decide)))
theorem node_96_7507500_1 : Node 720719999 26847 Allowed 96 7507500 1 :=
  leaf (split_factor (a:=739) (b:=10159) (tiny (r:=739) (by decide) (by decide)) (tiny (r:=10159) (by decide) (by decide)))
theorem node_96_577500_13 : Node 720719999 26847 Allowed 96 577500 13 :=
  fork (r:=13) (m:=1) (a:=96) (b:=577500) Spectrum.Records.prime_13 node_1248_577500_1 node_96_7507500_1
theorem node_96_52500_143 : Node 720719999 26847 Allowed 96 52500 143 :=
  fork (r:=11) (m:=13) (a:=96) (b:=52500) Spectrum.Records.prime_11 node_1056_52500_13 node_96_577500_13
theorem node_96_7500_1001 : Node 720719999 26847 Allowed 96 7500 1001 :=
  fork (r:=7) (m:=143) (a:=96) (b:=7500) Spectrum.Records.prime_7 node_672_7500_143 node_96_52500_143
theorem node_96_1500_5005 : Node 720719999 26847 Allowed 96 1500 5005 :=
  fork (r:=5) (m:=1001) (a:=96) (b:=1500) five_prime node_480_1500_1001 node_96_7500_1001
theorem node_96_300_25025 : Node 720719999 26847 Allowed 96 300 25025 :=
  fork (r:=5) (m:=5005) (a:=96) (b:=300) five_prime node_480_300_5005 node_96_1500_5005
theorem node_96_60_125125 : Node 720719999 26847 Allowed 96 60 125125 :=
  fork (r:=5) (m:=25025) (a:=96) (b:=60) five_prime node_480_60_25025 node_96_300_25025
theorem node_96_12_625625 : Node 720719999 26847 Allowed 96 12 625625 :=
  fork (r:=5) (m:=125125) (a:=96) (b:=12) five_prime node_480_12_125125 node_96_60_125125
theorem node_96_4_1876875 : Node 720719999 26847 Allowed 96 4 1876875 :=
  fork (r:=3) (m:=625625) (a:=96) (b:=4) primeThree node_288_4_625625 node_96_12_625625
theorem node_140000_36_143 : Node 720719999 26847 Allowed 140000 36 143 :=
  prune (by decide) (by decide)
theorem node_220000_252_13 : Node 720719999 26847 Allowed 220000 252 13 :=
  prune (by decide) (by decide)
theorem node_260000_2772_1 : Node 720719999 26847 Allowed 260000 2772 1 :=
  prune (by decide) (by decide)
theorem ord_2_36037_36036 : Order 2 36037 36036 := by
  have h0 := Residue.one 2 36037
  have h1 : Residue 2 36037 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 36037 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 36037 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 36037 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 36037 17 22961 := h8.bit (t:=3) rfl
  have h35 : Residue 2 36037 35 8459 := h17.bit (t:=29259) rfl
  have h70 : Residue 2 36037 70 21236 := h35.sq (t:=1985) rfl
  have h140 : Residue 2 36037 140 678 := h70.sq (t:=12514) rfl
  have h281 : Residue 2 36037 281 18443 := h140.bit (t:=25) rfl
  have h563 : Residue 2 36037 563 18049 := h281.bit (t:=18877) rfl
  have h1126 : Residue 2 36037 1126 27958 := h563.sq (t:=9039) rfl
  have h2252 : Residue 2 36037 2252 7234 := h1126.sq (t:=21690) rfl
  have h4504 : Residue 2 36037 4504 5032 := h2252.sq (t:=1452) rfl
  have h9009 : Residue 2 36037 9009 10063 := h4504.bit (t:=1405) rfl
  have h18018 : Residue 2 36037 18018 36036 := h9009.sq (t:=2809) rfl
  have h36036 : Residue 2 36037 36036 1 := h18018.sq (t:=36035) rfl
  have f2 : Tests 2 36037 36036 2 := Tests.leaf primeTwo.arith (t:=18018) rfl
    (h18018.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 36037 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 36037 11 2048 := h5.bit (t:=0) rfl
  have h23 : Residue 2 36037 23 28024 := h11.bit (t:=232) rfl
  have h46 : Residue 2 36037 46 26272 := h23.sq (t:=21792) rfl
  have h93 : Residue 2 36037 93 2646 := h46.bit (t:=38306) rfl
  have h187 : Residue 2 36037 187 20276 := h93.bit (t:=388) rfl
  have h375 : Residue 2 36037 375 12160 := h187.bit (t:=22816) rfl
  have h750 : Residue 2 36037 750 5789 := h375.sq (t:=4103) rfl
  have h1501 : Residue 2 36037 1501 32259 := h750.bit (t:=1859) rfl
  have h3003 : Residue 2 36037 3003 5264 := h1501.bit (t:=57754) rfl
  have h6006 : Residue 2 36037 6006 33280 := h3003.sq (t:=768) rfl
  have h12012 : Residue 2 36037 12012 33279 := h6006.sq (t:=30733) rfl
  have f3 : Tests 2 36037 36036 3 := Tests.leaf primeThree.arith (t:=12012) rfl
    (h12012.miss (by decide) (by decide) (by decide))
  have h10 : Residue 2 36037 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 36037 20 3503 := h10.sq (t:=29) rfl
  have h40 : Residue 2 36037 40 18429 := h20.sq (t:=340) rfl
  have h80 : Residue 2 36037 80 15353 := h40.sq (t:=9424) rfl
  have h160 : Residue 2 36037 160 32629 := h80.sq (t:=6540) rfl
  have h321 : Residue 2 36037 321 21100 := h160.bit (t:=59086) rfl
  have h643 : Residue 2 36037 643 17804 := h321.bit (t:=24708) rfl
  have h1287 : Residue 2 36037 1287 1928 := h643.bit (t:=17592) rfl
  have h2574 : Residue 2 36037 2574 5373 := h1287.sq (t:=103) rfl
  have h5148 : Residue 2 36037 5148 3492 := h2574.sq (t:=801) rfl
  have f7 : Tests 2 36037 36036 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=5148) rfl
    (h5148.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 36037 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 36037 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 36037 12 4096 := h6.sq (t:=0) rfl
  have h25 : Residue 2 36037 25 3985 := h12.bit (t:=931) rfl
  have h51 : Residue 2 36037 51 11853 := h25.bit (t:=881) rfl
  have h102 : Residue 2 36037 102 21383 := h51.sq (t:=3898) rfl
  have h204 : Residue 2 36037 204 31270 := h102.sq (t:=12687) rfl
  have h409 : Residue 2 36037 409 5921 := h204.bit (t:=54267) rfl
  have h819 : Residue 2 36037 819 24517 := h409.bit (t:=1945) rfl
  have h1638 : Residue 2 36037 1638 22166 := h819.sq (t:=16679) rfl
  have h3276 : Residue 2 36037 3276 3098 := h1638.sq (t:=13634) rfl
  have f11 : Tests 2 36037 36036 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=3276) rfl
    (h3276.miss (by decide) (by decide) (by decide))
  have h21 : Residue 2 36037 21 7006 := h10.bit (t:=58) rfl
  have h43 : Residue 2 36037 43 3284 := h21.bit (t:=2724) rfl
  have h86 : Residue 2 36037 86 9593 := h43.sq (t:=299) rfl
  have h173 : Residue 2 36037 173 10339 := h86.bit (t:=5107) rfl
  have h346 : Residue 2 36037 346 9179 := h173.sq (t:=2966) rfl
  have h693 : Residue 2 36037 693 35107 := h346.bit (t:=4675) rfl
  have h1386 : Residue 2 36037 1386 12 := h693.sq (t:=34201) rfl
  have h2772 : Residue 2 36037 2772 144 := h1386.sq (t:=0) rfl
  have f13 : Tests 2 36037 36036 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=2772) rfl
    (h2772.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h36036 ((f2.pair (f2.pair f3)).pair ((f3.pair f7).pair (f11.pair f13)))

theorem prime_36037 : Prime 36037 := lucas (a:=2) (k:=36036) (by decide) rfl ord_2_36037_36036

theorem test_20000_36037 : Case 720719999 Allowed 36037 20000 1 := by
  exact lower_tail (by decide)

theorem node_20000_36036_1 : Node 720719999 26847 Allowed 20000 36036 1 :=
  leaf (major (b:=1) prime_36037 rfl test_20000_36037)
theorem node_20000_2772_13 : Node 720719999 26847 Allowed 20000 2772 13 :=
  fork (r:=13) (m:=1) (a:=20000) (b:=2772) Spectrum.Records.prime_13 node_260000_2772_1 node_20000_36036_1
theorem node_20000_252_143 : Node 720719999 26847 Allowed 20000 252 143 :=
  fork (r:=11) (m:=13) (a:=20000) (b:=252) Spectrum.Records.prime_11 node_220000_252_13 node_20000_2772_13
theorem node_20000_36_1001 : Node 720719999 26847 Allowed 20000 36 1001 :=
  fork (r:=7) (m:=143) (a:=20000) (b:=36) Spectrum.Records.prime_7 node_140000_36_143 node_20000_252_143
theorem node_28000_180_143 : Node 720719999 26847 Allowed 28000 180 143 :=
  prune (by decide) (by decide)
theorem node_44000_1260_13 : Node 720719999 26847 Allowed 44000 1260 13 :=
  prune (by decide) (by decide)
theorem node_52000_13860_1 : Node 720719999 26847 Allowed 52000 13860 1 :=
  prune (by decide) (by decide)
theorem test_4000_180181 : Case 720719999 Allowed 180181 4000 1 := by
  exact fun _ => ⟨2,by decide,rfl⟩

theorem node_4000_180180_1 : Node 720719999 26847 Allowed 4000 180180 1 :=
  leaf (major (b:=1) Spectrum.Records.prime_180181 rfl test_4000_180181)
theorem node_4000_13860_13 : Node 720719999 26847 Allowed 4000 13860 13 :=
  fork (r:=13) (m:=1) (a:=4000) (b:=13860) Spectrum.Records.prime_13 node_52000_13860_1 node_4000_180180_1
theorem node_4000_1260_143 : Node 720719999 26847 Allowed 4000 1260 143 :=
  fork (r:=11) (m:=13) (a:=4000) (b:=1260) Spectrum.Records.prime_11 node_44000_1260_13 node_4000_13860_13
theorem node_4000_180_1001 : Node 720719999 26847 Allowed 4000 180 1001 :=
  fork (r:=7) (m:=143) (a:=4000) (b:=180) Spectrum.Records.prime_7 node_28000_180_143 node_4000_1260_143
theorem node_4000_36_5005 : Node 720719999 26847 Allowed 4000 36 5005 :=
  fork (r:=5) (m:=1001) (a:=4000) (b:=36) five_prime node_20000_36_1001 node_4000_180_1001
theorem node_61600_900_13 : Node 720719999 26847 Allowed 61600 900 13 :=
  prune (by decide) (by decide)
theorem node_72800_9900_1 : Node 720719999 26847 Allowed 72800 9900 1 :=
  prune (by decide) (by decide)
theorem node_5600_128700_1 : Node 720719999 26847 Allowed 5600 128700 1 :=
  leaf (split_factor (a:=179) (b:=719) (tiny (r:=179) (by decide) (by decide)) (tiny (r:=719) (by decide) (by decide)))
theorem node_5600_9900_13 : Node 720719999 26847 Allowed 5600 9900 13 :=
  fork (r:=13) (m:=1) (a:=5600) (b:=9900) Spectrum.Records.prime_13 node_72800_9900_1 node_5600_128700_1
theorem node_5600_900_143 : Node 720719999 26847 Allowed 5600 900 143 :=
  fork (r:=11) (m:=13) (a:=5600) (b:=900) Spectrum.Records.prime_11 node_61600_900_13 node_5600_9900_13
theorem node_114400_6300_1 : Node 720719999 26847 Allowed 114400 6300 1 :=
  prune (by decide) (by decide)
theorem ord_2_81901_81900 : Order 2 81901 81900 := by
  have h0 := Residue.one 2 81901
  have h1 : Residue 2 81901 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 81901 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 81901 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 81901 9 512 := h4.bit (t:=0) rfl
  have h19 : Residue 2 81901 19 32882 := h9.bit (t:=6) rfl
  have h39 : Residue 2 81901 39 19745 := h19.bit (t:=26403) rfl
  have h79 : Residue 2 81901 79 32530 := h39.bit (t:=9520) rfl
  have h159 : Residue 2 81901 159 79960 := h79.bit (t:=25840) rfl
  have h319 : Residue 2 81901 319 70 := h159.bit (t:=156130) rfl
  have h639 : Residue 2 81901 639 9800 := h319.bit (t:=0) rfl
  have h1279 : Residue 2 81901 1279 22155 := h639.bit (t:=2345) rfl
  have h2559 : Residue 2 81901 2559 22664 := h1279.bit (t:=11986) rfl
  have h5118 : Residue 2 81901 5118 55725 := h2559.sq (t:=6271) rfl
  have h10237 : Residue 2 81901 10237 80321 := h5118.bit (t:=75829) rfl
  have h20475 : Residue 2 81901 20475 78740 := h10237.bit (t:=157542) rfl
  have h40950 : Residue 2 81901 40950 81900 := h20475.sq (t:=75700) rfl
  have h81900 : Residue 2 81901 81900 1 := h40950.sq (t:=81899) rfl
  have f2 : Tests 2 81901 81900 2 := Tests.leaf primeTwo.arith (t:=40950) rfl
    (h40950.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 81901 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 81901 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 81901 13 8192 := h6.bit (t:=0) rfl
  have h26 : Residue 2 81901 26 31945 := h13.sq (t:=819) rfl
  have h53 : Residue 2 81901 53 75031 := h26.bit (t:=24919) rfl
  have h106 : Residue 2 81901 106 21924 := h53.sq (t:=68737) rfl
  have h213 : Residue 2 81901 213 51515 := h106.bit (t:=11737) rfl
  have h426 : Residue 2 81901 426 39023 := h213.sq (t:=32402) rfl
  have h853 : Residue 2 81901 853 18472 := h426.bit (t:=37186) rfl
  have h1706 : Residue 2 81901 1706 15218 := h853.sq (t:=4166) rfl
  have h3412 : Residue 2 81901 3412 53397 := h1706.sq (t:=2827) rfl
  have h6825 : Residue 2 81901 6825 40192 := h3412.bit (t:=69626) rfl
  have h13650 : Residue 2 81901 13650 63441 := h6825.sq (t:=19723) rfl
  have h27300 : Residue 2 81901 27300 63440 := h13650.sq (t:=49141) rfl
  have f3 : Tests 2 81901 81900 3 := Tests.leaf primeThree.arith (t:=27300) rfl
    (h27300.miss (by decide) (by decide) (by decide))
  have h7 : Residue 2 81901 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 81901 15 32768 := h7.bit (t:=0) rfl
  have h31 : Residue 2 81901 31 39428 := h15.bit (t:=26220) rfl
  have h63 : Residue 2 81901 63 8606 := h31.bit (t:=37962) rfl
  have h127 : Residue 2 81901 127 49464 := h63.bit (t:=1808) rfl
  have h255 : Residue 2 81901 255 35545 := h127.bit (t:=59747) rfl
  have h511 : Residue 2 81901 511 2497 := h255.bit (t:=30853) rfl
  have h1023 : Residue 2 81901 1023 21066 := h511.bit (t:=152) rfl
  have h2047 : Residue 2 81901 2047 73476 := h1023.bit (t:=10836) rfl
  have h4095 : Residue 2 81901 4095 26817 := h2047.bit (t:=131835) rfl
  have h8190 : Residue 2 81901 8190 60709 := h4095.sq (t:=8780) rfl
  have h16380 : Residue 2 81901 16380 37681 := h8190.sq (t:=45000) rfl
  have f5 : Tests 2 81901 81900 5 := Tests.leaf five_prime.arith (t:=16380) rfl
    (h16380.miss (by decide) (by decide) (by decide))
  have h5 : Residue 2 81901 5 32 := h2.bit (t:=0) rfl
  have h11 : Residue 2 81901 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 81901 22 17353 := h11.sq (t:=51) rfl
  have h45 : Residue 2 81901 45 35165 := h22.bit (t:=7353) rfl
  have h91 : Residue 2 81901 91 71854 := h45.bit (t:=30196) rfl
  have h182 : Residue 2 81901 182 40177 := h91.sq (t:=63039) rfl
  have h365 : Residue 2 81901 365 9040 := h182.bit (t:=39418) rfl
  have h731 : Residue 2 81901 731 50705 := h365.bit (t:=1995) rfl
  have h1462 : Residue 2 81901 1462 42734 := h731.sq (t:=31391) rfl
  have h2925 : Residue 2 81901 2925 14417 := h1462.bit (t:=44595) rfl
  have h5850 : Residue 2 81901 5850 67052 := h2925.sq (t:=2537) rfl
  have h11700 : Residue 2 81901 11700 15309 := h5850.sq (t:=54895) rfl
  have f7 : Tests 2 81901 81900 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=11700) rfl
    (h11700.miss (by decide) (by decide) (by decide))
  have h12 : Residue 2 81901 12 4096 := h6.sq (t:=0) rfl
  have h24 : Residue 2 81901 24 69412 := h12.sq (t:=204) rfl
  have h49 : Residue 2 81901 49 71234 := h24.bit (t:=117654) rfl
  have h98 : Residue 2 81901 98 24400 := h49.sq (t:=61956) rfl
  have h196 : Residue 2 81901 196 21631 := h98.sq (t:=7269) rfl
  have h393 : Residue 2 81901 393 81397 := h196.bit (t:=11425) rfl
  have h787 : Residue 2 81901 787 16626 := h393.bit (t:=161792) rfl
  have h1575 : Residue 2 81901 1575 16002 := h787.bit (t:=6750) rfl
  have h3150 : Residue 2 81901 3150 41478 := h1575.sq (t:=3126) rfl
  have h6300 : Residue 2 81901 6300 12078 := h3150.sq (t:=21006) rfl
  have f13 : Tests 2 81901 81900 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=6300) rfl
    (h6300.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h81900 (((f2.pair f2).pair (f3.pair f3)).pair ((f5.pair f5).pair (f7.pair f13)))

theorem prime_81901 : Prime 81901 := lucas (a:=2) (k:=81900) (by decide) rfl ord_2_81901_81900

theorem test_8800_81901 : Case 720719999 Allowed 81901 8800 1 := by
  exact composite_q (nonprime (a:=13) (b:=677) (by decide) (by decide) rfl)

theorem node_8800_81900_1 : Node 720719999 26847 Allowed 8800 81900 1 :=
  leaf (major (b:=1) prime_81901 rfl test_8800_81901)
theorem node_8800_6300_13 : Node 720719999 26847 Allowed 8800 6300 13 :=
  fork (r:=13) (m:=1) (a:=8800) (b:=6300) Spectrum.Records.prime_13 node_114400_6300_1 node_8800_81900_1
theorem node_10400_69300_1 : Node 720719999 26847 Allowed 10400 69300 1 :=
  leaf (split_factor (a:=37) (b:=1873) (tiny (r:=37) (by decide) (by decide)) (tiny (r:=1873) (by decide) (by decide)))
theorem node_800_900900_1 : Node 720719999 26847 Allowed 800 900900 1 :=
  leaf (split_factor (a:=163) (b:=5527) (tiny (r:=163) (by decide) (by decide)) (tiny (r:=5527) (by decide) (by decide)))
theorem node_800_69300_13 : Node 720719999 26847 Allowed 800 69300 13 :=
  fork (r:=13) (m:=1) (a:=800) (b:=69300) Spectrum.Records.prime_13 node_10400_69300_1 node_800_900900_1
theorem node_800_6300_143 : Node 720719999 26847 Allowed 800 6300 143 :=
  fork (r:=11) (m:=13) (a:=800) (b:=6300) Spectrum.Records.prime_11 node_8800_6300_13 node_800_69300_13
theorem node_800_900_1001 : Node 720719999 26847 Allowed 800 900 1001 :=
  fork (r:=7) (m:=143) (a:=800) (b:=900) Spectrum.Records.prime_7 node_5600_900_143 node_800_6300_143
theorem node_800_180_5005 : Node 720719999 26847 Allowed 800 180 5005 :=
  fork (r:=5) (m:=1001) (a:=800) (b:=180) five_prime node_4000_180_1001 node_800_900_1001
theorem node_800_36_25025 : Node 720719999 26847 Allowed 800 36 25025 :=
  fork (r:=5) (m:=5005) (a:=800) (b:=36) five_prime node_4000_36_5005 node_800_180_5005
theorem node_160160_4500_1 : Node 720719999 26847 Allowed 160160 4500 1 :=
  prune (by decide) (by decide)
theorem node_12320_58500_1 : Node 720719999 26847 Allowed 12320 58500 1 :=
  leaf (split_factor (a:=19) (b:=3079) (tiny (r:=19) (by decide) (by decide)) (tiny (r:=3079) (by decide) (by decide)))
theorem node_12320_4500_13 : Node 720719999 26847 Allowed 12320 4500 13 :=
  fork (r:=13) (m:=1) (a:=12320) (b:=4500) Spectrum.Records.prime_13 node_160160_4500_1 node_12320_58500_1
theorem node_14560_49500_1 : Node 720719999 26847 Allowed 14560 49500 1 :=
  leaf (split_factor (a:=59) (b:=839) (tiny (r:=59) (by decide) (by decide)) (tiny (r:=839) (by decide) (by decide)))
theorem ord_2_19_18 : Order 2 19 18 := by
  have h0 := Residue.one 2 19
  have h1 : Residue 2 19 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 19 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 19 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 19 9 18 := h4.bit (t:=26) rfl
  have h18 : Residue 2 19 18 1 := h9.sq (t:=17) rfl
  have f2 : Tests 2 19 18 2 := Tests.leaf primeTwo.arith (t:=9) rfl
    (h9.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 19 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 19 6 7 := h3.sq (t:=3) rfl
  have f3 : Tests 2 19 18 3 := Tests.leaf primeThree.arith (t:=6) rfl
    (h6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h18 (f2.pair (f3.pair f3))

theorem prime_19 : Prime 19 := lucas (a:=2) (k:=18) (by decide) rfl ord_2_19_18

theorem ord_2_83_82 : Order 2 83 82 := by
  have h0 := Residue.one 2 83
  have h1 : Residue 2 83 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 83 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 83 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 83 10 28 := h5.sq (t:=12) rfl
  have h20 : Residue 2 83 20 37 := h10.sq (t:=9) rfl
  have h41 : Residue 2 83 41 82 := h20.bit (t:=32) rfl
  have h82 : Residue 2 83 82 1 := h41.sq (t:=81) rfl
  have f2 : Tests 2 83 82 2 := Tests.leaf primeTwo.arith (t:=41) rfl
    (h41.miss (by decide) (by decide) (by decide))
  have f41 : Tests 2 83 82 41 := Tests.leaf Spectrum.Records.prime_41.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h82 (f2.pair f41)

theorem prime_83 : Prime 83 := lucas (a:=2) (k:=82) (by decide) rfl ord_2_83_82

theorem ord_3_9463_9462 : Order 3 9463 9462 := by
  have h0 := Residue.one 3 9463
  have h1 : Residue 3 9463 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 9463 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 9463 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 9463 9 757 := h4.bit (t:=2) rfl
  have h18 : Residue 3 9463 18 5269 := h9.sq (t:=60) rfl
  have h36 : Residue 3 9463 36 7382 := h18.sq (t:=2933) rfl
  have h73 : Residue 3 9463 73 8447 := h36.bit (t:=17275) rfl
  have h147 : Residue 3 9463 147 2367 := h73.bit (t:=22620) rfl
  have h295 : Residue 3 9463 295 1779 := h147.bit (t:=1776) rfl
  have h591 : Residue 3 9463 591 3134 := h295.bit (t:=1003) rfl
  have h1182 : Residue 3 9463 1182 8825 := h591.sq (t:=1037) rfl
  have h2365 : Residue 3 9463 2365 405 := h1182.bit (t:=24690) rfl
  have h4731 : Residue 3 9463 4731 9462 := h2365.bit (t:=51) rfl
  have h9462 : Residue 3 9463 9462 1 := h4731.sq (t:=9461) rfl
  have f2 : Tests 3 9463 9462 2 := Tests.leaf primeTwo.arith (t:=4731) rfl
    (h4731.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 9463 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 9463 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 9463 12 1513 := h6.sq (t:=56) rfl
  have h24 : Residue 3 9463 24 8586 := h12.sq (t:=241) rfl
  have h49 : Residue 3 9463 49 7878 := h24.bit (t:=23370) rfl
  have h98 : Residue 3 9463 98 4530 := h49.sq (t:=6558) rfl
  have h197 : Residue 3 9463 197 5885 := h98.bit (t:=6505) rfl
  have h394 : Residue 3 9463 394 8108 := h197.sq (t:=3659) rfl
  have h788 : Residue 3 9463 788 203 := h394.sq (t:=6947) rfl
  have h1577 : Residue 3 9463 1577 608 := h788.bit (t:=13) rfl
  have h3154 : Residue 3 9463 3154 607 := h1577.sq (t:=39) rfl
  have f3 : Tests 3 9463 9462 3 := Tests.leaf primeThree.arith (t:=3154) rfl
    (h3154.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 9463 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 9463 15 2999 := h7.bit (t:=1516) rfl
  have h31 : Residue 3 9463 31 2990 := h15.bit (t:=2851) rfl
  have h62 : Residue 3 9463 62 7028 := h31.sq (t:=944) rfl
  have h124 : Residue 3 9463 124 5387 := h62.sq (t:=5219) rfl
  have h249 : Residue 3 9463 249 9170 := h124.bit (t:=9199) rfl
  have h498 : Residue 3 9463 498 682 := h249.sq (t:=8886) rfl
  have f19 : Tests 3 9463 9462 19 := Tests.leaf prime_19.arith (t:=498) rfl
    (h498.miss (by decide) (by decide) (by decide))
  have h14 : Residue 3 9463 14 4154 := h7.sq (t:=505) rfl
  have h28 : Residue 3 9463 28 4667 := h14.sq (t:=1823) rfl
  have h57 : Residue 3 9463 57 652 := h28.bit (t:=6905) rfl
  have h114 : Residue 3 9463 114 8732 := h57.sq (t:=44) rfl
  have f83 : Tests 3 9463 9462 83 := Tests.leaf prime_83.arith (t:=114) rfl
    (h114.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h9462 ((f2.pair f3).pair (f19.pair f83))

theorem prime_9463 : Prime 9463 := lucas (a:=3) (k:=9462) (by decide) rfl ord_3_9463_9462

theorem ord_2_37853_37852 : Order 2 37853 37852 := by
  have h0 := Residue.one 2 37853
  have h1 : Residue 2 37853 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 37853 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 37853 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 37853 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 37853 18 35026 := h9.sq (t:=6) rfl
  have h36 : Residue 2 37853 36 4946 := h18.sq (t:=32410) rfl
  have h73 : Residue 2 37853 73 19756 := h36.bit (t:=1292) rfl
  have h147 : Residue 2 37853 147 32359 := h73.bit (t:=20621) rfl
  have h295 : Residue 2 37853 295 30390 := h147.bit (t:=55324) rfl
  have h591 : Residue 2 37853 591 29212 := h295.bit (t:=48796) rfl
  have h1182 : Residue 2 37853 1182 20765 := h591.sq (t:=22543) rfl
  have h2365 : Residue 2 37853 2365 3404 := h1182.bit (t:=22782) rfl
  have h4731 : Residue 2 37853 4731 8396 := h2365.bit (t:=612) rfl
  have h9463 : Residue 2 37853 9463 21060 := h4731.bit (t:=3724) rfl
  have h18926 : Residue 2 37853 18926 37852 := h9463.sq (t:=11716) rfl
  have h37852 : Residue 2 37853 37852 1 := h18926.sq (t:=37851) rfl
  have f2 : Tests 2 37853 37852 2 := Tests.leaf primeTwo.arith (t:=18926) rfl
    (h18926.miss (by decide) (by decide) (by decide))
  have f9463 : Tests 2 37853 37852 9463 := Tests.leaf prime_9463.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h37852 (f2.pair (f2.pair f9463))

theorem prime_37853 : Prime 37853 := lucas (a:=2) (k:=37852) (by decide) rfl ord_2_37853_37852

theorem test_1120_37853 : Case 720719999 Allowed 37853 1120 17 := by
  exact lower_tail (by decide)

theorem node_1120_643500_1 : Node 720719999 26847 Allowed 1120 643500 1 :=
  leaf (split_factor (a:=37853) (b:=17) (major (b:=17) prime_37853 rfl test_1120_37853) (tiny (r:=17) (by decide) (by decide)))
theorem node_1120_49500_13 : Node 720719999 26847 Allowed 1120 49500 13 :=
  fork (r:=13) (m:=1) (a:=1120) (b:=49500) Spectrum.Records.prime_13 node_14560_49500_1 node_1120_643500_1
theorem node_1120_4500_143 : Node 720719999 26847 Allowed 1120 4500 143 :=
  fork (r:=11) (m:=13) (a:=1120) (b:=4500) Spectrum.Records.prime_11 node_12320_4500_13 node_1120_49500_13
theorem node_22880_31500_1 : Node 720719999 26847 Allowed 22880 31500 1 :=
  leaf (split_factor (a:=289) (b:=109) (tiny (r:=289) (by decide) (by decide)) (tiny (r:=109) (by decide) (by decide)))
theorem node_1760_409500_1 : Node 720719999 26847 Allowed 1760 409500 1 :=
  leaf (split_factor (a:=283) (b:=1447) (tiny (r:=283) (by decide) (by decide)) (tiny (r:=1447) (by decide) (by decide)))
theorem node_1760_31500_13 : Node 720719999 26847 Allowed 1760 31500 13 :=
  fork (r:=13) (m:=1) (a:=1760) (b:=31500) Spectrum.Records.prime_13 node_22880_31500_1 node_1760_409500_1
theorem ord_17_346501_346500 : Order 17 346501 346500 := by
  have h0 := Residue.one 17 346501
  have h1 : Residue 17 346501 1 17 := h0.bit (t:=0) rfl
  have h2 : Residue 17 346501 2 289 := h1.sq (t:=0) rfl
  have h5 : Residue 17 346501 5 33853 := h2.bit (t:=4) rfl
  have h10 : Residue 17 346501 10 146802 := h5.sq (t:=3307) rfl
  have h21 : Residue 17 346501 21 239144 := h10.bit (t:=1057324) rfl
  have h42 : Residue 17 346501 42 209187 := h21.sq (t:=165049) rfl
  have h84 : Residue 17 346501 84 282681 := h42.sq (t:=126288) rfl
  have h169 : Residue 17 346501 169 268972 := h84.bit (t:=3920465) rfl
  have h338 : Residue 17 346501 338 339495 := h169.sq (t:=208789) rfl
  have h676 : Residue 17 346501 676 227395 := h338.sq (t:=332630) rfl
  have h1353 : Residue 17 346501 1353 331509 := h676.bit (t:=2536916) rfl
  have h2707 : Residue 17 346501 2707 54561 := h1353.bit (t:=5391816) rfl
  have h5414 : Residue 17 346501 5414 112630 := h2707.sq (t:=8591) rfl
  have h10828 : Residue 17 346501 10828 115290 := h5414.sq (t:=36610) rfl
  have h21656 : Residue 17 346501 21656 5740 := h10828.sq (t:=38360) rfl
  have h43312 : Residue 17 346501 43312 30005 := h21656.sq (t:=95) rfl
  have h86625 : Residue 17 346501 86625 151255 := h43312.bit (t:=44170) rfl
  have h173250 : Residue 17 346501 173250 346500 := h86625.sq (t:=66025) rfl
  have h346500 : Residue 17 346501 346500 1 := h173250.sq (t:=346499) rfl
  have f2 : Tests 17 346501 346500 2 := Tests.leaf primeTwo.arith (t:=173250) rfl
    (h173250.miss (by decide) (by decide) (by decide))
  have h3 : Residue 17 346501 3 4913 := h1.bit (t:=0) rfl
  have h7 : Residue 17 346501 7 81489 := h3.bit (t:=1184) rfl
  have h14 : Residue 17 346501 14 111957 := h7.sq (t:=19164) rfl
  have h28 : Residue 17 346501 28 42675 := h14.sq (t:=36174) rfl
  have h56 : Residue 17 346501 56 292870 := h28.sq (t:=5255) rfl
  have h112 : Residue 17 346501 112 325861 := h56.sq (t:=247539) rfl
  have h225 : Residue 17 346501 225 292300 := h112.bit (t:=5209657) rfl
  have h451 : Residue 17 346501 451 187186 := h225.bit (t:=4191814) rfl
  have h902 : Residue 17 346501 902 70975 := h451.sq (t:=101121) rfl
  have h1804 : Residue 17 346501 1804 19087 := h902.sq (t:=14538) rfl
  have h3609 : Residue 17 346501 3609 318300 := h1804.bit (t:=17873) rfl
  have h7218 : Residue 17 346501 7218 76606 := h3609.sq (t:=292394) rfl
  have h14437 : Residue 17 346501 14437 272094 := h7218.bit (t:=287918) rfl
  have h28875 : Residue 17 346501 28875 147407 := h14437.bit (t:=3632305) rfl
  have h57750 : Residue 17 346501 57750 92440 := h28875.sq (t:=62709) rfl
  have h115500 : Residue 17 346501 115500 92439 := h57750.sq (t:=24661) rfl
  have f3 : Tests 17 346501 346500 3 := Tests.leaf primeThree.arith (t:=115500) rfl
    (h115500.miss (by decide) (by decide) (by decide))
  have h4 : Residue 17 346501 4 83521 := h2.sq (t:=0) rfl
  have h8 : Residue 17 346501 8 345810 := h4.sq (t:=20131) rfl
  have h16 : Residue 17 346501 16 130980 := h8.sq (t:=345120) rfl
  have h33 : Residue 17 346501 33 114106 := h16.bit (t:=841694) rfl
  have h67 : Residue 17 346501 67 287218 := h33.bit (t:=638794) rfl
  have h135 : Residue 17 346501 135 278087 := h67.bit (t:=4047321) rfl
  have h270 : Residue 17 346501 270 286389 := h135.sq (t:=223180) rfl
  have h541 : Residue 17 346501 541 302966 := h270.bit (t:=4023991) rfl
  have h1082 : Residue 17 346501 1082 282256 := h541.sq (t:=264900) rfl
  have h2165 : Residue 17 346501 2165 34426 := h1082.bit (t:=3908686) rfl
  have h4331 : Residue 17 346501 4331 240447 := h2165.bit (t:=58145) rfl
  have h8662 : Residue 17 346501 8662 28456 := h4331.sq (t:=166853) rfl
  have h17325 : Residue 17 346501 17325 201685 := h8662.bit (t:=39727) rfl
  have h34650 : Residue 17 346501 34650 47332 := h17325.sq (t:=117393) rfl
  have h69300 : Residue 17 346501 69300 189259 := h34650.sq (t:=6465) rfl
  have f5 : Tests 17 346501 346500 5 := Tests.leaf five_prime.arith (t:=69300) rfl
    (h69300.miss (by decide) (by decide) (by decide))
  have h6 : Residue 17 346501 6 229000 := h3.sq (t:=69) rfl
  have h12 : Residue 17 346501 12 152656 := h6.sq (t:=151344) rfl
  have h24 : Residue 17 346501 24 276082 := h12.sq (t:=67254) rfl
  have h48 : Residue 17 346501 48 59750 := h24.sq (t:=219974) rfl
  have h96 : Residue 17 346501 96 62697 := h48.sq (t:=10303) rfl
  have h193 : Residue 17 346501 193 44895 := h96.bit (t:=192858) rfl
  have h386 : Residue 17 346501 386 311209 := h193.sq (t:=5816) rfl
  have h773 : Residue 17 346501 773 292881 := h386.bit (t:=4751696) rfl
  have h1546 : Residue 17 346501 1546 185603 := h773.sq (t:=247558) rfl
  have h3093 : Residue 17 346501 3093 285746 := h1546.bit (t:=1690107) rfl
  have h6187 : Residue 17 346501 6187 291830 := h3093.bit (t:=4005942) rfl
  have h12375 : Residue 17 346501 12375 10455 := h6187.bit (t:=4178345) rfl
  have h24750 : Residue 17 346501 24750 159210 := h12375.sq (t:=315) rfl
  have h49500 : Residue 17 346501 49500 236447 := h24750.sq (t:=73153) rfl
  have f7 : Tests 17 346501 346500 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=49500) rfl
    (h49500.miss (by decide) (by decide) (by decide))
  have h15 : Residue 17 346501 15 170764 := h7.bit (t:=325793) rfl
  have h30 : Residue 17 346501 30 205540 := h15.sq (t:=84156) rfl
  have h61 : Residue 17 346501 61 94997 := h30.bit (t:=2072703) rfl
  have h123 : Residue 17 346501 123 259898 := h61.bit (t:=442755) rfl
  have h246 : Residue 17 346501 246 65464 := h123.sq (t:=194940) rfl
  have h492 : Residue 17 346501 492 10928 := h246.sq (t:=12368) rfl
  have h984 : Residue 17 346501 984 224840 := h492.sq (t:=344) rfl
  have h1968 : Residue 17 346501 1968 262205 := h984.sq (t:=145895) rfl
  have h3937 : Residue 17 346501 3937 300848 := h1968.bit (t:=3373077) rfl
  have h7875 : Residue 17 346501 7875 225699 := h3937.bit (t:=4440569) rfl
  have h15750 : Residue 17 346501 15750 233589 := h7875.sq (t:=147012) rfl
  have h31500 : Residue 17 346501 31500 308451 := h15750.sq (t:=157470) rfl
  have f11 : Tests 17 346501 346500 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=31500) rfl
    (h31500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h346500 (((f2.pair f2).pair (f3.pair f3)).pair ((f5.pair f5).pair (f5.pair (f7.pair f11))))

theorem prime_346501 : Prime 346501 := lucas (a:=17) (k:=346500) (by decide) rfl ord_17_346501_346500

theorem test_2080_346501 : Case 720719999 Allowed 346501 2080 1 := by
  have h0 := Residue.one 346501 2081
  have h1 : Residue 346501 2081 1 1055 := h0.bit (t:=166) rfl
  have h2 : Residue 346501 2081 2 1771 := h1.sq (t:=534) rfl
  have h4 : Residue 346501 2081 4 374 := h2.sq (t:=1507) rfl
  have h8 : Residue 346501 2081 8 449 := h4.sq (t:=67) rfl
  have h16 : Residue 346501 2081 16 1825 := h8.sq (t:=96) rfl
  have h32 : Residue 346501 2081 32 1025 := h16.sq (t:=1600) rfl
  have h65 : Residue 346501 2081 65 102 := h32.bit (t:=174936383) rfl
  have h130 : Residue 346501 2081 130 2080 := h65.sq (t:=4) rfl
  have h260 : Residue 346501 2081 260 1 := h130.sq (t:=2079) rfl
  have h520 : Residue 346501 2081 520 1 := h260.sq (t:=0) rfl
  have h1040 : Residue 346501 2081 1040 1 := h520.sq (t:=0) rfl
  exact early (i:=1040) (by decide) (by decide) h1040

theorem node_2080_346500_1 : Node 720719999 26847 Allowed 2080 346500 1 :=
  leaf (major (b:=1) prime_346501 rfl test_2080_346501)
theorem node_160_4504500_1 : Node 720719999 26847 Allowed 160 4504500 1 :=
  leaf (split_factor (a:=1501) (b:=3001) (tiny (r:=1501) (by decide) (by decide)) (tiny (r:=3001) (by decide) (by decide)))
theorem node_160_346500_13 : Node 720719999 26847 Allowed 160 346500 13 :=
  fork (r:=13) (m:=1) (a:=160) (b:=346500) Spectrum.Records.prime_13 node_2080_346500_1 node_160_4504500_1
theorem node_160_31500_143 : Node 720719999 26847 Allowed 160 31500 143 :=
  fork (r:=11) (m:=13) (a:=160) (b:=31500) Spectrum.Records.prime_11 node_1760_31500_13 node_160_346500_13
theorem node_160_4500_1001 : Node 720719999 26847 Allowed 160 4500 1001 :=
  fork (r:=7) (m:=143) (a:=160) (b:=4500) Spectrum.Records.prime_7 node_1120_4500_143 node_160_31500_143
theorem node_160_900_5005 : Node 720719999 26847 Allowed 160 900 5005 :=
  fork (r:=5) (m:=1001) (a:=160) (b:=900) five_prime node_800_900_1001 node_160_4500_1001
theorem node_160_180_25025 : Node 720719999 26847 Allowed 160 180 25025 :=
  fork (r:=5) (m:=5005) (a:=160) (b:=180) five_prime node_800_180_5005 node_160_900_5005
theorem node_160_36_125125 : Node 720719999 26847 Allowed 160 36 125125 :=
  fork (r:=5) (m:=25025) (a:=160) (b:=36) five_prime node_800_36_25025 node_160_180_25025
theorem node_32032_22500_1 : Node 720719999 26847 Allowed 32032 22500 1 :=
  prune (by decide) (by decide)
theorem node_2464_292500_1 : Node 720719999 26847 Allowed 2464 292500 1 :=
  leaf (split_factor (a:=11) (b:=26591) (tiny (r:=11) (by decide) (by decide)) (tiny (r:=26591) (by decide) (by decide)))
theorem node_2464_22500_13 : Node 720719999 26847 Allowed 2464 22500 13 :=
  fork (r:=13) (m:=1) (a:=2464) (b:=22500) Spectrum.Records.prime_13 node_32032_22500_1 node_2464_292500_1
theorem ord_2_247501_247500 : Order 2 247501 247500 := by
  have h0 := Residue.one 2 247501
  have h1 : Residue 2 247501 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 247501 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 247501 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 247501 15 32768 := h7.bit (t:=0) rfl
  have h30 : Residue 2 247501 30 82486 := h15.sq (t:=4338) rfl
  have h60 : Residue 2 247501 60 137706 := h30.sq (t:=27490) rfl
  have h120 : Residue 2 247501 120 158319 := h60.sq (t:=76617) rfl
  have h241 : Residue 2 247501 241 216479 := h120.bit (t:=202543) rfl
  have h483 : Residue 2 247501 483 161192 := h241.bit (t:=378690) rfl
  have h966 : Residue 2 247501 966 205884 := h483.sq (t:=104980) rfl
  have h1933 : Residue 2 247501 1933 172883 := h966.bit (t:=342529) rfl
  have h3867 : Residue 2 247501 3867 126856 := h1933.bit (t:=241522) rfl
  have h7734 : Residue 2 247501 7734 177217 := h3867.sq (t:=65019) rfl
  have h15468 : Residue 2 247501 15468 215698 := h7734.sq (t:=126891) rfl
  have h30937 : Residue 2 247501 30937 35945 := h15468.bit (t:=375963) rfl
  have h61875 : Residue 2 247501 61875 175610 := h30937.bit (t:=10440) rfl
  have h123750 : Residue 2 247501 123750 247500 := h61875.sq (t:=124600) rfl
  have h247500 : Residue 2 247501 247500 1 := h123750.sq (t:=247499) rfl
  have f2 : Tests 2 247501 247500 2 := Tests.leaf primeTwo.arith (t:=123750) rfl
    (h123750.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 247501 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 247501 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 247501 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 247501 20 58572 := h10.sq (t:=4) rfl
  have h40 : Residue 2 247501 40 67823 := h20.sq (t:=13861) rfl
  have h80 : Residue 2 247501 80 153244 := h40.sq (t:=18585) rfl
  have h161 : Residue 2 247501 161 172306 := h80.bit (t:=189766) rfl
  have h322 : Residue 2 247501 322 127680 := h161.sq (t:=119956) rfl
  have h644 : Residue 2 247501 644 34033 := h322.sq (t:=65867) rfl
  have h1289 : Residue 2 247501 1289 128319 := h644.bit (t:=9359) rfl
  have h2578 : Residue 2 247501 2578 19233 := h1289.sq (t:=66528) rfl
  have h5156 : Residue 2 247501 5156 141795 := h2578.sq (t:=1494) rfl
  have h10312 : Residue 2 247501 10312 78290 := h5156.sq (t:=81235) rfl
  have h20625 : Residue 2 247501 20625 171171 := h10312.bit (t:=49529) rfl
  have h41250 : Residue 2 247501 41250 95360 := h20625.sq (t:=118381) rfl
  have h82500 : Residue 2 247501 82500 95359 := h41250.sq (t:=36741) rfl
  have f3 : Tests 2 247501 247500 3 := Tests.leaf primeThree.arith (t:=82500) rfl
    (h82500.miss (by decide) (by decide) (by decide))
  have h6 : Residue 2 247501 6 64 := h3.sq (t:=0) rfl
  have h12 : Residue 2 247501 12 4096 := h6.sq (t:=0) rfl
  have h24 : Residue 2 247501 24 194649 := h12.sq (t:=67) rfl
  have h48 : Residue 2 247501 48 37618 := h24.sq (t:=153083) rfl
  have h96 : Residue 2 247501 96 150707 := h48.sq (t:=5717) rfl
  have h193 : Residue 2 247501 193 103663 := h96.bit (t:=183535) rfl
  have h386 : Residue 2 247501 386 19151 := h193.sq (t:=43418) rfl
  have h773 : Residue 2 247501 773 176139 := h386.bit (t:=2963) rfl
  have h1546 : Residue 2 247501 1546 201969 := h773.sq (t:=125352) rfl
  have h3093 : Residue 2 247501 3093 189296 := h1546.bit (t:=329626) rfl
  have h6187 : Residue 2 247501 6187 56674 := h3093.bit (t:=289558) rfl
  have h12375 : Residue 2 247501 12375 243598 := h6187.bit (t:=25954) rfl
  have h24750 : Residue 2 247501 24750 135848 := h12375.sq (t:=239756) rfl
  have h49500 : Residue 2 247501 49500 14540 := h24750.sq (t:=74564) rfl
  have f5 : Tests 2 247501 247500 5 := Tests.leaf five_prime.arith (t:=49500) rfl
    (h49500.miss (by decide) (by decide) (by decide))
  have h21 : Residue 2 247501 21 117144 := h10.bit (t:=8) rfl
  have h43 : Residue 2 247501 43 47582 := h21.bit (t:=110890) rfl
  have h87 : Residue 2 247501 87 62653 := h43.bit (t:=18295) rfl
  have h175 : Residue 2 247501 175 65098 := h87.bit (t:=31720) rfl
  have h351 : Residue 2 247501 351 74964 := h175.bit (t:=34244) rfl
  have h703 : Residue 2 247501 703 182182 := h351.bit (t:=45410) rfl
  have h1406 : Residue 2 247501 1406 149523 := h703.sq (t:=134101) rfl
  have h2812 : Residue 2 247501 2812 114698 := h1406.sq (t:=90331) rfl
  have h5625 : Residue 2 247501 5625 173601 := h2812.bit (t:=106307) rfl
  have h11250 : Residue 2 247501 11250 100435 := h5625.sq (t:=121766) rfl
  have h22500 : Residue 2 247501 22500 38469 := h11250.sq (t:=40756) rfl
  have f11 : Tests 2 247501 247500 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=22500) rfl
    (h22500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h247500 (((f2.pair f2).pair (f3.pair f3)).pair ((f5.pair f5).pair (f5.pair (f5.pair f11))))

theorem prime_247501 : Prime 247501 := lucas (a:=2) (k:=247500) (by decide) rfl ord_2_247501_247500

theorem test_2912_247501 : Case 720719999 Allowed 247501 2912 1 := by
  exact composite_q (nonprime (a:=3) (b:=971) (by decide) (by decide) rfl)

theorem node_2912_247500_1 : Node 720719999 26847 Allowed 2912 247500 1 :=
  leaf (major (b:=1) prime_247501 rfl test_2912_247501)
theorem node_224_3217500_1 : Node 720719999 26847 Allowed 224 3217500 1 :=
  leaf (split_factor (a:=2933) (b:=1097) (tiny (r:=2933) (by decide) (by decide)) (tiny (r:=1097) (by decide) (by decide)))
theorem node_224_247500_13 : Node 720719999 26847 Allowed 224 247500 13 :=
  fork (r:=13) (m:=1) (a:=224) (b:=247500) Spectrum.Records.prime_13 node_2912_247500_1 node_224_3217500_1
theorem node_224_22500_143 : Node 720719999 26847 Allowed 224 22500 143 :=
  fork (r:=11) (m:=13) (a:=224) (b:=22500) Spectrum.Records.prime_11 node_2464_22500_13 node_224_247500_13
theorem node_4576_157500_1 : Node 720719999 26847 Allowed 4576 157500 1 :=
  leaf (split_factor (a:=239) (b:=659) (tiny (r:=239) (by decide) (by decide)) (tiny (r:=659) (by decide) (by decide)))
theorem ord_6_2047501_2047500 : Order 6 2047501 2047500 := by
  have h0 := Residue.one 6 2047501
  have h1 : Residue 6 2047501 1 6 := h0.bit (t:=0) rfl
  have h3 : Residue 6 2047501 3 216 := h1.bit (t:=0) rfl
  have h7 : Residue 6 2047501 7 279936 := h3.bit (t:=0) rfl
  have h15 : Residue 6 2047501 15 949938 := h7.bit (t:=229638) rfl
  have h31 : Residue 6 2047501 31 333722 := h15.bit (t:=2644342) rfl
  have h62 : Residue 6 2047501 62 651391 := h31.sq (t:=54393) rfl
  have h124 : Residue 6 2047501 124 460148 := h62.sq (t:=207233) rfl
  have h249 : Residue 6 2047501 249 50952 := h124.bit (t:=620472) rfl
  have h499 : Residue 6 2047501 499 1297717 := h249.bit (t:=7607) rfl
  have h999 : Residue 6 2047501 999 1085035 := h499.bit (t:=4934999) rfl
  have h1999 : Residue 6 2047501 1999 967386 := h999.bit (t:=3449964) rfl
  have h3999 : Residue 6 2047501 3999 530602 := h1999.bit (t:=2742374) rfl
  have h7998 : Residue 6 2047501 7998 952401 := h3999.sq (t:=137503) rfl
  have h15996 : Residue 6 2047501 15996 151789 := h7998.sq (t:=443012) rfl
  have h31992 : Residue 6 2047501 31992 1419269 := h15996.sq (t:=11252) rfl
  have h63984 : Residue 6 2047501 63984 1200565 := h31992.sq (t:=983796) rfl
  have h127968 : Residue 6 2047501 127968 1610267 := h63984.sq (t:=703958) rfl
  have h255937 : Residue 6 2047501 255937 651821 := h127968.bit (t:=7598413) rfl
  have h511875 : Residue 6 2047501 511875 1003705 := h255937.bit (t:=1245041) rfl
  have h1023750 : Residue 6 2047501 1023750 2047500 := h511875.sq (t:=492025) rfl
  have h2047500 : Residue 6 2047501 2047500 1 := h1023750.sq (t:=2047499) rfl
  have f2 : Tests 6 2047501 2047500 2 := Tests.leaf primeTwo.arith (t:=1023750) rfl
    (h1023750.miss (by decide) (by decide) (by decide))
  have h2 : Residue 6 2047501 2 36 := h1.sq (t:=0) rfl
  have h5 : Residue 6 2047501 5 7776 := h2.bit (t:=0) rfl
  have h10 : Residue 6 2047501 10 1088647 := h5.sq (t:=29) rfl
  have h20 : Residue 6 2047501 20 1381781 := h10.sq (t:=578828) rfl
  have h41 : Residue 6 2047501 41 971696 := h20.bit (t:=5595070) rfl
  have h83 : Residue 6 2047501 83 1891632 := h41.bit (t:=2766864) rfl
  have h166 : Residue 6 2047501 166 1545796 := h83.sq (t:=1747628) rfl
  have h333 : Residue 6 2047501 333 467045 := h166.bit (t:=7002151) rfl
  have h666 : Residue 6 2047501 666 512990 := h333.sq (t:=106535) rfl
  have h1333 : Residue 6 2047501 1333 1569440 := h666.bit (t:=771160) rfl
  have h2666 : Residue 6 2047501 2666 258101 := h1333.sq (t:=1202999) rfl
  have h5332 : Residue 6 2047501 5332 681166 := h2666.sq (t:=32535) rfl
  have h10664 : Residue 6 2047501 10664 870445 := h5332.sq (t:=226611) rfl
  have h21328 : Residue 6 2047501 21328 847977 := h10664.sq (t:=370048) rfl
  have h42656 : Residue 6 2047501 42656 1068838 := h21328.sq (t:=351191) rfl
  have h85312 : Residue 6 2047501 85312 1249789 := h42656.sq (t:=557955) rfl
  have h170625 : Residue 6 2047501 170625 1404920 := h85312.bit (t:=4577206) rfl
  have h341250 : Residue 6 2047501 341250 1052396 := h170625.sq (t:=964004) rfl
  have h682500 : Residue 6 2047501 682500 1052395 := h341250.sq (t:=540921) rfl
  have f3 : Tests 6 2047501 2047500 3 := Tests.leaf primeThree.arith (t:=682500) rfl
    (h682500.miss (by decide) (by decide) (by decide))
  have h6 : Residue 6 2047501 6 46656 := h3.sq (t:=0) rfl
  have h12 : Residue 6 2047501 12 288773 := h6.sq (t:=1063) rfl
  have h24 : Residue 6 2047501 24 1272302 := h12.sq (t:=40727) rfl
  have h49 : Residue 6 2047501 49 816630 := h24.bit (t:=4743594) rfl
  have h99 : Residue 6 2047501 99 1034661 := h49.bit (t:=1954239) rfl
  have h199 : Residue 6 2047501 199 679963 := h99.bit (t:=3137063) rfl
  have h399 : Residue 6 2047501 399 408344 := h199.bit (t:=1354870) rfl
  have h799 : Residue 6 2047501 799 567887 := h399.bit (t:=488629) rfl
  have h1599 : Residue 6 2047501 1599 1476073 := h799.bit (t:=945041) rfl
  have h3199 : Residue 6 2047501 3199 1805741 := h1599.bit (t:=6384733) rfl
  have h6398 : Residue 6 2047501 6398 1981555 := h3199.sq (t:=1592526) rfl
  have h12796 : Residue 6 2047501 12796 2030293 := h6398.sq (t:=1917732) rfl
  have h25593 : Residue 6 2047501 25593 1508217 := h12796.bit (t:=12079377) rfl
  have h51187 : Residue 6 2047501 51187 1143696 := h25593.bit (t:=6665838) rfl
  have h102375 : Residue 6 2047501 102375 1966913 := h51187.bit (t:=3833083) rfl
  have h204750 : Residue 6 2047501 204750 1800073 := h102375.sq (t:=1889496) rfl
  have h409500 : Residue 6 2047501 409500 335284 := h204750.sq (t:=1582545) rfl
  have f5 : Tests 6 2047501 2047500 5 := Tests.leaf five_prime.arith (t:=409500) rfl
    (h409500.miss (by decide) (by decide) (by decide))
  have h4 : Residue 6 2047501 4 1296 := h2.sq (t:=0) rfl
  have h8 : Residue 6 2047501 8 1679616 := h4.sq (t:=0) rfl
  have h17 : Residue 6 2047501 17 1437752 := h8.bit (t:=8266984) rfl
  have h35 : Residue 6 2047501 35 481001 := h17.bit (t:=6057523) rfl
  have h71 : Residue 6 2047501 71 901523 := h35.bit (t:=677983) rfl
  have h142 : Residue 6 2047501 142 482585 := h71.sq (t:=396944) rfl
  have h285 : Residue 6 2047501 285 350894 := h142.bit (t:=682456) rfl
  have h571 : Residue 6 2047501 571 759606 := h285.bit (t:=360810) rfl
  have h1142 : Residue 6 2047501 1142 1160929 := h571.sq (t:=281807) rfl
  have h2285 : Residue 6 2047501 2285 1273780 := h1142.bit (t:=3949466) rfl
  have h4570 : Residue 6 2047501 4570 1985964 := h2285.sq (t:=792436) rfl
  have h9140 : Residue 6 2047501 9140 973020 := h4570.sq (t:=1926276) rfl
  have h18281 : Residue 6 2047501 18281 272990 := h9140.bit (t:=2774410) rfl
  have h36562 : Residue 6 2047501 36562 646203 := h18281.sq (t:=36397) rfl
  have h73125 : Residue 6 2047501 73125 259582 := h36562.bit (t:=1223672) rfl
  have h146250 : Residue 6 2047501 146250 1604315 := h73125.sq (t:=32909) rfl
  have h292500 : Residue 6 2047501 292500 1154668 := h146250.sq (t:=1257057) rfl
  have f7 : Tests 6 2047501 2047500 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=292500) rfl
    (h292500.miss (by decide) (by decide) (by decide))
  have h9 : Residue 6 2047501 9 1887692 := h4.bit (t:=4) rfl
  have h19 : Residue 6 2047501 19 571547 := h9.bit (t:=10442137) rfl
  have h38 : Residue 6 2047501 38 1521166 := h19.sq (t:=159543) rfl
  have h76 : Residue 6 2047501 76 1646925 := h38.sq (t:=1130131) rfl
  have h153 : Residue 6 2047501 153 1107941 := h76.bit (t:=7948309) rfl
  have h307 : Residue 6 2047501 307 622221 := h153.bit (t:=3597165) rfl
  have h615 : Residue 6 2047501 615 480015 := h307.bit (t:=1134531) rfl
  have h1230 : Residue 6 2047501 1230 922691 := h615.sq (t:=112534) rfl
  have h2460 : Residue 6 2047501 2460 1623178 := h1230.sq (t:=415803) rfl
  have h4921 : Residue 6 2047501 4921 1667356 := h2460.bit (t:=7720748) rfl
  have h9843 : Residue 6 2047501 9843 1982678 := h4921.bit (t:=8146738) rfl
  have h19687 : Residue 6 2047501 19687 1248161 := h9843.bit (t:=11519443) rfl
  have h39375 : Residue 6 2047501 39375 1498737 := h19687.bit (t:=4565289) rfl
  have h78750 : Residue 6 2047501 78750 1623119 := h39375.sq (t:=1097050) rfl
  have h157500 : Residue 6 2047501 157500 1893964 := h78750.sq (t:=1286697) rfl
  have f13 : Tests 6 2047501 2047500 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=157500) rfl
    (h157500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h2047500 (((f2.pair f2).pair (f3.pair (f3.pair f5))).pair ((f5.pair f5).pair (f5.pair (f7.pair f13))))

theorem prime_2047501 : Prime 2047501 := lucas (a:=6) (k:=2047500) (by decide) rfl ord_6_2047501_2047500

theorem test_352_2047501 : Case 720719999 Allowed 2047501 352 1 := by
  have h0 := Residue.one 2047501 353
  have h1 : Residue 2047501 353 1 101 := h0.bit (t:=5800) rfl
  have h2 : Residue 2047501 353 2 317 := h1.sq (t:=28) rfl
  have h4 : Residue 2047501 353 4 237 := h2.sq (t:=284) rfl
  have h8 : Residue 2047501 353 8 42 := h4.sq (t:=159) rfl
  have h16 : Residue 2047501 353 16 352 := h8.sq (t:=4) rfl
  have h32 : Residue 2047501 353 32 1 := h16.sq (t:=351) rfl
  exact early (i:=32) (by decide) (by decide) h32

theorem node_352_2047500_1 : Node 720719999 26847 Allowed 352 2047500 1 :=
  leaf (major (b:=1) prime_2047501 rfl test_352_2047501)
theorem node_352_157500_13 : Node 720719999 26847 Allowed 352 157500 13 :=
  fork (r:=13) (m:=1) (a:=352) (b:=157500) Spectrum.Records.prime_13 node_4576_157500_1 node_352_2047500_1
theorem ord_10_1732501_1732500 : Order 10 1732501 1732500 := by
  have h0 := Residue.one 10 1732501
  have h1 : Residue 10 1732501 1 10 := h0.bit (t:=0) rfl
  have h3 : Residue 10 1732501 3 1000 := h1.bit (t:=0) rfl
  have h6 : Residue 10 1732501 6 1000000 := h3.sq (t:=0) rfl
  have h13 : Residue 10 1732501 13 762998 := h6.bit (t:=5772002) rfl
  have h26 : Residue 10 1732501 26 566978 := h13.sq (t:=336026) rfl
  have h52 : Residue 10 1732501 52 224435 := h26.sq (t:=185549) rfl
  have h105 : Residue 10 1732501 105 1619009 := h52.bit (t:=290741) rfl
  have h211 : Residue 10 1732501 211 1553795 := h105.bit (t:=15129515) rfl
  have h422 : Residue 10 1732501 422 643503 := h211.sq (t:=1393522) rfl
  have h845 : Residue 10 1732501 845 1322427 := h422.bit (t:=2390163) rfl
  have h1691 : Residue 10 1732501 1691 1536637 := h845.bit (t:=10094153) rfl
  have h3383 : Residue 10 1732501 3383 1101031 := h1691.bit (t:=13629159) rfl
  have h6767 : Residue 10 1732501 6767 249889 := h3383.bit (t:=6997221) rfl
  have h13535 : Residue 10 1732501 13535 1520281 := h6767.bit (t:=360429) rfl
  have h27070 : Residue 10 1732501 27070 964905 := h13535.sq (t:=1334056) rfl
  have h54140 : Residue 10 1732501 54140 819128 := h27070.sq (t:=537397) rfl
  have h108281 : Residue 10 1732501 108281 700996 := h54140.bit (t:=3872844) rfl
  have h216562 : Residue 10 1732501 216562 935883 := h108281.sq (t:=283633) rfl
  have h433125 : Residue 10 1732501 433125 211326 := h216562.bit (t:=5055564) rfl
  have h866250 : Residue 10 1732501 866250 1732500 := h433125.sq (t:=25776) rfl
  have h1732500 : Residue 10 1732501 1732500 1 := h866250.sq (t:=1732499) rfl
  have f2 : Tests 10 1732501 1732500 2 := Tests.leaf primeTwo.arith (t:=866250) rfl
    (h866250.miss (by decide) (by decide) (by decide))
  have h2 : Residue 10 1732501 2 100 := h1.sq (t:=0) rfl
  have h4 : Residue 10 1732501 4 10000 := h2.sq (t:=0) rfl
  have h8 : Residue 10 1732501 8 1247443 := h4.sq (t:=57) rfl
  have h17 : Residue 10 1732501 17 45596 := h8.bit (t:=8981894) rfl
  have h35 : Residue 10 1732501 35 1672661 := h17.bit (t:=11999) rfl
  have h70 : Residue 10 1732501 70 1478534 := h35.sq (t:=1614887) rfl
  have h140 : Residue 10 1732501 140 1689861 := h70.sq (t:=1261795) rfl
  have h281 : Residue 10 1732501 281 830506 := h140.bit (t:=16482704) rfl
  have h563 : Residue 10 1732501 563 364178 := h281.bit (t:=3981182) rfl
  have h1127 : Residue 10 1732501 1127 653825 := h563.bit (t:=765515) rfl
  have h2255 : Residue 10 1732501 2255 1318794 := h1127.bit (t:=2467456) rfl
  have h4511 : Residue 10 1732501 4511 545592 := h2255.bit (t:=10038768) rfl
  have h9023 : Residue 10 1732501 9023 1048985 := h4511.bit (t:=1718155) rfl
  have h18046 : Residue 10 1732501 18046 972592 := h9023.sq (t:=635133) rfl
  have h36093 : Residue 10 1732501 36093 474700 := h18046.bit (t:=5459940) rfl
  have h72187 : Residue 10 1732501 72187 951837 := h36093.bit (t:=1300663) rfl
  have h144375 : Residue 10 1732501 144375 1213793 := h72187.bit (t:=5229397) rfl
  have h288750 : Residue 10 1732501 288750 583964 := h144375.sq (t:=850385) rfl
  have h577500 : Residue 10 1732501 577500 583963 := h288750.sq (t:=196833) rfl
  have f3 : Tests 10 1732501 1732500 3 := Tests.leaf primeThree.arith (t:=577500) rfl
    (h577500.miss (by decide) (by decide) (by decide))
  have h5 : Residue 10 1732501 5 100000 := h2.bit (t:=0) rfl
  have h10 : Residue 10 1732501 10 4228 := h5.sq (t:=5772) rfl
  have h21 : Residue 10 1732501 21 312237 := h10.bit (t:=103) rfl
  have h42 : Residue 10 1732501 42 647897 := h21.sq (t:=56272) rfl
  have h84 : Residue 10 1732501 84 1122818 := h42.sq (t:=242291) rfl
  have h169 : Residue 10 1732501 169 734360 := h84.bit (t:=7276880) rfl
  have h338 : Residue 10 1732501 338 360825 := h169.sq (t:=311275) rfl
  have h676 : Residue 10 1732501 676 695477 := h338.sq (t:=75148) rfl
  have h1353 : Residue 10 1732501 1353 1390941 := h676.bit (t:=2791849) rfl
  have h2707 : Residue 10 1732501 2707 812620 := h1353.bit (t:=11167190) rfl
  have h5414 : Residue 10 1732501 5414 1578246 := h2707.sq (t:=381154) rfl
  have h10828 : Residue 10 1732501 10828 436291 := h5414.sq (t:=1437725) rfl
  have h21656 : Residue 10 1732501 21656 1684312 := h10828.sq (t:=109869) rfl
  have h43312 : Residue 10 1732501 43312 628381 := h21656.sq (t:=1637463) rfl
  have h86625 : Residue 10 1732501 86625 622462 := h43312.bit (t:=2279148) rfl
  have h173250 : Residue 10 1732501 173250 685303 := h86625.sq (t:=223641) rfl
  have h346500 : Residue 10 1732501 346500 760733 := h173250.sq (t:=271076) rfl
  have f5 : Tests 10 1732501 1732500 5 := Tests.leaf five_prime.arith (t:=346500) rfl
    (h346500.miss (by decide) (by decide) (by decide))
  have h7 : Residue 10 1732501 7 1337495 := h3.bit (t:=5) rfl
  have h15 : Residue 10 1732501 15 69756 := h7.bit (t:=10325494) rfl
  have h30 : Residue 10 1732501 30 1036728 := h15.sq (t:=2808) rfl
  have h60 : Residue 10 1732501 60 1173107 := h30.sq (t:=620377) rfl
  have h120 : Residue 10 1732501 120 781618 := h60.sq (t:=794331) rfl
  have h241 : Residue 10 1732501 241 677970 := h120.bit (t:=3526270) rfl
  have h483 : Residue 10 1732501 483 640938 := h241.bit (t:=2653062) rfl
  have h966 : Residue 10 1732501 966 1277730 := h483.sq (t:=237114) rfl
  have h1933 : Residue 10 1732501 1933 485664 := h966.bit (t:=9423336) rfl
  have h3867 : Residue 10 1732501 3867 780021 := h1933.bit (t:=1361439) rfl
  have h7734 : Residue 10 1732501 7734 931754 := h3867.sq (t:=351187) rfl
  have h15468 : Residue 10 1732501 15468 602911 := h7734.sq (t:=501105) rfl
  have h30937 : Residue 10 1732501 30937 951078 := h15468.bit (t:=2098132) rfl
  have h61875 : Residue 10 1732501 61875 217279 := h30937.bit (t:=5221061) rfl
  have h123750 : Residue 10 1732501 123750 1244092 := h61875.sq (t:=27249) rfl
  have h247500 : Residue 10 1732501 247500 486094 := h123750.sq (t:=893370) rfl
  have f7 : Tests 10 1732501 1732500 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=247500) rfl
    (h247500.miss (by decide) (by decide) (by decide))
  have h9 : Residue 10 1732501 9 346923 := h4.bit (t:=577) rfl
  have h19 : Residue 10 1732501 19 1094598 := h9.bit (t:=694692) rfl
  have h38 : Residue 10 1732501 38 797535 := h19.sq (t:=691569) rfl
  have h76 : Residue 10 1732501 76 321590 := h38.sq (t:=367135) rfl
  have h153 : Residue 10 1732501 153 401559 := h76.bit (t:=596941) rfl
  have h307 : Residue 10 1732501 307 451577 := h153.bit (t:=930733) rfl
  have h615 : Residue 10 1732501 615 89753 := h307.bit (t:=1177037) rfl
  have h1230 : Residue 10 1732501 1230 1203860 := h615.sq (t:=4649) rfl
  have h2460 : Residue 10 1732501 2460 233076 := h1230.sq (t:=836524) rfl
  have h4921 : Residue 10 1732501 4921 1204200 := h2460.bit (t:=313560) rfl
  have h9843 : Residue 10 1732501 9843 202533 := h4921.bit (t:=8369967) rfl
  have h19687 : Residue 10 1732501 19687 561625 := h9843.bit (t:=236765) rfl
  have h39375 : Residue 10 1732501 39375 435630 := h19687.bit (t:=1820620) rfl
  have h78750 : Residue 10 1732501 78750 534863 := h39375.sq (t:=109537) rfl
  have h157500 : Residue 10 1732501 157500 933645 := h78750.sq (t:=165124) rfl
  have f11 : Tests 10 1732501 1732500 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=157500) rfl
    (h157500.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1732500 (((f2.pair f2).pair (f3.pair (f3.pair f5))).pair ((f5.pair f5).pair (f5.pair (f7.pair f11))))

theorem prime_1732501 : Prime 1732501 := lucas (a:=10) (k:=1732500) (by decide) rfl ord_10_1732501_1732500

theorem test_416_1732501 : Case 720719999 Allowed 1732501 416 1 := by
  exact composite_q (nonprime (a:=3) (b:=139) (by decide) (by decide) rfl)

theorem node_416_1732500_1 : Node 720719999 26847 Allowed 416 1732500 1 :=
  leaf (major (b:=1) prime_1732501 rfl test_416_1732501)
theorem node_32_22522500_1 : Node 720719999 26847 Allowed 32 22522500 1 :=
  leaf (split_factor (a:=16099) (b:=1399) (tiny (r:=16099) (by decide) (by decide)) (tiny (r:=1399) (by decide) (by decide)))
theorem node_32_1732500_13 : Node 720719999 26847 Allowed 32 1732500 13 :=
  fork (r:=13) (m:=1) (a:=32) (b:=1732500) Spectrum.Records.prime_13 node_416_1732500_1 node_32_22522500_1
theorem node_32_157500_143 : Node 720719999 26847 Allowed 32 157500 143 :=
  fork (r:=11) (m:=13) (a:=32) (b:=157500) Spectrum.Records.prime_11 node_352_157500_13 node_32_1732500_13
theorem node_32_22500_1001 : Node 720719999 26847 Allowed 32 22500 1001 :=
  fork (r:=7) (m:=143) (a:=32) (b:=22500) Spectrum.Records.prime_7 node_224_22500_143 node_32_157500_143
theorem node_32_4500_5005 : Node 720719999 26847 Allowed 32 4500 5005 :=
  fork (r:=5) (m:=1001) (a:=32) (b:=4500) five_prime node_160_4500_1001 node_32_22500_1001
theorem node_32_900_25025 : Node 720719999 26847 Allowed 32 900 25025 :=
  fork (r:=5) (m:=5005) (a:=32) (b:=900) five_prime node_160_900_5005 node_32_4500_5005
theorem node_32_180_125125 : Node 720719999 26847 Allowed 32 180 125125 :=
  fork (r:=5) (m:=25025) (a:=32) (b:=180) five_prime node_160_180_25025 node_32_900_25025
theorem node_32_36_625625 : Node 720719999 26847 Allowed 32 36 625625 :=
  fork (r:=5) (m:=125125) (a:=32) (b:=36) five_prime node_160_36_125125 node_32_180_125125
theorem node_32_12_1876875 : Node 720719999 26847 Allowed 32 12 1876875 :=
  fork (r:=3) (m:=625625) (a:=32) (b:=12) primeThree node_96_12_625625 node_32_36_625625
theorem node_32_4_5630625 : Node 720719999 26847 Allowed 32 4 5630625 :=
  fork (r:=3) (m:=1876875) (a:=32) (b:=4) primeThree node_96_4_1876875 node_32_12_1876875
theorem node_32_2_11261250 : Node 720719999 26847 Allowed 32 2 11261250 :=
  fork (r:=2) (m:=5630625) (a:=32) (b:=2) primeTwo node_64_2_5630625 node_32_4_5630625
theorem node_32_1_22522500 : Node 720719999 26847 Allowed 32 1 22522500 :=
  fork (r:=2) (m:=11261250) (a:=32) (b:=1) primeTwo node_64_1_11261250 node_32_2_11261250
theorem node_90000_8_1001 : Node 720719999 26847 Allowed 90000 8 1001 :=
  prune (by decide) (by decide)
theorem node_126000_40_143 : Node 720719999 26847 Allowed 126000 40 143 :=
  prune (by decide) (by decide)
theorem node_198000_280_13 : Node 720719999 26847 Allowed 198000 280 13 :=
  prune (by decide) (by decide)
theorem node_234000_3080_1 : Node 720719999 26847 Allowed 234000 3080 1 :=
  prune (by decide) (by decide)
theorem node_18000_40040_1 : Node 720719999 26847 Allowed 18000 40040 1 :=
  leaf (split_factor (a:=27) (b:=1483) (tiny (r:=27) (by decide) (by decide)) (tiny (r:=1483) (by decide) (by decide)))
theorem node_18000_3080_13 : Node 720719999 26847 Allowed 18000 3080 13 :=
  fork (r:=13) (m:=1) (a:=18000) (b:=3080) Spectrum.Records.prime_13 node_234000_3080_1 node_18000_40040_1
theorem node_18000_280_143 : Node 720719999 26847 Allowed 18000 280 143 :=
  fork (r:=11) (m:=13) (a:=18000) (b:=280) Spectrum.Records.prime_11 node_198000_280_13 node_18000_3080_13
theorem node_18000_40_1001 : Node 720719999 26847 Allowed 18000 40 1001 :=
  fork (r:=7) (m:=143) (a:=18000) (b:=40) Spectrum.Records.prime_7 node_126000_40_143 node_18000_280_143
theorem node_18000_8_5005 : Node 720719999 26847 Allowed 18000 8 5005 :=
  fork (r:=5) (m:=1001) (a:=18000) (b:=8) five_prime node_90000_8_1001 node_18000_40_1001
theorem node_277200_200_13 : Node 720719999 26847 Allowed 277200 200 13 :=
  prune (by decide) (by decide)
theorem node_327600_2200_1 : Node 720719999 26847 Allowed 327600 2200 1 :=
  prune (by decide) (by decide)
theorem node_25200_28600_1 : Node 720719999 26847 Allowed 25200 28600 1 :=
  leaf (split_factor (a:=37) (b:=773) (tiny (r:=37) (by decide) (by decide)) (tiny (r:=773) (by decide) (by decide)))
theorem node_25200_2200_13 : Node 720719999 26847 Allowed 25200 2200 13 :=
  fork (r:=13) (m:=1) (a:=25200) (b:=2200) Spectrum.Records.prime_13 node_327600_2200_1 node_25200_28600_1
theorem node_25200_200_143 : Node 720719999 26847 Allowed 25200 200 143 :=
  fork (r:=11) (m:=13) (a:=25200) (b:=200) Spectrum.Records.prime_11 node_277200_200_13 node_25200_2200_13
theorem node_39600_1400_13 : Node 720719999 26847 Allowed 39600 1400 13 :=
  prune (by decide) (by decide)
theorem node_46800_15400_1 : Node 720719999 26847 Allowed 46800 15400 1 :=
  prune (by decide) (by decide)
theorem ord_3_200201_200200 : Order 3 200201 200200 := by
  have h0 := Residue.one 3 200201
  have h1 : Residue 3 200201 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 200201 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 200201 6 729 := h3.sq (t:=0) rfl
  have h12 : Residue 3 200201 12 131039 := h6.sq (t:=2) rfl
  have h24 : Residue 3 200201 24 179952 := h12.sq (t:=85769) rfl
  have h48 : Residue 3 200201 48 10353 := h24.sq (t:=161751) rfl
  have h97 : Residue 3 200201 97 31021 := h48.bit (t:=1606) rfl
  have h195 : Residue 3 200201 195 8903 := h97.bit (t:=14420) rfl
  have h391 : Residue 3 200201 391 151640 := h195.bit (t:=1187) rfl
  have h782 : Residue 3 200201 782 3142 := h391.sq (t:=114858) rfl
  have h1564 : Residue 3 200201 1564 62315 := h782.sq (t:=49) rfl
  have h3128 : Residue 3 200201 3128 60629 := h1564.sq (t:=19396) rfl
  have h6256 : Residue 3 200201 6256 185281 := h3128.sq (t:=18360) rfl
  have h12512 : Residue 3 200201 12512 183089 := h6256.sq (t:=171472) rfl
  have h25025 : Residue 3 200201 25025 179845 := h12512.bit (t:=502318) rfl
  have h50050 : Residue 3 200201 50050 150867 := h25025.sq (t:=161558) rfl
  have h100100 : Residue 3 200201 100100 200200 := h50050.sq (t:=113689) rfl
  have h200200 : Residue 3 200201 200200 1 := h100100.sq (t:=200199) rfl
  have f2 : Tests 3 200201 200200 2 := Tests.leaf primeTwo.arith (t:=100100) rfl
    (h100100.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 200201 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 200201 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 200201 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 200201 19 94662 := h9.bit (t:=5805) rfl
  have h39 : Residue 3 200201 39 92854 := h19.bit (t:=134278) rfl
  have h78 : Residue 3 200201 78 9050 := h39.sq (t:=43066) rfl
  have h156 : Residue 3 200201 156 20291 := h78.sq (t:=409) rfl
  have h312 : Residue 3 200201 312 111425 := h156.sq (t:=2056) rfl
  have h625 : Residue 3 200201 625 196830 := h312.bit (t:=186045) rfl
  have h1251 : Residue 3 200201 1251 56753 := h625.bit (t:=580547) rfl
  have h2502 : Residue 3 200201 2502 69321 := h1251.sq (t:=16088) rfl
  have h5005 : Residue 3 200201 5005 129515 := h2502.bit (t:=72008) rfl
  have h10010 : Residue 3 200201 10010 94239 := h5005.sq (t:=83786) rfl
  have h20020 : Residue 3 200201 20020 72761 := h10010.sq (t:=44360) rfl
  have h40040 : Residue 3 200201 40040 47877 := h20020.sq (t:=26444) rfl
  have f5 : Tests 3 200201 200200 5 := Tests.leaf five_prime.arith (t:=40040) rfl
    (h40040.miss (by decide) (by decide) (by decide))
  have h13 : Residue 3 200201 13 192916 := h6.bit (t:=7) rfl
  have h27 : Residue 3 200201 27 53880 := h13.bit (t:=557688) rfl
  have h55 : Residue 3 200201 55 19298 := h27.bit (t:=43502) rfl
  have h111 : Residue 3 200201 111 116832 := h55.bit (t:=5580) rfl
  have h223 : Residue 3 200201 223 36132 := h111.bit (t:=204540) rfl
  have h446 : Residue 3 200201 446 10703 := h223.sq (t:=6521) rfl
  have h893 : Residue 3 200201 893 117711 := h446.bit (t:=1716) rfl
  have h1787 : Residue 3 200201 1787 105134 := h893.bit (t:=207629) rfl
  have h3575 : Residue 3 200201 3575 182238 := h1787.bit (t:=165630) rfl
  have h7150 : Residue 3 200201 7150 145558 := h3575.sq (t:=165886) rfl
  have h14300 : Residue 3 200201 14300 59735 := h7150.sq (t:=105829) rfl
  have h28600 : Residue 3 200201 28600 87802 := h14300.sq (t:=17823) rfl
  have f7 : Tests 3 200201 200200 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=28600) rfl
    (h28600.miss (by decide) (by decide) (by decide))
  have h8 : Residue 3 200201 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 200201 17 10518 := h8.bit (t:=645) rfl
  have h35 : Residue 3 200201 35 151915 := h17.bit (t:=1657) rfl
  have h71 : Residue 3 200201 71 191051 := h35.bit (t:=345824) rfl
  have h142 : Residue 3 200201 142 38482 := h71.sq (t:=182319) rfl
  have h284 : Residue 3 200201 284 177728 := h142.sq (t:=7396) rfl
  have h568 : Residue 3 200201 568 128807 := h284.sq (t:=157777) rfl
  have h1137 : Residue 3 200201 1137 157529 := h568.bit (t:=248618) rfl
  have h2275 : Residue 3 200201 2275 14266 := h1137.bit (t:=371857) rfl
  have h4550 : Residue 3 200201 4550 114540 := h2275.sq (t:=1016) rfl
  have h9100 : Residue 3 200201 9100 39869 := h4550.sq (t:=65531) rfl
  have h18200 : Residue 3 200201 18200 141422 := h9100.sq (t:=7939) rfl
  have f11 : Tests 3 200201 200200 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=18200) rfl
    (h18200.miss (by decide) (by decide) (by decide))
  have h7 : Residue 3 200201 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 200201 15 134636 := h7.bit (t:=71) rfl
  have h30 : Residue 3 200201 30 53353 := h15.sq (t:=90543) rfl
  have h60 : Residue 3 200201 60 84791 := h30.sq (t:=14218) rfl
  have h120 : Residue 3 200201 120 95570 := h60.sq (t:=35911) rfl
  have h240 : Residue 3 200201 240 54878 := h120.sq (t:=45622) rfl
  have h481 : Residue 3 200201 481 113924 := h240.bit (t:=45128) rfl
  have h962 : Residue 3 200201 962 47348 := h481.sq (t:=64828) rfl
  have h1925 : Residue 3 200201 1925 147119 := h962.bit (t:=33593) rfl
  have h3850 : Residue 3 200201 3850 69850 := h1925.sq (t:=108111) rfl
  have h7700 : Residue 3 200201 7700 124130 := h3850.sq (t:=24370) rfl
  have h15400 : Residue 3 200201 15400 187337 := h7700.sq (t:=76963) rfl
  have f13 : Tests 3 200201 200200 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=15400) rfl
    (h15400.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h200200 (((f2.pair f2).pair (f2.pair f5)).pair ((f5.pair f7).pair (f11.pair f13)))

theorem prime_200201 : Prime 200201 := lucas (a:=3) (k:=200200) (by decide) rfl ord_3_200201_200200

theorem test_3600_200201 : Case 720719999 Allowed 200201 3600 1 := by
  exact composite_q (nonprime (a:=13) (b:=277) (by decide) (by decide) rfl)

theorem node_3600_200200_1 : Node 720719999 26847 Allowed 3600 200200 1 :=
  leaf (major (b:=1) prime_200201 rfl test_3600_200201)
theorem node_3600_15400_13 : Node 720719999 26847 Allowed 3600 15400 13 :=
  fork (r:=13) (m:=1) (a:=3600) (b:=15400) Spectrum.Records.prime_13 node_46800_15400_1 node_3600_200200_1
theorem node_3600_1400_143 : Node 720719999 26847 Allowed 3600 1400 143 :=
  fork (r:=11) (m:=13) (a:=3600) (b:=1400) Spectrum.Records.prime_11 node_39600_1400_13 node_3600_15400_13
theorem node_3600_200_1001 : Node 720719999 26847 Allowed 3600 200 1001 :=
  fork (r:=7) (m:=143) (a:=3600) (b:=200) Spectrum.Records.prime_7 node_25200_200_143 node_3600_1400_143
theorem node_3600_40_5005 : Node 720719999 26847 Allowed 3600 40 5005 :=
  fork (r:=5) (m:=1001) (a:=3600) (b:=40) five_prime node_18000_40_1001 node_3600_200_1001
theorem node_3600_8_25025 : Node 720719999 26847 Allowed 3600 8 25025 :=
  fork (r:=5) (m:=5005) (a:=3600) (b:=8) five_prime node_18000_8_5005 node_3600_40_5005
theorem node_55440_1000_13 : Node 720719999 26847 Allowed 55440 1000 13 :=
  prune (by decide) (by decide)
theorem node_65520_11000_1 : Node 720719999 26847 Allowed 65520 11000 1 :=
  prune (by decide) (by decide)
theorem node_5040_143000_1 : Node 720719999 26847 Allowed 5040 143000 1 :=
  leaf (split_factor (a:=9) (b:=15889) (tiny (r:=9) (by decide) (by decide)) (tiny (r:=15889) (by decide) (by decide)))
theorem node_5040_11000_13 : Node 720719999 26847 Allowed 5040 11000 13 :=
  fork (r:=13) (m:=1) (a:=5040) (b:=11000) Spectrum.Records.prime_13 node_65520_11000_1 node_5040_143000_1
theorem node_5040_1000_143 : Node 720719999 26847 Allowed 5040 1000 143 :=
  fork (r:=11) (m:=13) (a:=5040) (b:=1000) Spectrum.Records.prime_11 node_55440_1000_13 node_5040_11000_13
theorem node_102960_7000_1 : Node 720719999 26847 Allowed 102960 7000 1 :=
  prune (by decide) (by decide)
theorem node_7920_91000_1 : Node 720719999 26847 Allowed 7920 91000 1 :=
  leaf (split_factor (a:=901) (b:=101) (tiny (r:=901) (by decide) (by decide)) (tiny (r:=101) (by decide) (by decide)))
theorem node_7920_7000_13 : Node 720719999 26847 Allowed 7920 7000 13 :=
  fork (r:=13) (m:=1) (a:=7920) (b:=7000) Spectrum.Records.prime_13 node_102960_7000_1 node_7920_91000_1
theorem node_9360_77000_1 : Node 720719999 26847 Allowed 9360 77000 1 :=
  leaf (split_factor (a:=3) (b:=25667) (tiny (r:=3) (by decide) (by decide)) (tiny (r:=25667) (by decide) (by decide)))
theorem ord_5_167_166 : Order 5 167 166 := by
  have h0 := Residue.one 5 167
  have h1 : Residue 5 167 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 167 2 25 := h1.sq (t:=0) rfl
  have h5 : Residue 5 167 5 119 := h2.bit (t:=18) rfl
  have h10 : Residue 5 167 10 133 := h5.sq (t:=84) rfl
  have h20 : Residue 5 167 20 154 := h10.sq (t:=105) rfl
  have h41 : Residue 5 167 41 10 := h20.bit (t:=710) rfl
  have h83 : Residue 5 167 83 166 := h41.bit (t:=2) rfl
  have h166 : Residue 5 167 166 1 := h83.sq (t:=165) rfl
  have f2 : Tests 5 167 166 2 := Tests.leaf primeTwo.arith (t:=83) rfl
    (h83.miss (by decide) (by decide) (by decide))
  have f83 : Tests 5 167 166 83 := Tests.leaf prime_83.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h166 (f2.pair f83)

theorem prime_167 : Prime 167 := lucas (a:=5) (k:=166) (by decide) rfl ord_5_167_166

theorem ord_2_333667_333666 : Order 2 333667 333666 := by
  have h0 := Residue.one 2 333667
  have h1 : Residue 2 333667 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 333667 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 333667 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 333667 10 1024 := h5.sq (t:=0) rfl
  have h20 : Residue 2 333667 20 47575 := h10.sq (t:=3) rfl
  have h40 : Residue 2 333667 40 117364 := h20.sq (t:=6783) rfl
  have h81 : Residue 2 333667 81 68471 := h40.bit (t:=82563) rfl
  have h162 : Residue 2 333667 162 256491 := h81.sq (t:=14050) rfl
  have h325 : Residue 2 333667 325 24385 := h162.bit (t:=394331) rfl
  have h651 : Residue 2 333667 651 67262 := h325.bit (t:=3564) rfl
  have h1303 : Residue 2 333667 1303 305249 := h651.bit (t:=27117) rfl
  have h2606 : Residue 2 333667 2606 108584 := h1303.sq (t:=279251) rfl
  have h5213 : Residue 2 333667 5213 55888 := h2606.bit (t:=70672) rfl
  have h10427 : Residue 2 333667 10427 23514 := h5213.bit (t:=18722) rfl
  have h20854 : Residue 2 333667 20854 21977 := h10427.sq (t:=1657) rfl
  have h41708 : Residue 2 333667 41708 172380 := h20854.sq (t:=1447) rfl
  have h83416 : Residue 2 333667 83416 149715 := h41708.sq (t:=89055) rfl
  have h166833 : Residue 2 333667 166833 333666 := h83416.bit (t:=134352) rfl
  have h333666 : Residue 2 333667 333666 1 := h166833.sq (t:=333665) rfl
  have f2 : Tests 2 333667 333666 2 := Tests.leaf primeTwo.arith (t:=166833) rfl
    (h166833.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 333667 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 333667 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 333667 13 8192 := h6.bit (t:=0) rfl
  have h27 : Residue 2 333667 27 83594 := h13.bit (t:=402) rfl
  have h54 : Residue 2 333667 54 302522 := h27.sq (t:=20942) rfl
  have h108 : Residue 2 333667 108 41056 := h54.sq (t:=274284) rfl
  have h217 : Residue 2 333667 217 152571 := h108.bit (t:=10103) rfl
  have h434 : Residue 2 333667 434 299120 := h217.sq (t:=69763) rfl
  have h868 : Residue 2 333667 868 302017 := h434.sq (t:=268149) rfl
  have h1737 : Residue 2 333667 1737 108332 := h868.bit (t:=546738) rfl
  have h3475 : Residue 2 333667 3475 173000 := h1737.bit (t:=70344) rfl
  have h6951 : Residue 2 333667 6951 142202 := h3475.bit (t:=179394) rfl
  have h13902 : Residue 2 333667 13902 187603 := h6951.sq (t:=60603) rfl
  have h27805 : Residue 2 333667 27805 48232 := h13902.bit (t:=210958) rfl
  have h55611 : Residue 2 333667 55611 332667 := h27805.bit (t:=13943) rfl
  have h111222 : Residue 2 333667 111222 332666 := h55611.sq (t:=331669) rfl
  have f3 : Tests 2 333667 333666 3 := Tests.leaf primeThree.arith (t:=111222) rfl
    (h111222.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 333667 4 16 := h2.sq (t:=0) rfl
  have h8 : Residue 2 333667 8 256 := h4.sq (t:=0) rfl
  have h17 : Residue 2 333667 17 131072 := h8.bit (t:=0) rfl
  have h35 : Residue 2 333667 35 45376 := h17.bit (t:=102976) rfl
  have h70 : Residue 2 333667 70 255986 := h35.sq (t:=6170) rfl
  have h140 : Residue 2 333667 140 303733 := h70.sq (t:=196389) rfl
  have h281 : Residue 2 333667 281 296922 := h140.bit (t:=552968) rfl
  have h563 : Residue 2 333667 563 23019 := h281.bit (t:=528447) rfl
  have h1127 : Residue 2 333667 1127 22330 := h563.bit (t:=3176) rfl
  have h2254 : Residue 2 333667 2254 130402 := h1127.sq (t:=1494) rfl
  have h4509 : Residue 2 333667 4509 20566 := h2254.bit (t:=101926) rfl
  have h9018 : Residue 2 333667 9018 204267 := h4509.sq (t:=1267) rfl
  have f37 : Tests 2 333667 333666 37 := Tests.leaf Spectrum.Records.prime_37.arith (t:=9018) rfl
    (h9018.miss (by decide) (by decide) (by decide))
  have h7 : Residue 2 333667 7 128 := h3.bit (t:=0) rfl
  have h15 : Residue 2 333667 15 32768 := h7.bit (t:=0) rfl
  have h31 : Residue 2 333667 31 2836 := h15.bit (t:=6436) rfl
  have h62 : Residue 2 333667 62 34888 := h31.sq (t:=24) rfl
  have h124 : Residue 2 333667 124 288995 := h62.sq (t:=3647) rfl
  have h249 : Residue 2 333667 249 184181 := h124.bit (t:=500607) rfl
  have h499 : Residue 2 333667 499 103078 := h249.bit (t:=203332) rfl
  have h999 : Residue 2 333667 999 231606 := h499.bit (t:=63686) rfl
  have h1998 : Residue 2 333667 1998 31315 := h999.sq (t:=160763) rfl
  have f167 : Tests 2 333667 333666 167 := Tests.leaf prime_167.arith (t:=1998) rfl
    (h1998.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h333666 ((f2.pair (f3.pair f3)).pair (f3.pair (f37.pair f167)))

theorem prime_333667 : Prime 333667 := lucas (a:=2) (k:=333666) (by decide) rfl ord_2_333667_333666

theorem test_720_333667 : Case 720719999 Allowed 333667 720 3 := by
  have h0 := Residue.one 333667 2161
  have h1 : Residue 333667 2161 1 873 := h0.bit (t:=154) rfl
  have h2 : Residue 333667 2161 2 1457 := h1.sq (t:=352) rfl
  have h5 : Residue 333667 2161 5 1670 := h2.bit (t:=327776333) rfl
  have h11 : Residue 333667 2161 11 1762 := h5.bit (t:=430617258) rfl
  have h22 : Residue 333667 2161 22 1448 := h11.sq (t:=1436) rfl
  have h45 : Residue 333667 2161 45 1567 := h22.bit (t:=323739441) rfl
  have h90 : Residue 333667 2161 90 593 := h45.sq (t:=1136) rfl
  have h180 : Residue 333667 2161 180 1567 := h90.sq (t:=162) rfl
  have h360 : Residue 333667 2161 360 593 := h180.sq (t:=1136) rfl
  have h720 : Residue 333667 2161 720 1567 := h360.sq (t:=162) rfl
  exact no_return (h720.miss (by decide) (by decide) (by decide))

theorem node_720_1001000_1 : Node 720719999 26847 Allowed 720 1001000 1 :=
  leaf (split_factor (a:=333667) (b:=3) (major (b:=3) prime_333667 rfl test_720_333667) (tiny (r:=3) (by decide) (by decide)))
theorem node_720_77000_13 : Node 720719999 26847 Allowed 720 77000 13 :=
  fork (r:=13) (m:=1) (a:=720) (b:=77000) Spectrum.Records.prime_13 node_9360_77000_1 node_720_1001000_1
theorem node_720_7000_143 : Node 720719999 26847 Allowed 720 7000 143 :=
  fork (r:=11) (m:=13) (a:=720) (b:=7000) Spectrum.Records.prime_11 node_7920_7000_13 node_720_77000_13
theorem node_720_1000_1001 : Node 720719999 26847 Allowed 720 1000 1001 :=
  fork (r:=7) (m:=143) (a:=720) (b:=1000) Spectrum.Records.prime_7 node_5040_1000_143 node_720_7000_143
theorem node_720_200_5005 : Node 720719999 26847 Allowed 720 200 5005 :=
  fork (r:=5) (m:=1001) (a:=720) (b:=200) five_prime node_3600_200_1001 node_720_1000_1001
theorem node_720_40_25025 : Node 720719999 26847 Allowed 720 40 25025 :=
  fork (r:=5) (m:=5005) (a:=720) (b:=40) five_prime node_3600_40_5005 node_720_200_5005
theorem node_720_8_125125 : Node 720719999 26847 Allowed 720 8 125125 :=
  fork (r:=5) (m:=25025) (a:=720) (b:=8) five_prime node_3600_8_25025 node_720_40_25025
theorem node_144144_5000_1 : Node 720719999 26847 Allowed 144144 5000 1 :=
  prune (by decide) (by decide)
theorem node_11088_65000_1 : Node 720719999 26847 Allowed 11088 65000 1 :=
  leaf (split_factor (a:=141) (b:=461) (tiny (r:=141) (by decide) (by decide)) (tiny (r:=461) (by decide) (by decide)))
theorem node_11088_5000_13 : Node 720719999 26847 Allowed 11088 5000 13 :=
  fork (r:=13) (m:=1) (a:=11088) (b:=5000) Spectrum.Records.prime_13 node_144144_5000_1 node_11088_65000_1
theorem ord_3_55001_55000 : Order 3 55001 55000 := by
  have h0 := Residue.one 3 55001
  have h1 : Residue 3 55001 1 3 := h0.bit (t:=0) rfl
  have h3 : Residue 3 55001 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 55001 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 55001 13 54295 := h6.bit (t:=28) rfl
  have h26 : Residue 3 55001 26 3427 := h13.sq (t:=53598) rfl
  have h53 : Residue 3 55001 53 32347 := h26.bit (t:=640) rfl
  have h107 : Residue 3 55001 107 23156 := h53.bit (t:=57071) rfl
  have h214 : Residue 3 55001 214 50588 := h107.sq (t:=9748) rfl
  have h429 : Residue 3 55001 429 12645 := h214.bit (t:=139587) rfl
  have h859 : Residue 3 55001 859 24354 := h429.bit (t:=8721) rfl
  have h1718 : Residue 3 55001 1718 41533 := h859.sq (t:=10783) rfl
  have h3437 : Residue 3 55001 3437 36179 := h1718.bit (t:=94088) rfl
  have h6875 : Residue 3 55001 6875 18729 := h3437.bit (t:=71394) rfl
  have h13750 : Residue 3 55001 13750 34064 := h6875.sq (t:=6377) rfl
  have h27500 : Residue 3 55001 27500 55000 := h13750.sq (t:=21096) rfl
  have h55000 : Residue 3 55001 55000 1 := h27500.sq (t:=54999) rfl
  have f2 : Tests 3 55001 55000 2 := Tests.leaf primeTwo.arith (t:=27500) rfl
    (h27500.miss (by decide) (by decide) (by decide))
  have h2 : Residue 3 55001 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 55001 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 55001 10 4048 := h5.sq (t:=1) rfl
  have h21 : Residue 3 55001 21 43019 := h10.bit (t:=893) rfl
  have h42 : Residue 3 55001 42 15714 := h21.sq (t:=33647) rfl
  have h85 : Residue 3 55001 85 35920 := h42.bit (t:=13468) rfl
  have h171 : Residue 3 55001 171 43825 := h85.bit (t:=70375) rfl
  have h343 : Residue 3 55001 343 42116 := h171.bit (t:=104759) rfl
  have h687 : Residue 3 55001 687 35620 := h343.bit (t:=96748) rfl
  have h1375 : Residue 3 55001 1375 8995 := h687.bit (t:=69205) rfl
  have h2750 : Residue 3 55001 2750 3554 := h1375.sq (t:=1471) rfl
  have h5500 : Residue 3 55001 5500 35687 := h2750.sq (t:=229) rfl
  have h11000 : Residue 3 55001 11000 13814 := h5500.sq (t:=23155) rfl
  have f5 : Tests 3 55001 55000 5 := Tests.leaf five_prime.arith (t:=11000) rfl
    (h11000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 55001 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 55001 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 55001 19 35336 := h9.bit (t:=21131) rfl
  have h39 : Residue 3 55001 39 582 := h19.bit (t:=68106) rfl
  have h78 : Residue 3 55001 78 8718 := h39.sq (t:=6) rfl
  have h156 : Residue 3 55001 156 47143 := h78.sq (t:=1381) rfl
  have h312 : Residue 3 55001 312 37042 := h156.sq (t:=40407) rfl
  have h625 : Residue 3 55001 625 54452 := h312.bit (t:=74840) rfl
  have h1250 : Residue 3 55001 1250 26396 := h625.sq (t:=53908) rfl
  have h2500 : Residue 3 55001 2500 51149 := h1250.sq (t:=12667) rfl
  have h5000 : Residue 3 55001 5000 42635 := h2500.sq (t:=47566) rfl
  have f11 : Tests 3 55001 55000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=5000) rfl
    (h5000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h55000 (((f2.pair f2).pair (f2.pair f5)).pair ((f5.pair f5).pair (f5.pair f11)))

theorem prime_55001 : Prime 55001 := lucas (a:=3) (k:=55000) (by decide) rfl ord_3_55001_55000

theorem test_13104_55001 : Case 720719999 Allowed 55001 13104 1 := by
  exact composite_q (nonprime (a:=5) (b:=2621) (by decide) (by decide) rfl)

theorem node_13104_55000_1 : Node 720719999 26847 Allowed 13104 55000 1 :=
  leaf (major (b:=1) prime_55001 rfl test_13104_55001)
theorem node_1008_715000_1 : Node 720719999 26847 Allowed 1008 715000 1 :=
  leaf (split_factor (a:=161) (b:=4441) (tiny (r:=161) (by decide) (by decide)) (tiny (r:=4441) (by decide) (by decide)))
theorem node_1008_55000_13 : Node 720719999 26847 Allowed 1008 55000 13 :=
  fork (r:=13) (m:=1) (a:=1008) (b:=55000) Spectrum.Records.prime_13 node_13104_55000_1 node_1008_715000_1
theorem node_1008_5000_143 : Node 720719999 26847 Allowed 1008 5000 143 :=
  fork (r:=11) (m:=13) (a:=1008) (b:=5000) Spectrum.Records.prime_11 node_11088_5000_13 node_1008_55000_13
theorem node_20592_35000_1 : Node 720719999 26847 Allowed 20592 35000 1 :=
  leaf (split_factor (a:=9) (b:=3889) (tiny (r:=9) (by decide) (by decide)) (tiny (r:=3889) (by decide) (by decide)))
theorem ord_2_677_676 : Order 2 677 676 := by
  have h0 := Residue.one 2 677
  have h1 : Residue 2 677 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 677 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 677 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 677 10 347 := h5.sq (t:=1) rfl
  have h21 : Residue 2 677 21 483 := h10.bit (t:=355) rfl
  have h42 : Residue 2 677 42 401 := h21.sq (t:=344) rfl
  have h84 : Residue 2 677 84 352 := h42.sq (t:=237) rfl
  have h169 : Residue 2 677 169 26 := h84.bit (t:=366) rfl
  have h338 : Residue 2 677 338 676 := h169.sq (t:=0) rfl
  have h676 : Residue 2 677 676 1 := h338.sq (t:=675) rfl
  have f2 : Tests 2 677 676 2 := Tests.leaf primeTwo.arith (t:=338) rfl
    (h338.miss (by decide) (by decide) (by decide))
  have h3 : Residue 2 677 3 8 := h1.bit (t:=0) rfl
  have h6 : Residue 2 677 6 64 := h3.sq (t:=0) rfl
  have h13 : Residue 2 677 13 68 := h6.bit (t:=12) rfl
  have h26 : Residue 2 677 26 562 := h13.sq (t:=6) rfl
  have h52 : Residue 2 677 52 362 := h26.sq (t:=466) rfl
  have f13 : Tests 2 677 676 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=52) rfl
    (h52.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h676 ((f2.pair f2).pair (f13.pair f13))

theorem prime_677 : Prime 677 := lucas (a:=2) (k:=676) (by decide) rfl ord_2_677_676

theorem ord_7_9479_9478 : Order 7 9479 9478 := by
  have h0 := Residue.one 7 9479
  have h1 : Residue 7 9479 1 7 := h0.bit (t:=0) rfl
  have h2 : Residue 7 9479 2 49 := h1.sq (t:=0) rfl
  have h4 : Residue 7 9479 4 2401 := h2.sq (t:=0) rfl
  have h9 : Residue 7 9479 9 1504 := h4.bit (t:=4257) rfl
  have h18 : Residue 7 9479 18 6014 := h9.sq (t:=238) rfl
  have h37 : Residue 7 9479 37 2761 := h18.bit (t:=26709) rfl
  have h74 : Residue 7 9479 74 2005 := h37.sq (t:=804) rfl
  have h148 : Residue 7 9479 148 929 := h74.sq (t:=424) rfl
  have h296 : Residue 7 9479 296 452 := h148.sq (t:=91) rfl
  have h592 : Residue 7 9479 592 5245 := h296.sq (t:=21) rfl
  have h1184 : Residue 7 9479 1184 1967 := h592.sq (t:=2902) rfl
  have h2369 : Residue 7 9479 2369 2120 := h1184.bit (t:=2857) rfl
  have h4739 : Residue 7 9479 4739 9478 := h2369.bit (t:=3318) rfl
  have h9478 : Residue 7 9479 9478 1 := h4739.sq (t:=9477) rfl
  have f2 : Tests 7 9479 9478 2 := Tests.leaf primeTwo.arith (t:=4739) rfl
    (h4739.miss (by decide) (by decide) (by decide))
  have h5 : Residue 7 9479 5 7328 := h2.bit (t:=1) rfl
  have h10 : Residue 7 9479 10 1049 := h5.sq (t:=5665) rfl
  have h21 : Residue 7 9479 21 5859 := h10.bit (t:=812) rfl
  have h42 : Residue 7 9479 42 4422 := h21.sq (t:=3621) rfl
  have h84 : Residue 7 9479 84 8386 := h42.sq (t:=2062) rfl
  have h169 : Residue 7 9479 169 2065 := h84.bit (t:=51933) rfl
  have h338 : Residue 7 9479 338 8154 := h169.sq (t:=449) rfl
  have h677 : Residue 7 9479 677 4591 := h338.bit (t:=49099) rfl
  have h1354 : Residue 7 9479 1354 5464 := h677.sq (t:=2223) rfl
  have f7 : Tests 7 9479 9478 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=1354) rfl
    (h1354.miss (by decide) (by decide) (by decide))
  have h3 : Residue 7 9479 3 343 := h1.bit (t:=0) rfl
  have h7 : Residue 7 9479 7 8349 := h3.bit (t:=86) rfl
  have h14 : Residue 7 9479 14 6714 := h7.sq (t:=7353) rfl
  have f677 : Tests 7 9479 9478 677 := Tests.leaf prime_677.arith (t:=14) rfl
    (h14.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h9478 (f2.pair (f7.pair f677))

theorem prime_9479 : Prime 9479 := lucas (a:=7) (k:=9478) (by decide) rfl ord_7_9479_9478

theorem ord_3_75833_75832 : Order 3 75833 75832 := by
  have h0 := Residue.one 3 75833
  have h1 : Residue 3 75833 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 75833 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 75833 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 75833 9 19683 := h4.bit (t:=0) rfl
  have h18 : Residue 3 75833 18 65525 := h9.sq (t:=5108) rfl
  have h37 : Residue 3 75833 37 38493 := h18.bit (t:=169854) rfl
  have h74 : Residue 3 75833 74 10062 := h37.sq (t:=19539) rfl
  have h148 : Residue 3 75833 148 6789 := h74.sq (t:=1335) rfl
  have h296 : Residue 3 75833 296 59890 := h148.sq (t:=607) rfl
  have h592 : Residue 3 75833 592 62866 := h296.sq (t:=47298) rfl
  have h1184 : Residue 3 75833 1184 21328 := h592.sq (t:=52116) rfl
  have h2369 : Residue 3 75833 2369 35917 := h1184.bit (t:=17995) rfl
  have h4739 : Residue 3 75833 4739 31345 := h2369.bit (t:=51034) rfl
  have h9479 : Residue 3 75833 9479 50031 := h4739.bit (t:=38868) rfl
  have h18958 : Residue 3 75833 18958 5297 := h9479.sq (t:=33008) rfl
  have h37916 : Residue 3 75833 37916 75832 := h18958.sq (t:=369) rfl
  have h75832 : Residue 3 75833 75832 1 := h37916.sq (t:=75831) rfl
  have f2 : Tests 3 75833 75832 2 := Tests.leaf primeTwo.arith (t:=37916) rfl
    (h37916.miss (by decide) (by decide) (by decide))
  have h8 : Residue 3 75833 8 6561 := h4.sq (t:=0) rfl
  have f9479 : Tests 3 75833 75832 9479 := Tests.leaf prime_9479.arith (t:=8) rfl
    (h8.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h75832 ((f2.pair f2).pair (f2.pair f9479))

theorem prime_75833 : Prime 75833 := lucas (a:=3) (k:=75832) (by decide) rfl ord_3_75833_75832

theorem ord_2_151667_151666 : Order 2 151667 151666 := by
  have h0 := Residue.one 2 151667
  have h1 : Residue 2 151667 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 151667 2 4 := h1.sq (t:=0) rfl
  have h4 : Residue 2 151667 4 16 := h2.sq (t:=0) rfl
  have h9 : Residue 2 151667 9 512 := h4.bit (t:=0) rfl
  have h18 : Residue 2 151667 18 110477 := h9.sq (t:=1) rfl
  have h37 : Residue 2 151667 37 138076 := h18.bit (t:=160946) rfl
  have h74 : Residue 2 151667 74 136542 := h37.sq (t:=125702) rfl
  have h148 : Residue 2 151667 148 51789 := h74.sq (t:=122925) rfl
  have h296 : Residue 2 151667 296 21293 := h148.sq (t:=17684) rfl
  have h592 : Residue 2 151667 592 59186 := h296.sq (t:=2989) rfl
  have h1184 : Residue 2 151667 1184 81564 := h592.sq (t:=23096) rfl
  have h2369 : Residue 2 151667 2369 81283 := h1184.bit (t:=87727) rfl
  have h4739 : Residue 2 151667 4739 16470 := h2369.bit (t:=87124) rfl
  have h9479 : Residue 2 151667 9479 8941 := h4739.bit (t:=3577) rfl
  have h18958 : Residue 2 151667 18958 12972 := h9479.sq (t:=527) rfl
  have h37916 : Residue 2 151667 37916 74081 := h18958.sq (t:=1109) rfl
  have h75833 : Residue 2 151667 75833 151666 := h37916.bit (t:=72368) rfl
  have h151666 : Residue 2 151667 151666 1 := h75833.sq (t:=151665) rfl
  have f2 : Tests 2 151667 151666 2 := Tests.leaf primeTwo.arith (t:=75833) rfl
    (h75833.miss (by decide) (by decide) (by decide))
  have f75833 : Tests 2 151667 151666 75833 := Tests.leaf prime_75833.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h151666 (f2.pair f75833)

theorem prime_151667 : Prime 151667 := lucas (a:=2) (k:=151666) (by decide) rfl ord_2_151667_151666

theorem test_1584_151667 : Case 720719999 Allowed 151667 1584 3 := by
  exact composite_q (nonprime (a:=7) (b:=679) (by decide) (by decide) rfl)

theorem node_1584_455000_1 : Node 720719999 26847 Allowed 1584 455000 1 :=
  leaf (split_factor (a:=151667) (b:=3) (major (b:=3) prime_151667 rfl test_1584_151667) (tiny (r:=3) (by decide) (by decide)))
theorem node_1584_35000_13 : Node 720719999 26847 Allowed 1584 35000 13 :=
  fork (r:=13) (m:=1) (a:=1584) (b:=35000) Spectrum.Records.prime_13 node_20592_35000_1 node_1584_455000_1
theorem ord_3_385001_385000 : Order 3 385001 385000 := by
  have h0 := Residue.one 3 385001
  have h1 : Residue 3 385001 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 385001 2 9 := h1.sq (t:=0) rfl
  have h5 : Residue 3 385001 5 243 := h2.bit (t:=0) rfl
  have h11 : Residue 3 385001 11 177147 := h5.bit (t:=0) rfl
  have h23 : Residue 3 385001 23 39300 := h11.bit (t:=244527) rfl
  have h46 : Residue 3 385001 46 250989 := h23.sq (t:=4011) rfl
  have h93 : Residue 3 385001 93 223491 := h46.bit (t:=490872) rfl
  have h187 : Residue 3 385001 187 367038 := h93.bit (t:=389205) rfl
  have h375 : Residue 3 385001 375 115593 := h187.bit (t:=1049739) rfl
  have h751 : Residue 3 385001 751 75830 := h375.bit (t:=104117) rfl
  have h1503 : Residue 3 385001 1503 211894 := h751.bit (t:=44806) rfl
  have h3007 : Residue 3 385001 3007 366847 := h1503.bit (t:=349861) rfl
  have h6015 : Residue 3 385001 6015 20580 := h3007.bit (t:=1048647) rfl
  have h12031 : Residue 3 385001 12031 105900 := h6015.bit (t:=3300) rfl
  have h24062 : Residue 3 385001 24062 115871 := h12031.sq (t:=29129) rfl
  have h48125 : Residue 3 385001 48125 231305 := h24062.bit (t:=104618) rfl
  have h96250 : Residue 3 385001 96250 339060 := h48125.sq (t:=138965) rfl
  have h192500 : Residue 3 385001 192500 385000 := h96250.sq (t:=298600) rfl
  have h385000 : Residue 3 385001 385000 1 := h192500.sq (t:=384999) rfl
  have f2 : Tests 3 385001 385000 2 := Tests.leaf primeTwo.arith (t:=192500) rfl
    (h192500.miss (by decide) (by decide) (by decide))
  have h4 : Residue 3 385001 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 385001 9 19683 := h4.bit (t:=0) rfl
  have h18 : Residue 3 385001 18 109483 := h9.sq (t:=1006) rfl
  have h37 : Residue 3 385001 37 103466 := h18.bit (t:=93401) rfl
  have h75 : Residue 3 385001 75 11051 := h37.bit (t:=83417) rfl
  have h150 : Residue 3 385001 150 79284 := h75.sq (t:=317) rfl
  have h300 : Residue 3 385001 300 41329 := h150.sq (t:=16327) rfl
  have h601 : Residue 3 385001 601 280414 := h300.bit (t:=13309) rfl
  have h1203 : Residue 3 385001 1203 146473 := h601.bit (t:=612715) rfl
  have h2406 : Residue 3 385001 2406 159004 := h1203.sq (t:=55725) rfl
  have h4812 : Residue 3 385001 4812 26348 := h2406.sq (t:=65668) rfl
  have h9625 : Residue 3 385001 9625 180903 := h4812.bit (t:=5409) rfl
  have h19250 : Residue 3 385001 19250 40407 := h9625.sq (t:=85002) rfl
  have h38500 : Residue 3 385001 38500 321409 := h19250.sq (t:=4240) rfl
  have h77000 : Residue 3 385001 77000 276961 := h38500.sq (t:=268320) rfl
  have f5 : Tests 3 385001 385000 5 := Tests.leaf five_prime.arith (t:=77000) rfl
    (h77000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 385001 3 27 := h1.bit (t:=0) rfl
  have h6 : Residue 3 385001 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 385001 13 54319 := h6.bit (t:=4) rfl
  have h26 : Residue 3 385001 26 291098 := h13.sq (t:=7663) rfl
  have h53 : Residue 3 385001 53 286518 := h26.bit (t:=660294) rfl
  have h107 : Residue 3 385001 107 253292 := h53.bit (t:=639680) rfl
  have h214 : Residue 3 385001 214 270624 := h107.sq (t:=166640) rfl
  have h429 : Residue 3 385001 429 62449 := h214.bit (t:=570679) rfl
  have h859 : Residue 3 385001 859 222415 := h429.bit (t:=30388) rfl
  have h1718 : Residue 3 385001 1718 38736 := h859.sq (t:=128489) rfl
  have h3437 : Residue 3 385001 3437 1396 := h1718.bit (t:=11692) rfl
  have h6875 : Residue 3 385001 6875 71433 := h3437.bit (t:=15) rfl
  have h13750 : Residue 3 385001 13750 255236 := h6875.sq (t:=13253) rfl
  have h27500 : Residue 3 385001 27500 166488 := h13750.sq (t:=169208) rfl
  have h55000 : Residue 3 385001 55000 107149 := h27500.sq (t:=71995) rfl
  have f7 : Tests 3 385001 385000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=55000) rfl
    (h55000.miss (by decide) (by decide) (by decide))
  have h8 : Residue 3 385001 8 6561 := h4.sq (t:=0) rfl
  have h17 : Residue 3 385001 17 164828 := h8.bit (t:=335) rfl
  have h34 : Residue 3 385001 34 289018 := h17.sq (t:=70566) rfl
  have h68 : Residue 3 385001 68 47360 := h34.sq (t:=216964) rfl
  have h136 : Residue 3 385001 136 338775 := h68.sq (t:=5825) rfl
  have h273 : Residue 3 385001 273 262578 := h136.bit (t:=894297) rfl
  have h546 : Residue 3 385001 546 72001 := h273.sq (t:=179083) rfl
  have h1093 : Residue 3 385001 1093 316608 := h546.bit (t:=40395) rfl
  have h2187 : Residue 3 385001 2187 290899 := h1093.bit (t:=781093) rfl
  have h4375 : Residue 3 385001 4375 105211 := h2187.bit (t:=659392) rfl
  have h8750 : Residue 3 385001 8750 190770 := h4375.sq (t:=28751) rfl
  have h17500 : Residue 3 385001 17500 203373 := h8750.sq (t:=94527) rfl
  have h35000 : Residue 3 385001 35000 304700 := h17500.sq (t:=107429) rfl
  have f11 : Tests 3 385001 385000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=35000) rfl
    (h35000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h385000 (((f2.pair f2).pair (f2.pair f5)).pair ((f5.pair f5).pair (f5.pair (f7.pair f11))))

theorem prime_385001 : Prime 385001 := lucas (a:=3) (k:=385000) (by decide) rfl ord_3_385001_385000

theorem test_1872_385001 : Case 720719999 Allowed 385001 1872 1 := by
  have h0 := Residue.one 385001 1873
  have h1 : Residue 385001 1873 1 1036 := h0.bit (t:=205) rfl
  have h2 : Residue 385001 1873 2 67 := h1.sq (t:=573) rfl
  have h4 : Residue 385001 1873 4 743 := h2.sq (t:=2) rfl
  have h9 : Residue 385001 1873 9 341 := h4.bit (t:=113475396) rfl
  have h19 : Residue 385001 1873 19 1375 := h9.bit (t:=23901922) rfl
  have h39 : Residue 385001 1873 39 1496 := h19.bit (t:=388623873) rfl
  have h78 : Residue 385001 1873 78 1654 := h39.sq (t:=1194) rfl
  have h156 : Residue 385001 1873 156 1136 := h78.sq (t:=1460) rfl
  have h312 : Residue 385001 1873 312 1872 := h156.sq (t:=688) rfl
  have h624 : Residue 385001 1873 624 1 := h312.sq (t:=1871) rfl
  exact early (i:=624) (by decide) (by decide) h624

theorem node_1872_385000_1 : Node 720719999 26847 Allowed 1872 385000 1 :=
  leaf (major (b:=1) prime_385001 rfl test_1872_385001)
theorem ord_3_5005001_5005000 : Order 3 5005001 5005000 := by
  have h0 := Residue.one 3 5005001
  have h1 : Residue 3 5005001 1 3 := h0.bit (t:=0) rfl
  have h2 : Residue 3 5005001 2 9 := h1.sq (t:=0) rfl
  have h4 : Residue 3 5005001 4 81 := h2.sq (t:=0) rfl
  have h9 : Residue 3 5005001 9 19683 := h4.bit (t:=0) rfl
  have h19 : Residue 3 5005001 19 1101235 := h9.bit (t:=232) rfl
  have h38 : Residue 3 5005001 38 1777924 := h19.sq (t:=242301) rfl
  have h76 : Residue 3 5005001 76 263205 := h38.sq (t:=631571) rfl
  have h152 : Residue 3 5005001 152 2653184 := h76.sq (t:=13841) rfl
  have h305 : Residue 3 5005001 305 4744158 := h152.bit (t:=4219410) rfl
  have h610 : Residue 3 5005001 610 1087055 := h305.sq (t:=4496909) rfl
  have h1221 : Residue 3 5005001 1221 3490771 := h610.bit (t:=708304) rfl
  have h2443 : Residue 3 5005001 2443 4304340 := h1221.bit (t:=7303983) rfl
  have h4887 : Residue 3 5005001 4887 911502 := h2443.bit (t:=11105298) rfl
  have h9775 : Residue 3 5005001 9775 2175009 := h4887.bit (t:=498003) rfl
  have h19550 : Residue 3 5005001 19550 2269894 := h9775.sq (t:=945187) rfl
  have h39101 : Residue 3 5005001 39101 1415346 := h19550.bit (t:=3088362) rfl
  have h78203 : Residue 3 5005001 78203 3093427 := h39101.bit (t:=1200721) rfl
  have h156406 : Residue 3 5005001 156406 3967384 := h78203.sq (t:=1911945) rfl
  have h312812 : Residue 3 5005001 312812 3253575 := h156406.sq (t:=3144881) rfl
  have h625625 : Residue 3 5005001 625625 3981772 := h312812.bit (t:=6345103) rfl
  have h1251250 : Residue 3 5005001 1251250 1427251 := h625625.sq (t:=3167733) rfl
  have h2502500 : Residue 3 5005001 2502500 5005000 := h1251250.sq (t:=407001) rfl
  have h5005000 : Residue 3 5005001 5005000 1 := h2502500.sq (t:=5004999) rfl
  have f2 : Tests 3 5005001 5005000 2 := Tests.leaf primeTwo.arith (t:=2502500) rfl
    (h2502500.miss (by decide) (by decide) (by decide))
  have h3 : Residue 3 5005001 3 27 := h1.bit (t:=0) rfl
  have h7 : Residue 3 5005001 7 2187 := h3.bit (t:=0) rfl
  have h15 : Residue 3 5005001 15 4338905 := h7.bit (t:=2) rfl
  have h30 : Residue 3 5005001 30 552568 := h15.sq (t:=3761457) rfl
  have h61 : Residue 3 5005001 61 3925857 := h30.bit (t:=183015) rfl
  have h122 : Residue 3 5005001 122 3155059 := h61.sq (t:=3079390) rfl
  have h244 : Residue 3 5005001 244 854591 := h122.sq (t:=1988890) rfl
  have h488 : Residue 3 5005001 488 1036362 := h244.sq (t:=145919) rfl
  have h977 : Residue 3 5005001 977 4026349 := h488.bit (t:=643783) rfl
  have h1955 : Residue 3 5005001 1955 3232231 := h977.bit (t:=9717172) rfl
  have h3910 : Residue 3 5005001 3910 3274986 := h1955.sq (t:=2087375) rfl
  have h7820 : Residue 3 5005001 7820 1342233 := h3910.sq (t:=2142963) rfl
  have h15640 : Residue 3 5005001 15640 4281332 := h7820.sq (t:=359957) rfl
  have h31281 : Residue 3 5005001 31281 630779 := h15640.bit (t:=10986893) rfl
  have h62562 : Residue 3 5005001 62562 4587345 := h31281.sq (t:=79496) rfl
  have h125125 : Residue 3 5005001 125125 1713451 := h62562.bit (t:=12613624) rfl
  have h250250 : Residue 3 5005001 250250 762805 := h125125.sq (t:=586596) rfl
  have h500500 : Residue 3 5005001 500500 61767 := h250250.sq (t:=116258) rfl
  have h1001000 : Residue 3 5005001 1001000 1351527 := h500500.sq (t:=762) rfl
  have f5 : Tests 3 5005001 5005000 5 := Tests.leaf five_prime.arith (t:=1001000) rfl
    (h1001000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 3 5005001 5 243 := h2.bit (t:=0) rfl
  have h10 : Residue 3 5005001 10 59049 := h5.sq (t:=0) rfl
  have h21 : Residue 3 5005001 21 4906114 := h10.bit (t:=2089) rfl
  have h43 : Residue 3 5005001 43 1605446 := h21.bit (t:=14427542) rfl
  have h87 : Residue 3 5005001 87 4391820 := h43.bit (t:=1544928) rfl
  have h174 : Residue 3 5005001 174 248638 := h87.sq (t:=3853762) rfl
  have h349 : Residue 3 5005001 349 2253077 := h174.bit (t:=37055) rfl
  have h698 : Residue 3 5005001 698 3673673 := h349.sq (t:=1014256) rfl
  have h1396 : Residue 3 5005001 1396 3229452 := h698.sq (t:=2696477) rfl
  have h2792 : Residue 3 5005001 2792 4201517 := h1396.sq (t:=2083787) rfl
  have h5585 : Residue 3 5005001 5585 4407804 := h2792.bit (t:=10581063) rfl
  have h11171 : Residue 3 5005001 11171 3696655 := h5585.bit (t:=11645593) rfl
  have h22343 : Residue 3 5005001 22343 1566113 := h11171.bit (t:=8190962) rfl
  have h44687 : Residue 3 5005001 44687 2541152 := h22343.bit (t:=1470155) rfl
  have h89375 : Residue 3 5005001 89375 3590712 := h44687.bit (t:=3870600) rfl
  have h178750 : Residue 3 5005001 178750 4765879 := h89375.sq (t:=2576065) rfl
  have h357500 : Residue 3 5005001 357500 2199460 := h178750.sq (t:=4538181) rfl
  have h715000 : Residue 3 5005001 715000 535042 := h357500.sq (t:=966558) rfl
  have f7 : Tests 3 5005001 5005000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=715000) rfl
    (h715000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 3 5005001 6 729 := h3.sq (t:=0) rfl
  have h13 : Residue 3 5005001 13 1594323 := h6.bit (t:=0) rfl
  have h27 : Residue 3 5005001 27 2986392 := h13.bit (t:=1523595) rfl
  have h55 : Residue 3 5005001 55 2312217 := h27.bit (t:=5345775) rfl
  have h111 : Residue 3 5005001 111 1145664 := h55.bit (t:=3204603) rfl
  have h222 : Residue 3 5005001 222 4508650 := h111.sq (t:=262246) rfl
  have h444 : Residue 3 5005001 444 3150978 := h222.sq (t:=4061522) rfl
  have h888 : Residue 3 5005001 888 1632736 := h444.sq (t:=1983748) rfl
  have h1777 : Residue 3 5005001 1777 4454191 := h888.bit (t:=1597897) rfl
  have h3554 : Residue 3 5005001 3554 3510483 := h1777.sq (t:=3963998) rfl
  have h7109 : Residue 3 5005001 7109 1763161 := h3554.bit (t:=7386706) rfl
  have h14218 : Residue 3 5005001 14218 460795 := h7109.sq (t:=621126) rfl
  have h28437 : Residue 3 5005001 28437 4613804 := h14218.bit (t:=127271) rfl
  have h56875 : Residue 3 5005001 56875 1541698 := h28437.bit (t:=12759550) rfl
  have h113750 : Residue 3 5005001 113750 2793313 := h56875.sq (t:=474891) rfl
  have h227500 : Residue 3 5005001 227500 1157009 := h113750.sq (t:=1558960) rfl
  have h455000 : Residue 3 5005001 455000 2228615 := h227500.sq (t:=267466) rfl
  have f11 : Tests 3 5005001 5005000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=455000) rfl
    (h455000.miss (by decide) (by decide) (by decide))
  have h11 : Residue 3 5005001 11 177147 := h5.bit (t:=0) rfl
  have h23 : Residue 3 5005001 23 4115018 := h11.bit (t:=18809) rfl
  have h46 : Residue 3 5005001 46 3307034 := h23.sq (t:=3383290) rfl
  have h93 : Residue 3 5005001 93 3441141 := h46.bit (t:=6555327) rfl
  have h187 : Residue 3 5005001 187 3192872 := h93.bit (t:=7097771) rfl
  have h375 : Residue 3 5005001 375 979605 := h187.bit (t:=6110547) rfl
  have h751 : Residue 3 5005001 751 1292875 := h375.bit (t:=575200) rfl
  have h1503 : Residue 3 5005001 1503 1729962 := h751.bit (t:=1001913) rfl
  have h3007 : Residue 3 5005001 3007 4440466 := h1503.bit (t:=1793866) rfl
  have h6015 : Residue 3 5005001 6015 3967647 := h3007.bit (t:=11818821) rfl
  have h12031 : Residue 3 5005001 12031 4238932 := h6015.bit (t:=9435895) rfl
  have h24062 : Residue 3 5005001 24062 320506 := h12031.sq (t:=3590118) rfl
  have h48125 : Residue 3 5005001 48125 4366536 := h24062.bit (t:=61572) rfl
  have h96250 : Residue 3 5005001 96250 244779 := h48125.sq (t:=3809517) rfl
  have h192500 : Residue 3 5005001 192500 1891870 := h96250.sq (t:=11971) rfl
  have h385000 : Residue 3 5005001 385000 786781 := h192500.sq (t:=715119) rfl
  have f13 : Tests 3 5005001 5005000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=385000) rfl
    (h385000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h5005000 (((f2.pair f2).pair (f2.pair (f5.pair f5))).pair ((f5.pair f5).pair (f7.pair (f11.pair f13))))

theorem prime_5005001 : Prime 5005001 := lucas (a:=3) (k:=5005000) (by decide) rfl ord_3_5005001_5005000

theorem test_144_5005001 : Case 720719999 Allowed 5005001 144 1 := by
  exact composite_q (nonprime (a:=5) (b:=29) (by decide) (by decide) rfl)

theorem node_144_5005000_1 : Node 720719999 26847 Allowed 144 5005000 1 :=
  leaf (major (b:=1) prime_5005001 rfl test_144_5005001)
theorem node_144_385000_13 : Node 720719999 26847 Allowed 144 385000 13 :=
  fork (r:=13) (m:=1) (a:=144) (b:=385000) Spectrum.Records.prime_13 node_1872_385000_1 node_144_5005000_1
theorem node_144_35000_143 : Node 720719999 26847 Allowed 144 35000 143 :=
  fork (r:=11) (m:=13) (a:=144) (b:=35000) Spectrum.Records.prime_11 node_1584_35000_13 node_144_385000_13
theorem node_144_5000_1001 : Node 720719999 26847 Allowed 144 5000 1001 :=
  fork (r:=7) (m:=143) (a:=144) (b:=5000) Spectrum.Records.prime_7 node_1008_5000_143 node_144_35000_143
theorem node_144_1000_5005 : Node 720719999 26847 Allowed 144 1000 5005 :=
  fork (r:=5) (m:=1001) (a:=144) (b:=1000) five_prime node_720_1000_1001 node_144_5000_1001
theorem node_144_200_25025 : Node 720719999 26847 Allowed 144 200 25025 :=
  fork (r:=5) (m:=5005) (a:=144) (b:=200) five_prime node_720_200_5005 node_144_1000_5005
theorem node_144_40_125125 : Node 720719999 26847 Allowed 144 40 125125 :=
  fork (r:=5) (m:=25025) (a:=144) (b:=40) five_prime node_720_40_25025 node_144_200_25025
theorem node_144_8_625625 : Node 720719999 26847 Allowed 144 8 625625 :=
  fork (r:=5) (m:=125125) (a:=144) (b:=8) five_prime node_720_8_125125 node_144_40_125125
theorem node_30000_24_1001 : Node 720719999 26847 Allowed 30000 24 1001 :=
  prune (by decide) (by decide)
theorem node_42000_120_143 : Node 720719999 26847 Allowed 42000 120 143 :=
  prune (by decide) (by decide)
theorem node_66000_840_13 : Node 720719999 26847 Allowed 66000 840 13 :=
  prune (by decide) (by decide)
theorem node_78000_9240_1 : Node 720719999 26847 Allowed 78000 9240 1 :=
  prune (by decide) (by decide)
theorem ord_29_120121_120120 : Order 29 120121 120120 := by
  have h0 := Residue.one 29 120121
  have h1 : Residue 29 120121 1 29 := h0.bit (t:=0) rfl
  have h3 : Residue 29 120121 3 24389 := h1.bit (t:=0) rfl
  have h7 : Residue 29 120121 7 20225 := h3.bit (t:=143604) rfl
  have h14 : Residue 29 120121 14 38620 := h7.sq (t:=3405) rfl
  have h29 : Residue 29 120121 29 97557 := h14.bit (t:=360083) rfl
  have h58 : Residue 29 120121 58 61298 := h29.sq (t:=79231) rfl
  have h117 : Residue 29 120121 117 56102 := h58.bit (t:=907134) rfl
  have h234 : Residue 29 120121 234 23962 := h117.sq (t:=26202) rfl
  have h469 : Residue 29 120121 469 92977 := h234.bit (t:=138619) rfl
  have h938 : Residue 29 120121 938 94643 := h469.sq (t:=71966) rfl
  have h1876 : Residue 29 120121 1876 114721 := h938.sq (t:=74568) rfl
  have h3753 : Residue 29 120121 3753 108281 := h1876.bit (t:=3177348) rfl
  have h7507 : Residue 29 120121 7507 7276 := h3753.bit (t:=2830633) rfl
  have h15015 : Residue 29 120121 15015 118724 := h7507.bit (t:=12780) rfl
  have h30030 : Residue 29 120121 30030 29673 := h15015.sq (t:=117343) rfl
  have h60060 : Residue 29 120121 60060 120120 := h30030.sq (t:=7329) rfl
  have h120120 : Residue 29 120121 120120 1 := h60060.sq (t:=120119) rfl
  have f2 : Tests 29 120121 120120 2 := Tests.leaf primeTwo.arith (t:=60060) rfl
    (h60060.miss (by decide) (by decide) (by decide))
  have h2 : Residue 29 120121 2 841 := h1.sq (t:=0) rfl
  have h4 : Residue 29 120121 4 106676 := h2.sq (t:=5) rfl
  have h9 : Residue 29 120121 9 72164 := h4.bit (t:=2747340) rfl
  have h19 : Residue 29 120121 19 117339 := h9.bit (t:=1257245) rfl
  have h39 : Residue 29 120121 39 60168 := h19.bit (t:=3324021) rfl
  have h78 : Residue 29 120121 78 101647 := h39.sq (t:=30137) rfl
  have h156 : Residue 29 120121 156 24915 := h78.sq (t:=86014) rfl
  have h312 : Residue 29 120121 312 92018 := h156.sq (t:=5167) rfl
  have h625 : Residue 29 120121 625 108591 := h312.bit (t:=2044205) rfl
  have h1251 : Residue 29 120121 1251 2605 := h625.bit (t:=2846864) rfl
  have h2502 : Residue 29 120121 2502 59249 := h1251.sq (t:=56) rfl
  have h5005 : Residue 29 120121 5005 88287 := h2502.bit (t:=847502) rfl
  have h10010 : Residue 29 120121 10010 62800 := h5005.sq (t:=64889) rfl
  have h20020 : Residue 29 120121 20020 27328 := h10010.sq (t:=32832) rfl
  have h40040 : Residue 29 120121 40040 27327 := h20020.sq (t:=6217) rfl
  have f3 : Tests 29 120121 120120 3 := Tests.leaf primeThree.arith (t:=40040) rfl
    (h40040.miss (by decide) (by decide) (by decide))
  have h5 : Residue 29 120121 5 90579 := h2.bit (t:=170) rfl
  have h11 : Residue 29 120121 11 28819 := h5.bit (t:=1980770) rfl
  have h23 : Residue 29 120121 23 46359 := h11.bit (t:=200510) rfl
  have h46 : Residue 29 120121 46 72070 := h23.sq (t:=17891) rfl
  have h93 : Residue 29 120121 93 91488 := h46.bit (t:=1253972) rfl
  have h187 : Residue 29 120121 187 62451 := h93.bit (t:=2020725) rfl
  have h375 : Residue 29 120121 375 43328 := h187.bit (t:=941581) rfl
  have h750 : Residue 29 120121 750 64596 := h375.sq (t:=15628) rfl
  have h1501 : Residue 29 120121 1501 1131 := h750.bit (t:=1007373) rfl
  have h3003 : Residue 29 120121 3003 98401 := h1501.bit (t:=308) rfl
  have h6006 : Residue 29 120121 6006 43233 := h3003.sq (t:=80608) rfl
  have h12012 : Residue 29 120121 12012 9529 := h6006.sq (t:=15560) rfl
  have h24024 : Residue 29 120121 24024 110486 := h12012.sq (t:=755) rfl
  have f5 : Tests 29 120121 120120 5 := Tests.leaf five_prime.arith (t:=24024) rfl
    (h24024.miss (by decide) (by decide) (by decide))
  have h8 : Residue 29 120121 8 106041 := h4.sq (t:=94735) rfl
  have h16 : Residue 29 120121 16 46750 := h8.sq (t:=93611) rfl
  have h33 : Residue 29 120121 33 67455 := h16.bit (t:=527645) rfl
  have h67 : Residue 29 120121 67 53047 := h33.bit (t:=1098518) rfl
  have h134 : Residue 29 120121 134 29663 := h67.sq (t:=23426) rfl
  have h268 : Residue 29 120121 268 7244 := h134.sq (t:=7325) rfl
  have h536 : Residue 29 120121 536 102780 := h268.sq (t:=436) rfl
  have h1072 : Residue 29 120121 1072 47418 := h536.sq (t:=87942) rfl
  have h2145 : Residue 29 120121 2145 12324 := h1072.bit (t:=542832) rfl
  have h4290 : Residue 29 120121 4290 48032 := h2145.sq (t:=1264) rfl
  have h8580 : Residue 29 120121 8580 29098 := h4290.sq (t:=19206) rfl
  have h17160 : Residue 29 120121 17160 80796 := h8580.sq (t:=7048) rfl
  have f7 : Tests 29 120121 120120 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=17160) rfl
    (h17160.miss (by decide) (by decide) (by decide))
  have h10 : Residue 29 120121 10 50699 := h5.sq (t:=68302) rfl
  have h21 : Residue 29 120121 21 62758 := h10.bit (t:=620551) rfl
  have h42 : Residue 29 120121 42 39216 := h21.sq (t:=32788) rfl
  have h85 : Residue 29 120121 85 59781 := h42.bit (t:=371283) rfl
  have h170 : Residue 29 120121 170 48090 := h85.sq (t:=29751) rfl
  have h341 : Residue 29 120121 341 117454 := h170.bit (t:=558326) rfl
  have h682 : Residue 29 120121 682 25750 := h341.sq (t:=114846) rfl
  have h1365 : Residue 29 120121 1365 83062 := h682.bit (t:=160078) rfl
  have h2730 : Residue 29 120121 2730 26088 := h1365.sq (t:=57436) rfl
  have h5460 : Residue 29 120121 5460 98279 := h2730.sq (t:=5665) rfl
  have h10920 : Residue 29 120121 10920 72473 := h5460.sq (t:=80408) rfl
  have f11 : Tests 29 120121 120120 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=10920) rfl
    (h10920.miss (by decide) (by decide) (by decide))
  have h18 : Residue 29 120121 18 37183 := h9.sq (t:=43353) rfl
  have h36 : Residue 29 120121 36 102900 := h18.sq (t:=11509) rfl
  have h72 : Residue 29 120121 72 104213 := h36.sq (t:=88147) rfl
  have h144 : Residue 29 120121 144 89638 := h72.sq (t:=90411) rfl
  have h288 : Residue 29 120121 288 77354 := h144.sq (t:=66890) rfl
  have h577 : Residue 29 120121 577 2774 := h288.bit (t:=1444590) rfl
  have h1155 : Residue 29 120121 1155 92507 := h577.bit (t:=1857) rfl
  have h2310 : Residue 29 120121 2310 4888 := h1155.sq (t:=71241) rfl
  have h4620 : Residue 29 120121 4620 108586 := h2310.sq (t:=198) rfl
  have h9240 : Residue 29 120121 9240 82278 := h4620.sq (t:=98158) rfl
  have f13 : Tests 29 120121 120120 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=9240) rfl
    (h9240.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h120120 (((f2.pair f2).pair (f2.pair f3)).pair ((f5.pair f7).pair (f11.pair f13)))

theorem prime_120121 : Prime 120121 := lucas (a:=29) (k:=120120) (by decide) rfl ord_29_120121_120120

theorem test_6000_120121 : Case 720719999 Allowed 120121 6000 1 := by
  exact composite_q (nonprime (a:=17) (b:=353) (by decide) (by decide) rfl)

theorem node_6000_120120_1 : Node 720719999 26847 Allowed 6000 120120 1 :=
  leaf (major (b:=1) prime_120121 rfl test_6000_120121)
theorem node_6000_9240_13 : Node 720719999 26847 Allowed 6000 9240 13 :=
  fork (r:=13) (m:=1) (a:=6000) (b:=9240) Spectrum.Records.prime_13 node_78000_9240_1 node_6000_120120_1
theorem node_6000_840_143 : Node 720719999 26847 Allowed 6000 840 143 :=
  fork (r:=11) (m:=13) (a:=6000) (b:=840) Spectrum.Records.prime_11 node_66000_840_13 node_6000_9240_13
theorem node_6000_120_1001 : Node 720719999 26847 Allowed 6000 120 1001 :=
  fork (r:=7) (m:=143) (a:=6000) (b:=120) Spectrum.Records.prime_7 node_42000_120_143 node_6000_840_143
theorem node_6000_24_5005 : Node 720719999 26847 Allowed 6000 24 5005 :=
  fork (r:=5) (m:=1001) (a:=6000) (b:=24) five_prime node_30000_24_1001 node_6000_120_1001
theorem node_92400_600_13 : Node 720719999 26847 Allowed 92400 600 13 :=
  prune (by decide) (by decide)
theorem node_109200_6600_1 : Node 720719999 26847 Allowed 109200 6600 1 :=
  prune (by decide) (by decide)
theorem node_8400_85800_1 : Node 720719999 26847 Allowed 8400 85800 1 :=
  leaf (split_factor (a:=239) (b:=359) (tiny (r:=239) (by decide) (by decide)) (tiny (r:=359) (by decide) (by decide)))
theorem node_8400_6600_13 : Node 720719999 26847 Allowed 8400 6600 13 :=
  fork (r:=13) (m:=1) (a:=8400) (b:=6600) Spectrum.Records.prime_13 node_109200_6600_1 node_8400_85800_1
theorem node_8400_600_143 : Node 720719999 26847 Allowed 8400 600 143 :=
  fork (r:=11) (m:=13) (a:=8400) (b:=600) Spectrum.Records.prime_11 node_92400_600_13 node_8400_6600_13
theorem node_171600_4200_1 : Node 720719999 26847 Allowed 171600 4200 1 :=
  prune (by decide) (by decide)
theorem ord_22_54601_54600 : Order 22 54601 54600 := by
  have h0 := Residue.one 22 54601
  have h1 : Residue 22 54601 1 22 := h0.bit (t:=0) rfl
  have h3 : Residue 22 54601 3 10648 := h1.bit (t:=0) rfl
  have h6 : Residue 22 54601 6 28228 := h3.sq (t:=2076) rfl
  have h13 : Residue 22 54601 13 6391 := h6.bit (t:=321057) rfl
  have h26 : Residue 22 54601 26 3333 := h13.sq (t:=748) rfl
  have h53 : Residue 22 54601 53 1482 := h26.bit (t:=4476) rfl
  have h106 : Residue 22 54601 106 12284 := h53.sq (t:=40) rfl
  have h213 : Residue 22 54601 213 40233 := h106.bit (t:=60799) rfl
  have h426 : Residue 22 54601 426 47644 := h213.sq (t:=29645) rfl
  have h853 : Residue 22 54601 853 22577 := h426.bit (t:=914615) rfl
  have h1706 : Residue 22 54601 1706 20594 := h853.sq (t:=9335) rfl
  have h3412 : Residue 22 54601 3412 26869 := h1706.sq (t:=7767) rfl
  have h6825 : Residue 22 54601 6825 28455 := h3412.bit (t:=290887) rfl
  have h13650 : Residue 22 54601 13650 8796 := h6825.sq (t:=14829) rfl
  have h27300 : Residue 22 54601 27300 54600 := h13650.sq (t:=1416) rfl
  have h54600 : Residue 22 54601 54600 1 := h27300.sq (t:=54599) rfl
  have f2 : Tests 22 54601 54600 2 := Tests.leaf primeTwo.arith (t:=27300) rfl
    (h27300.miss (by decide) (by decide) (by decide))
  have h2 : Residue 22 54601 2 484 := h1.sq (t:=0) rfl
  have h4 : Residue 22 54601 4 15852 := h2.sq (t:=4) rfl
  have h8 : Residue 22 54601 8 12102 := h4.sq (t:=4602) rfl
  have h17 : Residue 22 54601 17 25277 := h8.bit (t:=59011) rfl
  have h35 : Residue 22 54601 35 15800 := h17.bit (t:=257438) rfl
  have h71 : Residue 22 54601 71 38415 := h35.bit (t:=100585) rfl
  have h142 : Residue 22 54601 142 10998 := h71.sq (t:=27027) rfl
  have h284 : Residue 22 54601 284 14789 := h142.sq (t:=2215) rfl
  have h568 : Residue 22 54601 568 37516 := h284.sq (t:=4005) rfl
  have h1137 : Residue 22 54601 1137 6138 := h568.bit (t:=567094) rfl
  have h2275 : Residue 22 54601 2275 7788 := h1137.bit (t:=15180) rfl
  have h4550 : Residue 22 54601 4550 45834 := h2275.sq (t:=1110) rfl
  have h9100 : Residue 22 54601 9100 36682 := h4550.sq (t:=38474) rfl
  have h18200 : Residue 22 54601 18200 36681 := h9100.sq (t:=24643) rfl
  have f3 : Tests 22 54601 54600 3 := Tests.leaf primeThree.arith (t:=18200) rfl
    (h18200.miss (by decide) (by decide) (by decide))
  have h5 : Residue 22 54601 5 21138 := h2.bit (t:=94) rfl
  have h10 : Residue 22 54601 10 15061 := h5.sq (t:=8183) rfl
  have h21 : Residue 22 54601 21 28866 := h10.bit (t:=91396) rfl
  have h42 : Residue 22 54601 42 34696 := h21.sq (t:=15260) rfl
  have h85 : Residue 22 54601 85 40309 := h42.bit (t:=485043) rfl
  have h170 : Residue 22 54601 170 53524 := h85.sq (t:=29757) rfl
  have h341 : Residue 22 54601 341 19771 := h170.bit (t:=1154301) rfl
  have h682 : Residue 22 54601 682 3882 := h341.sq (t:=7159) rfl
  have h1365 : Residue 22 54601 1365 1056 := h682.bit (t:=6072) rfl
  have h2730 : Residue 22 54601 2730 23116 := h1365.sq (t:=20) rfl
  have h5460 : Residue 22 54601 5460 24070 := h2730.sq (t:=9786) rfl
  have h10920 : Residue 22 54601 10920 48290 := h5460.sq (t:=10610) rfl
  have f5 : Tests 22 54601 54600 5 := Tests.leaf five_prime.arith (t:=10920) rfl
    (h10920.miss (by decide) (by decide) (by decide))
  have h7 : Residue 22 54601 7 20405 := h3.bit (t:=45683) rfl
  have h15 : Residue 22 54601 15 35588 := h7.bit (t:=167762) rfl
  have h30 : Residue 22 54601 30 35549 := h15.sq (t:=23195) rfl
  have h60 : Residue 22 54601 60 45857 := h30.sq (t:=23144) rfl
  have h121 : Residue 22 54601 121 27386 := h60.bit (t:=847292) rfl
  have h243 : Residue 22 54601 243 24323 := h121.bit (t:=302189) rfl
  have h487 : Residue 22 54601 487 33666 := h243.bit (t:=238372) rfl
  have h975 : Residue 22 54601 975 42360 := h487.bit (t:=456672) rfl
  have h1950 : Residue 22 54601 1950 16937 := h975.sq (t:=32863) rfl
  have h3900 : Residue 22 54601 3900 42916 := h1950.sq (t:=5253) rfl
  have h7800 : Residue 22 54601 7800 36725 := h3900.sq (t:=33731) rfl
  have f7 : Tests 22 54601 54600 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=7800) rfl
    (h7800.miss (by decide) (by decide) (by decide))
  have h16 : Residue 22 54601 16 18522 := h8.sq (t:=2682) rfl
  have h32 : Residue 22 54601 32 6401 := h16.sq (t:=6283) rfl
  have h65 : Residue 22 54601 65 48314 := h32.bit (t:=16508) rfl
  have h131 : Residue 22 54601 131 4592 := h65.bit (t:=940520) rfl
  have h262 : Residue 22 54601 262 10478 := h131.sq (t:=386) rfl
  have h525 : Residue 22 54601 525 16812 := h262.bit (t:=44236) rfl
  have h1050 : Residue 22 54601 1050 28568 := h525.sq (t:=5176) rfl
  have h2100 : Residue 22 54601 2100 9477 := h1050.sq (t:=14947) rfl
  have h4200 : Residue 22 54601 4200 49485 := h2100.sq (t:=1644) rfl
  have f13 : Tests 22 54601 54600 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=4200) rfl
    (h4200.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h54600 (((f2.pair f2).pair (f2.pair f3)).pair ((f5.pair f5).pair (f7.pair f13)))

theorem prime_54601 : Prime 54601 := lucas (a:=22) (k:=54600) (by decide) rfl ord_22_54601_54600

theorem test_13200_54601 : Case 720719999 Allowed 54601 13200 1 := by
  exact composite_q (nonprime (a:=43) (b:=307) (by decide) (by decide) rfl)

theorem node_13200_54600_1 : Node 720719999 26847 Allowed 13200 54600 1 :=
  leaf (major (b:=1) prime_54601 rfl test_13200_54601)
theorem node_13200_4200_13 : Node 720719999 26847 Allowed 13200 4200 13 :=
  fork (r:=13) (m:=1) (a:=13200) (b:=4200) Spectrum.Records.prime_13 node_171600_4200_1 node_13200_54600_1
theorem node_15600_46200_1 : Node 720719999 26847 Allowed 15600 46200 1 :=
  leaf (split_factor (a:=47) (b:=983) (tiny (r:=47) (by decide) (by decide)) (tiny (r:=983) (by decide) (by decide)))
theorem ord_37_600601_600600 : Order 37 600601 600600 := by
  have h0 := Residue.one 37 600601
  have h1 : Residue 37 600601 1 37 := h0.bit (t:=0) rfl
  have h2 : Residue 37 600601 2 1369 := h1.sq (t:=0) rfl
  have h4 : Residue 37 600601 4 72358 := h2.sq (t:=3) rfl
  have h9 : Residue 37 600601 9 517725 := h4.bit (t:=322543) rfl
  have h18 : Residue 37 600601 18 558941 := h9.sq (t:=446284) rfl
  have h36 : Residue 37 600601 36 419311 := h18.sq (t:=520170) rfl
  have h73 : Residue 37 600601 73 319788 := h36.bit (t:=10831489) rfl
  have h146 : Residue 37 600601 146 32674 := h73.sq (t:=170270) rfl
  have h293 : Residue 37 600601 293 513644 := h146.bit (t:=65768) rfl
  have h586 : Residue 37 600601 586 553860 := h293.sq (t:=439276) rfl
  have h1173 : Residue 37 600601 1173 392008 := h586.bit (t:=18897992) rfl
  have h2346 : Residue 37 600601 2346 500204 := h1173.sq (t:=255860) rfl
  have h4692 : Residue 37 600601 4692 271627 := h2346.sq (t:=416589) rfl
  have h9384 : Residue 37 600601 9384 397284 := h4692.sq (t:=122845) rfl
  have h18768 : Residue 37 600601 18768 237462 := h9384.sq (t:=262794) rfl
  have h37537 : Residue 37 600601 37537 504436 := h18768.bit (t:=3473792) rfl
  have h75075 : Residue 37 600601 75075 375221 := h37537.bit (t:=15675731) rfl
  have h150150 : Residue 37 600601 150150 314825 := h75075.sq (t:=234416) rfl
  have h300300 : Residue 37 600601 300300 600600 := h150150.sq (t:=165025) rfl
  have h600600 : Residue 37 600601 600600 1 := h300300.sq (t:=600599) rfl
  have f2 : Tests 37 600601 600600 2 := Tests.leaf primeTwo.arith (t:=300300) rfl
    (h300300.miss (by decide) (by decide) (by decide))
  have h3 : Residue 37 600601 3 50653 := h1.bit (t:=0) rfl
  have h6 : Residue 37 600601 6 559538 := h3.sq (t:=4271) rfl
  have h12 : Residue 37 600601 12 282962 := h6.sq (t:=521282) rfl
  have h24 : Residue 37 600601 24 172932 := h12.sq (t:=133312) rfl
  have h48 : Residue 37 600601 48 351632 := h24.sq (t:=49792) rfl
  have h97 : Residue 37 600601 97 40139 := h48.bit (t:=7617149) rfl
  have h195 : Residue 37 600601 195 103223 := h97.bit (t:=99254) rfl
  have h391 : Residue 37 600601 391 49573 := h195.bit (t:=656400) rfl
  have h782 : Residue 37 600601 782 423638 := h391.sq (t:=4091) rfl
  have h1564 : Residue 37 600601 1564 567229 := h782.sq (t:=298815) rfl
  have h3128 : Residue 37 600601 3128 176130 := h1564.sq (t:=535711) rfl
  have h6256 : Residue 37 600601 6256 134649 := h3128.sq (t:=51651) rfl
  have h12512 : Residue 37 600601 12512 10814 := h6256.sq (t:=30187) rfl
  have h25025 : Residue 37 600601 25025 146448 := h12512.bit (t:=7204) rfl
  have h50050 : Residue 37 600601 50050 155595 := h25025.sq (t:=35709) rfl
  have h100100 : Residue 37 600601 100100 178316 := h50050.sq (t:=40309) rfl
  have h200200 : Residue 37 600601 200200 178315 := h100100.sq (t:=52941) rfl
  have f3 : Tests 37 600601 600600 3 := Tests.leaf primeThree.arith (t:=200200) rfl
    (h200200.miss (by decide) (by decide) (by decide))
  have h7 : Residue 37 600601 7 282472 := h3.bit (t:=158061) rfl
  have h14 : Residue 37 600601 14 587934 := h7.sq (t:=132850) rfl
  have h29 : Residue 37 600601 29 416609 := h14.bit (t:=21294763) rfl
  have h58 : Residue 37 600601 58 180699 := h29.sq (t:=288982) rfl
  have h117 : Residue 37 600601 117 26904 := h58.bit (t:=2011533) rfl
  have h234 : Residue 37 600601 234 101011 := h117.sq (t:=1205) rfl
  have h469 : Residue 37 600601 469 48508 := h234.bit (t:=628569) rfl
  have h938 : Residue 37 600601 938 471947 := h469.sq (t:=3917) rfl
  have h1876 : Residue 37 600601 1876 489358 := h938.sq (t:=370851) rfl
  have h3753 : Residue 37 600601 3753 407852 := h1876.bit (t:=14752616) rfl
  have h7507 : Residue 37 600601 7507 205479 := h3753.bit (t:=10247569) rfl
  have h15015 : Residue 37 600601 15015 81656 := h7507.bit (t:=2601061) rfl
  have h30030 : Residue 37 600601 30030 430635 := h15015.sq (t:=11101) rfl
  have h60060 : Residue 37 600601 60060 133657 := h30030.sq (t:=308768) rfl
  have h120120 : Residue 37 600601 120120 518106 := h60060.sq (t:=29743) rfl
  have f5 : Tests 37 600601 600600 5 := Tests.leaf five_prime.arith (t:=120120) rfl
    (h120120.miss (by decide) (by decide) (by decide))
  have h5 : Residue 37 600601 5 274842 := h2.bit (t:=115) rfl
  have h10 : Residue 37 600601 10 537194 := h5.sq (t:=125770) rfl
  have h20 : Residue 37 600601 20 24555 := h10.sq (t:=480481) rfl
  have h41 : Residue 37 600601 41 353381 := h20.bit (t:=37144) rfl
  have h83 : Residue 37 600601 83 92645 := h41.bit (t:=7693112) rfl
  have h167 : Residue 37 600601 167 167564 := h83.bit (t:=528761) rfl
  have h335 : Residue 37 600601 335 116827 := h167.bit (t:=1729725) rfl
  have h670 : Residue 37 600601 670 490805 := h335.sq (t:=22724) rfl
  have h1340 : Residue 37 600601 1340 498945 := h670.sq (t:=401080) rfl
  have h2681 : Residue 37 600601 2681 56610 := h1340.bit (t:=15336315) rfl
  have h5362 : Residue 37 600601 5362 485765 := h2681.sq (t:=5335) rfl
  have h10725 : Residue 37 600601 10725 300949 := h5362.bit (t:=14536776) rfl
  have h21450 : Residue 37 600601 21450 270402 := h10725.sq (t:=150799) rfl
  have h42900 : Residue 37 600601 42900 75864 := h21450.sq (t:=121740) rfl
  have h85800 : Residue 37 600601 85800 387714 := h42900.sq (t:=9582) rfl
  have f7 : Tests 37 600601 600600 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=85800) rfl
    (h85800.miss (by decide) (by decide) (by decide))
  have h13 : Residue 37 600601 13 259377 := h6.bit (t:=19287451) rfl
  have h26 : Residue 37 600601 26 107114 := h13.sq (t:=112015) rfl
  have h53 : Residue 37 600601 53 535234 := h26.bit (t:=706818) rfl
  have h106 : Residue 37 600601 106 169175 := h53.sq (t:=476981) rfl
  have h213 : Residue 37 600601 213 32980 := h106.bit (t:=1763145) rfl
  have h426 : Residue 37 600601 426 592590 := h213.sq (t:=1810) rfl
  have h853 : Residue 37 600601 853 340724 := h426.bit (t:=21633376) rfl
  have h1706 : Residue 37 600601 1706 274482 := h853.sq (t:=193294) rfl
  have h3412 : Residue 37 600601 3412 378283 := h1706.sq (t:=125441) rfl
  have h6825 : Residue 37 600601 6825 94945 := h3412.bit (t:=8815548) rfl
  have h13650 : Residue 37 600601 13650 132616 := h6825.sq (t:=15009) rfl
  have h27300 : Residue 37 600601 27300 204974 := h13650.sq (t:=29282) rfl
  have h54600 : Residue 37 600601 54600 498923 := h27300.sq (t:=69953) rfl
  have f11 : Tests 37 600601 600600 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=54600) rfl
    (h54600.miss (by decide) (by decide) (by decide))
  have h11 : Residue 37 600601 11 56345 := h5.bit (t:=4653523) rfl
  have h22 : Residue 37 600601 22 582740 := h11.sq (t:=5285) rfl
  have h45 : Residue 37 600601 45 556025 := h22.bit (t:=20920175) rfl
  have h90 : Residue 37 600601 90 231668 := h45.sq (t:=514757) rfl
  have h180 : Residue 37 600601 180 356864 := h90.sq (t:=89360) rfl
  have h360 : Residue 37 600601 360 478456 := h180.sq (t:=212040) rfl
  have h721 : Residue 37 600601 721 53416 := h360.bit (t:=14102616) rfl
  have h1443 : Residue 37 600601 1443 314297 := h721.bit (t:=175775) rfl
  have h2887 : Residue 37 600601 2887 171435 := h1443.bit (t:=6085498) rfl
  have h5775 : Residue 37 600601 5775 140558 := h2887.bit (t:=1810567) rfl
  have h11550 : Residue 37 600601 11550 382070 := h5775.sq (t:=32894) rfl
  have h23100 : Residue 37 600601 23100 210648 := h11550.sq (t:=243052) rfl
  have h46200 : Residue 37 600601 46200 178024 := h23100.sq (t:=73880) rfl
  have f13 : Tests 37 600601 600600 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=46200) rfl
    (h46200.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h600600 (((f2.pair f2).pair (f2.pair f3)).pair ((f5.pair f5).pair (f7.pair (f11.pair f13))))

theorem prime_600601 : Prime 600601 := lucas (a:=37) (k:=600600) (by decide) rfl ord_37_600601_600600

theorem test_1200_600601 : Case 720719999 Allowed 600601 1200 1 := by
  have h0 := Residue.one 1201 360721561201
  have h1 : Residue 1201 360721561201 1 1201 := h0.bit (t:=0) rfl
  have h3 : Residue 1201 360721561201 3 1732323601 := h1.bit (t:=0) rfl
  have h6 : Residue 1201 360721561201 6 306748668318 := h3.sq (t:=8319283) rfl
  have h13 : Residue 1201 360721561201 13 3902944898 := h6.bit (t:=313282602201826) rfl
  have h27 : Residue 1201 360721561201 27 21372342373 := h13.bit (t:=50717255631) rfl
  have h55 : Residue 1201 360721561201 55 257043092176 := h27.bit (t:=1520810670153) rfl
  have h111 : Residue 1201 360721561201 111 309734001092 := h55.bit (t:=219979788204284) rfl
  have h223 : Residue 1201 360721561201 223 216317566266 := h111.bit (t:=319410119225398) rfl
  have h447 : Residue 1201 360721561201 447 324620253507 := h223.bit (t:=155795346617649) rfl
  have h895 : Residue 1201 360721561201 895 184099119758 := h447.bit (t:=350850524908891) rfl
  have h1791 : Residue 1201 360721561201 1791 292440657641 := h895.bit (t:=112842923570123) rfl
  have h3583 : Residue 1201 360721561201 3583 234765815597 := h1791.bit (t:=284738641865684) rfl
  have h7166 : Residue 1201 360721561201 7166 238678671534 := h3583.sq (t:=152790944875) rfl
  have h14333 : Residue 1201 360721561201 14333 163105793320 := h7166.bit (t:=189669775143836) rfl
  have h28667 : Residue 1201 360721561201 28667 258401479857 := h14333.bit (t:=88574697810943) rfl
  have h57335 : Residue 1201 360721561201 57335 311657203510 := h28667.bit (t:=222310972508939) rfl
  have h114670 : Residue 1201 360721561201 114670 150169288478 := h57335.sq (t:=269266445222) rfl
  have h229340 : Residue 1201 360721561201 229340 80984953557 := h114670.sq (t:=62515850527) rfl
  have h458680 : Residue 1201 360721561201 458680 184603037743 := h229340.sq (t:=18181787306) rfl
  have h917360 : Residue 1201 360721561201 917360 231173670845 := h458680.sq (t:=94472538404) rfl
  have h1834721 : Residue 1201 360721561201 1834721 228015329361 := h917360.bit (t:=177929371237864) rfl
  have h3669443 : Residue 1201 360721561201 3669443 125603974098 := h1834721.bit (t:=173100768611823) rfl
  have h7338886 : Residue 1201 360721561201 7338886 159729062859 := h3669443.sq (t:=43735556745) rfl
  have h14677773 : Residue 1201 360721561201 14677773 107140880496 := h7338886.bit (t:=84945190128585) rfl
  have h29355546 : Residue 1201 360721561201 29355546 200626960674 := h14677773.sq (t:=31822794942) rfl
  have h58711093 : Residue 1201 360721561201 58711093 89599178799 := h29355546.bit (t:=134013791234277) rfl
  have h117422187 : Residue 1201 360721561201 117422187 350260167294 := h58711093.bit (t:=26728769387907) rfl
  have h234844375 : Residue 1201 360721561201 234844375 355289843942 := h117422187.bit (t:=408462703048894) rfl
  have h469688750 : Residue 1201 360721561201 469688750 259781671505 := h234844375.sq (t:=349939917059) rfl
  have h939377501 : Residue 1201 360721561201 939377501 199117980561 := h469688750.bit (t:=224692159977664) rfl
  have h1878755003 : Residue 1201 360721561201 1878755003 33504624637 := h939377501.bit (t:=132005450494484) rfl
  have h3757510006 : Residue 1201 360721561201 3757510006 143666994967 := h1878755003.sq (t:=3111984402) rfl
  have h7515020012 : Residue 1201 360721561201 7515020012 77489275257 := h3757510006.sq (t:=57219217432) rfl
  have h15030040025 : Residue 1201 360721561201 15030040025 277080890119 := h7515020012.bit (t:=19991901508730) rfl
  have h30060080050 : Residue 1201 360721561201 30060080050 337162100599 := h15030040025.sq (t:=212834019162) rfl
  have h60120160100 : Residue 1201 360721561201 60120160100 360721561200 := h30060080050.sq (t:=315141356401) rfl
  have h120240320200 : Residue 1201 360721561201 120240320200 1 := h60120160100.sq (t:=360721561199) rfl
  exact early_square (a:=600600) (i:=120240320200) (q:=1201) (m:=360721561201) (by decide) rfl (by decide) rfl rfl h120240320200

theorem node_1200_600600_1 : Node 720719999 26847 Allowed 1200 600600 1 :=
  leaf (major (b:=1) prime_600601 rfl test_1200_600601)
theorem node_1200_46200_13 : Node 720719999 26847 Allowed 1200 46200 13 :=
  fork (r:=13) (m:=1) (a:=1200) (b:=46200) Spectrum.Records.prime_13 node_15600_46200_1 node_1200_600600_1
theorem node_1200_4200_143 : Node 720719999 26847 Allowed 1200 4200 143 :=
  fork (r:=11) (m:=13) (a:=1200) (b:=4200) Spectrum.Records.prime_11 node_13200_4200_13 node_1200_46200_13
theorem node_1200_600_1001 : Node 720719999 26847 Allowed 1200 600 1001 :=
  fork (r:=7) (m:=143) (a:=1200) (b:=600) Spectrum.Records.prime_7 node_8400_600_143 node_1200_4200_143
theorem node_1200_120_5005 : Node 720719999 26847 Allowed 1200 120 5005 :=
  fork (r:=5) (m:=1001) (a:=1200) (b:=120) five_prime node_6000_120_1001 node_1200_600_1001
theorem node_1200_24_25025 : Node 720719999 26847 Allowed 1200 24 25025 :=
  fork (r:=5) (m:=5005) (a:=1200) (b:=24) five_prime node_6000_24_5005 node_1200_120_5005
theorem node_240240_3000_1 : Node 720719999 26847 Allowed 240240 3000 1 :=
  prune (by decide) (by decide)
theorem node_18480_39000_1 : Node 720719999 26847 Allowed 18480 39000 1 :=
  leaf (split_factor (a:=43) (b:=907) (tiny (r:=43) (by decide) (by decide)) (tiny (r:=907) (by decide) (by decide)))
theorem node_18480_3000_13 : Node 720719999 26847 Allowed 18480 3000 13 :=
  fork (r:=13) (m:=1) (a:=18480) (b:=3000) Spectrum.Records.prime_13 node_240240_3000_1 node_18480_39000_1
theorem node_21840_33000_1 : Node 720719999 26847 Allowed 21840 33000 1 :=
  leaf (split_factor (a:=61) (b:=541) (tiny (r:=61) (by decide) (by decide)) (tiny (r:=541) (by decide) (by decide)))
theorem node_1680_429000_1 : Node 720719999 26847 Allowed 1680 429000 1 :=
  leaf (split_factor (a:=1273) (b:=337) (tiny (r:=1273) (by decide) (by decide)) (tiny (r:=337) (by decide) (by decide)))
theorem node_1680_33000_13 : Node 720719999 26847 Allowed 1680 33000 13 :=
  fork (r:=13) (m:=1) (a:=1680) (b:=33000) Spectrum.Records.prime_13 node_21840_33000_1 node_1680_429000_1
theorem node_1680_3000_143 : Node 720719999 26847 Allowed 1680 3000 143 :=
  fork (r:=11) (m:=13) (a:=1680) (b:=3000) Spectrum.Records.prime_11 node_18480_3000_13 node_1680_33000_13
theorem node_34320_21000_1 : Node 720719999 26847 Allowed 34320 21000 1 :=
  prune (by decide) (by decide)
theorem ord_46_273001_273000 : Order 46 273001 273000 := by
  have h0 := Residue.one 46 273001
  have h1 : Residue 46 273001 1 46 := h0.bit (t:=0) rfl
  have h2 : Residue 46 273001 2 2116 := h1.sq (t:=0) rfl
  have h4 : Residue 46 273001 4 109440 := h2.sq (t:=16) rfl
  have h8 : Residue 46 273001 8 13728 := h4.sq (t:=43872) rfl
  have h16 : Residue 46 273001 16 87294 := h8.sq (t:=690) rfl
  have h33 : Residue 46 273001 33 52064 := h16.bit (t:=1283992) rfl
  have h66 : Residue 46 273001 66 33167 := h33.sq (t:=9929) rfl
  have h133 : Residue 46 273001 133 194539 := h66.bit (t:=185355) rfl
  have h266 : Residue 46 273001 266 112894 := h133.sq (t:=138627) rfl
  have h533 : Residue 46 273001 533 163346 := h266.bit (t:=2147510) rfl
  have h1066 : Residue 46 273001 1066 162981 := h533.sq (t:=97735) rfl
  have h2132 : Residue 46 273001 2132 82062 := h1066.sq (t:=97299) rfl
  have h4265 : Residue 46 273001 4265 127133 := h2132.bit (t:=1134691) rfl
  have h8531 : Residue 46 273001 8531 46302 := h4265.bit (t:=2723392) rfl
  have h17062 : Residue 46 273001 17062 271352 := h8531.sq (t:=7852) rfl
  have h34125 : Residue 46 273001 34125 48788 := h17062.bit (t:=12406796) rfl
  have h68250 : Residue 46 273001 68250 246226 := h34125.sq (t:=8718) rfl
  have h136500 : Residue 46 273001 136500 273000 := h68250.sq (t:=222076) rfl
  have h273000 : Residue 46 273001 273000 1 := h136500.sq (t:=272999) rfl
  have f2 : Tests 46 273001 273000 2 := Tests.leaf primeTwo.arith (t:=136500) rfl
    (h136500.miss (by decide) (by decide) (by decide))
  have h5 : Residue 46 273001 5 120222 := h2.bit (t:=754) rfl
  have h11 : Residue 46 273001 11 161714 := h5.bit (t:=2435350) rfl
  have h22 : Residue 46 273001 22 106004 := h11.sq (t:=95792) rfl
  have h44 : Residue 46 273001 44 126856 := h22.sq (t:=41160) rfl
  have h88 : Residue 46 273001 88 127790 := h44.sq (t:=58946) rfl
  have h177 : Residue 46 273001 177 240988 := h88.bit (t:=2751612) rfl
  have h355 : Residue 46 273001 355 194093 := h177.bit (t:=9785531) rfl
  have h710 : Residue 46 273001 710 138657 := h355.sq (t:=137992) rfl
  have h1421 : Residue 46 273001 1421 26360 := h710.bit (t:=3239494) rfl
  have h2843 : Residue 46 273001 2843 124520 := h1421.bit (t:=117080) rfl
  have h5687 : Residue 46 273001 5687 96807 := h2843.bit (t:=2612593) rfl
  have h11375 : Residue 46 273001 11375 232364 := h5687.bit (t:=1579090) rfl
  have h22750 : Residue 46 273001 22750 255721 := h11375.sq (t:=197775) rfl
  have h45500 : Residue 46 273001 45500 208307 := h22750.sq (t:=239534) rfl
  have h91000 : Residue 46 273001 91000 208306 := h45500.sq (t:=158943) rfl
  have f3 : Tests 46 273001 273000 3 := Tests.leaf primeThree.arith (t:=91000) rfl
    (h91000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 46 273001 3 97336 := h1.bit (t:=0) rfl
  have h6 : Residue 46 273001 6 70192 := h3.sq (t:=34704) rfl
  have h13 : Residue 46 273001 13 116571 := h6.bit (t:=830173) rfl
  have h26 : Residue 46 273001 26 173266 := h13.sq (t:=49775) rfl
  have h53 : Residue 46 273001 53 266294 := h26.bit (t:=5058482) rfl
  have h106 : Residue 46 273001 106 211685 := h53.sq (t:=259751) rfl
  have h213 : Residue 46 273001 213 35884 := h106.bit (t:=7550466) rfl
  have h426 : Residue 46 273001 426 188740 := h213.sq (t:=4716) rfl
  have h853 : Residue 46 273001 853 131248 := h426.bit (t:=6002352) rfl
  have h1706 : Residue 46 273001 1706 220406 := h853.sq (t:=63098) rfl
  have h3412 : Residue 46 273001 3412 187893 := h1706.sq (t:=177943) rfl
  have h6825 : Residue 46 273001 6825 106054 := h3412.bit (t:=5948600) rfl
  have h13650 : Residue 46 273001 13650 82717 := h6825.sq (t:=41199) rfl
  have h27300 : Residue 46 273001 27300 151027 := h13650.sq (t:=25062) rfl
  have h54600 : Residue 46 273001 54600 194180 := h27300.sq (t:=83549) rfl
  have f5 : Tests 46 273001 273000 5 := Tests.leaf five_prime.arith (t:=54600) rfl
    (h54600.miss (by decide) (by decide) (by decide))
  have h9 : Residue 46 273001 9 85486 := h4.bit (t:=2018114) rfl
  have h19 : Residue 46 273001 19 238661 := h9.bit (t:=1231355) rfl
  have h38 : Residue 46 273001 38 144281 := h19.sq (t:=208640) rfl
  have h76 : Residue 46 273001 76 134709 := h38.sq (t:=76252) rfl
  have h152 : Residue 46 273001 152 138211 := h76.sq (t:=66470) rfl
  have h304 : Residue 46 273001 304 127550 := h152.sq (t:=69971) rfl
  have h609 : Residue 46 273001 609 22713 := h304.bit (t:=2741287) rfl
  have h1218 : Residue 46 273001 1218 181480 := h609.sq (t:=1889) rfl
  have h2437 : Residue 46 273001 2437 63935 := h1218.bit (t:=5549465) rfl
  have h4875 : Residue 46 273001 4875 213586 := h2437.bit (t:=688764) rfl
  have h9750 : Residue 46 273001 9750 239295 := h4875.sq (t:=167101) rfl
  have h19500 : Residue 46 273001 19500 137275 := h9750.sq (t:=209750) rfl
  have h39000 : Residue 46 273001 39000 258599 := h19500.sq (t:=69026) rfl
  have f7 : Tests 46 273001 273000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=39000) rfl
    (h39000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 46 273001 10 110342 := h5.sq (t:=52942) rfl
  have h20 : Residue 46 273001 20 58366 := h10.sq (t:=44598) rfl
  have h41 : Residue 46 273001 41 17974 := h20.bit (t:=574002) rfl
  have h82 : Residue 46 273001 82 104493 := h41.sq (t:=1183) rfl
  have h164 : Residue 46 273001 164 112054 := h82.sq (t:=39995) rfl
  have h328 : Residue 46 273001 328 236924 := h164.sq (t:=45992) rfl
  have h656 : Residue 46 273001 656 154162 := h328.sq (t:=205614) rfl
  have h1312 : Residue 46 273001 1312 93190 := h656.sq (t:=87054) rfl
  have h2625 : Residue 46 273001 2625 29304 := h1312.bit (t:=1463296) rfl
  have h5250 : Residue 46 273001 5250 136271 := h2625.sq (t:=3145) rfl
  have h10500 : Residue 46 273001 10500 257421 := h5250.sq (t:=68020) rfl
  have h21000 : Residue 46 273001 21000 38511 := h10500.sq (t:=242730) rfl
  have f13 : Tests 46 273001 273000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=21000) rfl
    (h21000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h273000 (((f2.pair f2).pair (f2.pair f3)).pair ((f5.pair f5).pair (f5.pair (f7.pair f13))))

theorem prime_273001 : Prime 273001 := lucas (a:=46) (k:=273000) (by decide) rfl ord_46_273001_273000

theorem test_2640_273001 : Case 720719999 Allowed 273001 2640 1 := by
  exact composite_q (nonprime (a:=19) (b:=139) (by decide) (by decide) rfl)

theorem node_2640_273000_1 : Node 720719999 26847 Allowed 2640 273000 1 :=
  leaf (major (b:=1) prime_273001 rfl test_2640_273001)
theorem node_2640_21000_13 : Node 720719999 26847 Allowed 2640 21000 13 :=
  fork (r:=13) (m:=1) (a:=2640) (b:=21000) Spectrum.Records.prime_13 node_34320_21000_1 node_2640_273000_1
theorem ord_17_231001_231000 : Order 17 231001 231000 := by
  have h0 := Residue.one 17 231001
  have h1 : Residue 17 231001 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 231001 3 4913 := h1.bit (t:=0) rfl
  have h7 : Residue 17 231001 7 80897 := h3.bit (t:=1776) rfl
  have h14 : Residue 17 231001 14 66279 := h7.sq (t:=28330) rfl
  have h28 : Residue 17 231001 28 190825 := h14.sq (t:=19016) rfl
  have h56 : Residue 17 231001 56 106989 := h28.sq (t:=157636) rfl
  have h112 : Residue 17 231001 112 84569 := h56.sq (t:=49552) rfl
  have h225 : Residue 17 231001 225 42608 := h112.bit (t:=526329) rfl
  have h451 : Residue 17 231001 451 81685 := h225.bit (t:=133603) rfl
  have h902 : Residue 17 231001 902 206341 := h451.sq (t:=28884) rfl
  have h1804 : Residue 17 231001 1804 120968 := h902.sq (t:=184313) rfl
  have h3609 : Residue 17 231001 3609 161507 := h1804.bit (t:=1076901) rfl
  have h7218 : Residue 17 231001 7218 109130 := h3609.sq (t:=112919) rfl
  have h14437 : Residue 17 231001 14437 88858 := h7218.bit (t:=876442) rfl
  have h28875 : Residue 17 231001 28875 130719 := h14437.bit (t:=581069) rfl
  have h57750 : Residue 17 231001 57750 81990 := h28875.sq (t:=73971) rfl
  have h115500 : Residue 17 231001 115500 231000 := h57750.sq (t:=29100) rfl
  have h231000 : Residue 17 231001 231000 1 := h115500.sq (t:=230999) rfl
  have f2 : Tests 17 231001 231000 2 := Tests.leaf primeTwo.arith (t:=115500) rfl
    (h115500.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 231001 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 231001 4 83521 := h2.sq (t:=0) rfl
  have h9 : Residue 17 231001 9 48132 := h4.bit (t:=513365) rfl
  have h18 : Residue 17 231001 18 211396 := h9.sq (t:=10028) rfl
  have h37 : Residue 17 231001 37 189140 := h18.bit (t:=3288732) rfl
  have h75 : Residue 17 231001 75 178498 := h37.bit (t:=2632702) rfl
  have h150 : Residue 17 231001 150 30076 := h75.sq (t:=137928) rfl
  have h300 : Residue 17 231001 300 196861 := h150.sq (t:=3915) rfl
  have h601 : Residue 17 231001 601 62425 := h300.bit (t:=2852032) rfl
  have h1203 : Residue 17 231001 1203 41843 := h601.bit (t:=286782) rfl
  have h2406 : Residue 17 231001 2406 80070 := h1203.sq (t:=7579) rfl
  have h4812 : Residue 17 231001 4812 3146 := h2406.sq (t:=27754) rfl
  have h9625 : Residue 17 231001 9625 85644 := h4812.bit (t:=728) rfl
  have h19250 : Residue 17 231001 19250 150984 := h9625.sq (t:=31752) rfl
  have h38500 : Residue 17 231001 38500 65572 := h19250.sq (t:=98684) rfl
  have h77000 : Residue 17 231001 77000 65571 := h38500.sq (t:=18613) rfl
  have f3 : Tests 17 231001 231000 3 := Tests.leaf primeThree.arith (t:=77000) rfl
    (h77000.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 231001 5 33851 := h2.bit (t:=6) rfl
  have h11 : Residue 17 231001 11 50088 := h5.bit (t:=84329) rfl
  have h22 : Residue 17 231001 22 136884 := h11.sq (t:=10860) rfl
  have h45 : Residue 17 231001 45 77828 := h22.bit (t:=1378924) rfl
  have h90 : Residue 17 231001 90 120363 := h45.sq (t:=26221) rfl
  have h180 : Residue 17 231001 180 24054 := h90.sq (t:=62715) rfl
  have h360 : Residue 17 231001 360 168412 := h180.sq (t:=2504) rfl
  have h721 : Residue 17 231001 721 366 := h360.bit (t:=2087282) rfl
  have h1443 : Residue 17 231001 1443 198243 := h721.bit (t:=9) rfl
  have h2887 : Residue 17 231001 2887 91617 := h1443.bit (t:=2892216) rfl
  have h5775 : Residue 17 231001 5775 149000 := h2887.bit (t:=617713) rfl
  have h11550 : Residue 17 231001 11550 186893 := h5775.sq (t:=96107) rfl
  have h23100 : Residue 17 231001 23100 25242 := h11550.sq (t:=151207) rfl
  have h46200 : Residue 17 231001 46200 57806 := h23100.sq (t:=2758) rfl
  have f5 : Tests 17 231001 231000 5 := Tests.leaf five_prime.arith (t:=46200) rfl
    (h46200.miss (by decide) (by decide) (by decide))
  have h8 : Residue 17 231001 8 220244 := h4.sq (t:=30197) rfl
  have h16 : Residue 17 231001 16 212549 := h8.sq (t:=209987) rfl
  have h32 : Residue 17 231001 32 211831 := h16.sq (t:=195570) rfl
  have h64 : Residue 17 231001 64 197310 := h32.sq (t:=194251) rfl
  have h128 : Residue 17 231001 128 175568 := h64.sq (t:=168532) rfl
  have h257 : Residue 17 231001 257 24176 := h128.bit (t:=2268432) rfl
  have h515 : Residue 17 231001 515 96579 := h257.bit (t:=43013) rfl
  have h1031 : Residue 17 231001 1031 152661 := h515.bit (t:=686436) rfl
  have h2062 : Residue 17 231001 2062 152033 := h1031.sq (t:=100888) rfl
  have h4125 : Residue 17 231001 4125 86488 := h2062.bit (t:=1701025) rfl
  have h8250 : Residue 17 231001 8250 130763 := h4125.sq (t:=32381) rfl
  have h16500 : Residue 17 231001 16500 37148 := h8250.sq (t:=74021) rfl
  have h33000 : Residue 17 231001 33000 204931 := h16500.sq (t:=5973) rfl
  have f7 : Tests 17 231001 231000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=33000) rfl
    (h33000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 17 231001 10 125241 := h5.sq (t:=4960) rfl
  have h20 : Residue 17 231001 20 109180 := h10.sq (t:=67901) rfl
  have h41 : Residue 17 231001 41 158555 := h20.bit (t:=877245) rfl
  have h82 : Residue 17 231001 82 80196 := h41.sq (t:=108829) rfl
  have h164 : Residue 17 231001 164 99575 := h82.sq (t:=27841) rfl
  have h328 : Residue 17 231001 328 155703 := h164.sq (t:=42922) rfl
  have h656 : Residue 17 231001 656 100260 := h328.sq (t:=104949) rfl
  have h1312 : Residue 17 231001 1312 59085 := h656.sq (t:=43515) rfl
  have h2625 : Residue 17 231001 2625 10910 := h1312.bit (t:=256915) rfl
  have h5250 : Residue 17 231001 5250 62585 := h2625.sq (t:=515) rfl
  have h10500 : Residue 17 231001 10500 29269 := h5250.sq (t:=16956) rfl
  have h21000 : Residue 17 231001 21000 122653 := h10500.sq (t:=3708) rfl
  have f11 : Tests 17 231001 231000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=21000) rfl
    (h21000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h231000 (((f2.pair f2).pair (f2.pair f3)).pair ((f5.pair f5).pair (f5.pair (f7.pair f11))))

theorem prime_231001 : Prime 231001 := lucas (a:=17) (k:=231000) (by decide) rfl ord_17_231001_231000

theorem test_3120_231001 : Case 720719999 Allowed 231001 3120 1 := by
  have h0 := Residue.one 231001 3121
  have h1 : Residue 231001 3121 1 47 := h0.bit (t:=74) rfl
  have h2 : Residue 231001 3121 2 2209 := h1.sq (t:=0) rfl
  have h4 : Residue 231001 3121 4 1558 := h2.sq (t:=1563) rfl
  have h8 : Residue 231001 3121 8 2347 := h4.sq (t:=777) rfl
  have h16 : Residue 231001 3121 16 2965 := h8.sq (t:=1764) rfl
  have h32 : Residue 231001 3121 32 2489 := h16.sq (t:=2816) rfl
  have h65 : Residue 231001 3121 65 113 := h32.bit (t:=458532248) rfl
  have h130 : Residue 231001 3121 130 285 := h65.sq (t:=4) rfl
  have h260 : Residue 231001 3121 260 79 := h130.sq (t:=26) rfl
  have h520 : Residue 231001 3121 520 3120 := h260.sq (t:=1) rfl
  have h1040 : Residue 231001 3121 1040 1 := h520.sq (t:=3119) rfl
  exact early (i:=1040) (by decide) (by decide) h1040

theorem node_3120_231000_1 : Node 720719999 26847 Allowed 3120 231000 1 :=
  leaf (major (b:=1) prime_231001 rfl test_3120_231001)
theorem node_240_3003000_1 : Node 720719999 26847 Allowed 240 3003000 1 :=
  leaf (split_factor (a:=2263) (b:=1327) (tiny (r:=2263) (by decide) (by decide)) (tiny (r:=1327) (by decide) (by decide)))
theorem node_240_231000_13 : Node 720719999 26847 Allowed 240 231000 13 :=
  fork (r:=13) (m:=1) (a:=240) (b:=231000) Spectrum.Records.prime_13 node_3120_231000_1 node_240_3003000_1
theorem node_240_21000_143 : Node 720719999 26847 Allowed 240 21000 143 :=
  fork (r:=11) (m:=13) (a:=240) (b:=21000) Spectrum.Records.prime_11 node_2640_21000_13 node_240_231000_13
theorem node_240_3000_1001 : Node 720719999 26847 Allowed 240 3000 1001 :=
  fork (r:=7) (m:=143) (a:=240) (b:=3000) Spectrum.Records.prime_7 node_1680_3000_143 node_240_21000_143
theorem node_240_600_5005 : Node 720719999 26847 Allowed 240 600 5005 :=
  fork (r:=5) (m:=1001) (a:=240) (b:=600) five_prime node_1200_600_1001 node_240_3000_1001
theorem node_240_120_25025 : Node 720719999 26847 Allowed 240 120 25025 :=
  fork (r:=5) (m:=5005) (a:=240) (b:=120) five_prime node_1200_120_5005 node_240_600_5005
theorem node_240_24_125125 : Node 720719999 26847 Allowed 240 24 125125 :=
  fork (r:=5) (m:=25025) (a:=240) (b:=24) five_prime node_1200_24_25025 node_240_120_25025
theorem node_48048_15000_1 : Node 720719999 26847 Allowed 48048 15000 1 :=
  prune (by decide) (by decide)
theorem node_3696_195000_1 : Node 720719999 26847 Allowed 3696 195000 1 :=
  leaf (split_factor (a:=109) (b:=1789) (tiny (r:=109) (by decide) (by decide)) (tiny (r:=1789) (by decide) (by decide)))
theorem node_3696_15000_13 : Node 720719999 26847 Allowed 3696 15000 13 :=
  fork (r:=13) (m:=1) (a:=3696) (b:=15000) Spectrum.Records.prime_13 node_48048_15000_1 node_3696_195000_1
theorem ord_13_165001_165000 : Order 13 165001 165000 := by
  have h0 := Residue.one 13 165001
  have h1 : Residue 13 165001 1 13 := h0.bit (t:=0) rfl
  have h2 : Residue 13 165001 2 169 := h1.sq (t:=0) rfl
  have h5 : Residue 13 165001 5 41291 := h2.bit (t:=2) rfl
  have h10 : Residue 13 165001 10 156349 := h5.sq (t:=10332) rfl
  have h20 : Residue 13 165001 20 111651 := h10.sq (t:=148150) rfl
  have h40 : Residue 13 165001 40 120251 := h20.sq (t:=75550) rfl
  have h80 : Residue 13 165001 80 110364 := h40.sq (t:=87637) rfl
  have h161 : Residue 13 165001 161 47801 := h80.bit (t:=959647) rfl
  have h322 : Residue 13 165001 322 1753 := h161.sq (t:=13848) rfl
  have h644 : Residue 13 165001 644 102991 := h322.sq (t:=18) rfl
  have h1289 : Residue 13 165001 1289 78344 := h644.bit (t:=835709) rfl
  have h2578 : Residue 13 165001 2578 75138 := h1289.sq (t:=37198) rfl
  have h5156 : Residue 13 165001 5156 44828 := h2578.sq (t:=34216) rfl
  have h10312 : Residue 13 165001 10312 2405 := h5156.sq (t:=12179) rfl
  have h20625 : Residue 13 165001 20625 116870 := h10312.bit (t:=455) rfl
  have h41250 : Residue 13 165001 41250 144122 := h20625.sq (t:=82778) rfl
  have h82500 : Residue 13 165001 82500 165000 := h41250.sq (t:=125884) rfl
  have h165000 : Residue 13 165001 165000 1 := h82500.sq (t:=164999) rfl
  have f2 : Tests 13 165001 165000 2 := Tests.leaf primeTwo.arith (t:=82500) rfl
    (h82500.miss (by decide) (by decide) (by decide))
  have h3 : Residue 13 165001 3 2197 := h1.bit (t:=0) rfl
  have h6 : Residue 13 165001 6 41780 := h3.sq (t:=29) rfl
  have h13 : Residue 13 165001 13 131672 := h6.bit (t:=137528) rfl
  have h26 : Residue 13 165001 26 35509 := h13.sq (t:=105075) rfl
  have h53 : Residue 13 165001 53 28711 := h26.bit (t:=99342) rfl
  have h107 : Residue 13 165001 107 24827 := h53.bit (t:=64946) rfl
  have h214 : Residue 13 165001 214 101194 := h107.sq (t:=3735) rfl
  have h429 : Residue 13 165001 429 126468 := h214.bit (t:=806800) rfl
  have h859 : Residue 13 165001 859 150175 := h429.bit (t:=1260137) rfl
  have h1718 : Residue 13 165001 1718 28944 := h859.sq (t:=136681) rfl
  have h3437 : Residue 13 165001 3437 90764 := h1718.bit (t:=66004) rfl
  have h6875 : Residue 13 165001 6875 128990 := h3437.bit (t:=649058) rfl
  have h13750 : Residue 13 165001 13750 49262 := h6875.sq (t:=100838) rfl
  have h27500 : Residue 13 165001 27500 74937 := h13750.sq (t:=14707) rfl
  have h55000 : Residue 13 165001 55000 74936 := h27500.sq (t:=34033) rfl
  have f3 : Tests 13 165001 165000 3 := Tests.leaf primeThree.arith (t:=55000) rfl
    (h55000.miss (by decide) (by decide) (by decide))
  have h4 : Residue 13 165001 4 28561 := h2.sq (t:=0) rfl
  have h8 : Residue 13 165001 8 130778 := h4.sq (t:=4943) rfl
  have h16 : Residue 13 165001 16 36631 := h8.sq (t:=103653) rfl
  have h32 : Residue 13 165001 32 42029 := h16.sq (t:=8132) rfl
  have h64 : Residue 13 165001 64 101136 := h32.sq (t:=10705) rfl
  have h128 : Residue 13 165001 128 78506 := h64.sq (t:=61990) rfl
  have h257 : Residue 13 165001 257 145887 := h128.bit (t:=485581) rfl
  have h515 : Residue 13 165001 515 96164 := h257.bit (t:=1676833) rfl
  have h1031 : Residue 13 165001 1031 110061 := h515.bit (t:=728587) rfl
  have h2062 : Residue 13 165001 2062 40307 := h1031.sq (t:=73414) rfl
  have h4125 : Residue 13 165001 4125 47235 := h2062.bit (t:=128002) rfl
  have h8250 : Residue 13 165001 8250 1703 := h4125.sq (t:=13522) rfl
  have h16500 : Residue 13 165001 16500 95192 := h8250.sq (t:=17) rfl
  have h33000 : Residue 13 165001 33000 156947 := h16500.sq (t:=54917) rfl
  have f5 : Tests 13 165001 165000 5 := Tests.leaf five_prime.arith (t:=33000) rfl
    (h33000.miss (by decide) (by decide) (by decide))
  have h7 : Residue 13 165001 7 48137 := h3.bit (t:=380) rfl
  have h14 : Residue 13 165001 14 61726 := h7.sq (t:=14043) rfl
  have h29 : Residue 13 165001 29 132801 := h14.bit (t:=300187) rfl
  have h58 : Residue 13 165001 58 138717 := h29.sq (t:=106884) rfl
  have h117 : Residue 13 165001 117 28098 := h58.bit (t:=1516059) rfl
  have h234 : Residue 13 165001 234 132820 := h117.sq (t:=4784) rfl
  have h468 : Residue 13 165001 468 70485 := h234.sq (t:=106915) rfl
  have h937 : Residue 13 165001 937 76499 := h468.bit (t:=391426) rfl
  have h1875 : Residue 13 165001 1875 84942 := h937.bit (t:=461071) rfl
  have h3750 : Residue 13 165001 3750 144637 := h1875.sq (t:=43727) rfl
  have h7500 : Residue 13 165001 7500 44983 := h3750.sq (t:=126786) rfl
  have h15000 : Residue 13 165001 15000 63026 := h7500.sq (t:=12263) rfl
  have f11 : Tests 13 165001 165000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=15000) rfl
    (h15000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h165000 (((f2.pair f2).pair (f2.pair f3)).pair ((f5.pair f5).pair (f5.pair (f5.pair f11))))

theorem prime_165001 : Prime 165001 := lucas (a:=13) (k:=165000) (by decide) rfl ord_13_165001_165000

theorem test_4368_165001 : Case 720719999 Allowed 165001 4368 1 := by
  exact composite_q (nonprime (a:=17) (b:=257) (by decide) (by decide) rfl)

theorem node_4368_165000_1 : Node 720719999 26847 Allowed 4368 165000 1 :=
  leaf (major (b:=1) prime_165001 rfl test_4368_165001)
theorem test_336_57973 : Case 720719999 Allowed 57973 336 37 := by
  exact fun _ => ⟨0,by decide,rfl⟩

theorem node_336_2145000_1 : Node 720719999 26847 Allowed 336 2145000 1 :=
  leaf (split_factor (a:=57973) (b:=37) (major (b:=37) Spectrum.Records.prime_57973 rfl test_336_57973) (tiny (r:=37) (by decide) (by decide)))
theorem node_336_165000_13 : Node 720719999 26847 Allowed 336 165000 13 :=
  fork (r:=13) (m:=1) (a:=336) (b:=165000) Spectrum.Records.prime_13 node_4368_165000_1 node_336_2145000_1
theorem node_336_15000_143 : Node 720719999 26847 Allowed 336 15000 143 :=
  fork (r:=11) (m:=13) (a:=336) (b:=15000) Spectrum.Records.prime_11 node_3696_15000_13 node_336_165000_13
theorem node_6864_105000_1 : Node 720719999 26847 Allowed 6864 105000 1 :=
  leaf (split_factor (a:=533) (b:=197) (tiny (r:=533) (by decide) (by decide)) (tiny (r:=197) (by decide) (by decide)))
theorem node_528_1365000_1 : Node 720719999 26847 Allowed 528 1365000 1 :=
  leaf (split_factor (a:=3509) (b:=389) (tiny (r:=3509) (by decide) (by decide)) (tiny (r:=389) (by decide) (by decide)))
theorem node_528_105000_13 : Node 720719999 26847 Allowed 528 105000 13 :=
  fork (r:=13) (m:=1) (a:=528) (b:=105000) Spectrum.Records.prime_13 node_6864_105000_1 node_528_1365000_1
theorem ord_23_1155001_1155000 : Order 23 1155001 1155000 := by
  have h0 := Residue.one 23 1155001
  have h1 : Residue 23 1155001 1 23 := h0.bit (t:=0) rfl
  have h2 : Residue 23 1155001 2 529 := h1.sq (t:=0) rfl
  have h4 : Residue 23 1155001 4 279841 := h2.sq (t:=0) rfl
  have h8 : Residue 23 1155001 8 762480 := h4.sq (t:=67801) rfl
  have h17 : Residue 23 1155001 17 487031 := h8.bit (t:=11577169) rfl
  have h35 : Residue 23 1155001 35 95660 := h17.bit (t:=4723443) rfl
  have h70 : Residue 23 1155001 70 917678 := h35.sq (t:=7922) rfl
  have h140 : Residue 23 1155001 140 892566 := h70.sq (t:=729118) rfl
  have h281 : Residue 23 1155001 281 510697 := h140.bit (t:=15864491) rfl
  have h563 : Residue 23 1155001 563 1089965 := h281.bit (t:=5193642) rfl
  have h1127 : Residue 23 1155001 1127 400581 := h563.bit (t:=23657594) rfl
  have h2255 : Residue 23 1155001 2255 1038497 := h1127.bit (t:=3195406) rfl
  have h4511 : Residue 23 1155001 4511 276080 := h2255.bit (t:=21476127) rfl
  have h9023 : Residue 23 1155001 9023 999398 := h4511.bit (t:=1517802) rfl
  have h18046 : Residue 23 1155001 18046 7646 := h9023.sq (t:=864758) rfl
  have h36093 : Residue 23 1155001 36093 189104 := h18046.bit (t:=1164) rfl
  have h72187 : Residue 23 1155001 72187 817659 := h36093.bit (t:=712109) rfl
  have h144375 : Residue 23 1155001 144375 873035 := h72187.bit (t:=13313428) rfl
  have h288750 : Residue 23 1155001 288750 331321 := h144375.sq (t:=659904) rfl
  have h577500 : Residue 23 1155001 577500 1155000 := h288750.sq (t:=95041) rfl
  have h1155000 : Residue 23 1155001 1155000 1 := h577500.sq (t:=1154999) rfl
  have f2 : Tests 23 1155001 1155000 2 := Tests.leaf primeTwo.arith (t:=577500) rfl
    (h577500.miss (by decide) (by decide) (by decide))
  have h5 : Residue 23 1155001 5 661338 := h2.bit (t:=5) rfl
  have h11 : Residue 23 1155001 11 126128 := h5.bit (t:=8709484) rfl
  have h23 : Residue 23 1155001 23 963045 := h11.bit (t:=316787) rfl
  have h46 : Residue 23 1155001 46 264034 := h23.sq (t:=802991) rfl
  have h93 : Residue 23 1155001 93 24346 := h46.bit (t:=1388242) rfl
  have h187 : Residue 23 1155001 187 260665 := h93.bit (t:=11803) rfl
  have h375 : Residue 23 1155001 375 1018135 := h187.bit (t:=1353040) rfl
  have h751 : Residue 23 1155001 751 1006965 := h375.bit (t:=20642210) rfl
  have h1503 : Residue 23 1155001 1503 456413 := h751.bit (t:=20191762) rfl
  have h3007 : Residue 23 1155001 3007 227870 := h1503.bit (t:=4148217) rfl
  have h6015 : Residue 23 1155001 6015 224702 := h3007.bit (t:=1033998) rfl
  have h12031 : Residue 23 1155001 12031 452045 := h6015.bit (t:=1005447) rfl
  have h24062 : Residue 23 1155001 24062 750104 := h12031.sq (t:=176921) rfl
  have h48125 : Residue 23 1155001 48125 819373 := h24062.bit (t:=11204395) rfl
  have h96250 : Residue 23 1155001 96250 61855 := h48125.sq (t:=581274) rfl
  have h192500 : Residue 23 1155001 192500 677713 := h96250.sq (t:=3312) rfl
  have h385000 : Residue 23 1155001 385000 677712 := h192500.sq (t:=397657) rfl
  have f3 : Tests 23 1155001 1155000 3 := Tests.leaf primeThree.arith (t:=385000) rfl
    (h385000.miss (by decide) (by decide) (by decide))
  have h3 : Residue 23 1155001 3 12167 := h1.bit (t:=0) rfl
  have h7 : Residue 23 1155001 7 1037500 := h3.bit (t:=2947) rfl
  have h14 : Residue 23 1155001 14 758048 := h7.sq (t:=931952) rfl
  have h28 : Residue 23 1155001 28 672784 := h14.sq (t:=497520) rfl
  have h56 : Residue 23 1155001 56 348762 := h28.sq (t:=391894) rfl
  have h112 : Residue 23 1155001 112 622333 := h56.sq (t:=105311) rfl
  have h225 : Residue 23 1155001 225 294019 := h112.bit (t:=7712428) rfl
  have h451 : Residue 23 1155001 451 407846 := h225.bit (t:=1721457) rfl
  have h902 : Residue 23 1155001 902 890701 := h451.sq (t:=144015) rfl
  have h1804 : Residue 23 1155001 1804 29520 := h902.sq (t:=686881) rfl
  have h3609 : Residue 23 1155001 3609 166847 := h1804.bit (t:=17353) rfl
  have h7218 : Residue 23 1155001 7218 87307 := h3609.sq (t:=24102) rfl
  have h14437 : Residue 23 1155001 14437 179937 := h7218.bit (t:=151790) rfl
  have h28875 : Residue 23 1155001 28875 796545 := h14437.bit (t:=644742) rfl
  have h57750 : Residue 23 1155001 57750 307689 := h28875.sq (t:=549336) rfl
  have h115500 : Residue 23 1155001 115500 553754 := h57750.sq (t:=81967) rfl
  have h231000 : Residue 23 1155001 231000 1122025 := h115500.sq (t:=265491) rfl
  have f5 : Tests 23 1155001 1155000 5 := Tests.leaf five_prime.arith (t:=231000) rfl
    (h231000.miss (by decide) (by decide) (by decide))
  have h10 : Residue 23 1155001 10 256571 := h5.sq (t:=378673) rfl
  have h20 : Residue 23 1155001 20 551047 := h10.sq (t:=56994) rfl
  have h40 : Residue 23 1155001 40 723307 := h20.sq (t:=262902) rfl
  have h80 : Residue 23 1155001 80 298286 := h40.sq (t:=452963) rfl
  have h161 : Residue 23 1155001 161 922523 := h80.bit (t:=1771785) rfl
  have h322 : Residue 23 1155001 322 58691 := h161.sq (t:=736838) rfl
  have h644 : Residue 23 1155001 644 420499 := h322.sq (t:=2982) rfl
  have h1289 : Residue 23 1155001 1289 105947 := h644.bit (t:=3521076) rfl
  have h2578 : Residue 23 1155001 2578 467091 := h1289.sq (t:=9718) rfl
  have h5156 : Residue 23 1155001 5156 88386 := h2578.sq (t:=188895) rfl
  have h10312 : Residue 23 1155001 10312 813233 := h5156.sq (t:=6763) rfl
  have h20625 : Residue 23 1155001 20625 327960 := h10312.bit (t:=13169687) rfl
  have h41250 : Residue 23 1155001 41250 603477 := h20625.sq (t:=93123) rfl
  have h82500 : Residue 23 1155001 82500 1124219 := h41250.sq (t:=315310) rfl
  have h165000 : Residue 23 1155001 165000 430704 := h82500.sq (t:=1094257) rfl
  have f7 : Tests 23 1155001 1155000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=165000) rfl
    (h165000.miss (by decide) (by decide) (by decide))
  have h6 : Residue 23 1155001 6 195761 := h3.sq (t:=128) rfl
  have h12 : Residue 23 1155001 12 590942 := h6.sq (t:=33179) rfl
  have h25 : Residue 23 1155001 25 95364 := h12.bit (t:=6954008) rfl
  have h51 : Residue 23 1155001 51 356310 := h25.bit (t:=181098) rfl
  have h102 : Residue 23 1155001 102 261181 := h51.sq (t:=109919) rfl
  have h205 : Residue 23 1155001 205 16100 := h102.bit (t:=1358403) rfl
  have h410 : Residue 23 1155001 410 489776 := h205.sq (t:=224) rfl
  have h820 : Residue 23 1155001 820 682488 := h410.sq (t:=207688) rfl
  have h1640 : Residue 23 1155001 1640 1066864 := h820.sq (t:=403280) rfl
  have h3281 : Residue 23 1155001 3281 1057998 := h1640.bit (t:=22665410) rfl
  have h6562 : Residue 23 1155001 6562 943863 := h3281.sq (t:=969141) rfl
  have h13125 : Residue 23 1155001 13125 758288 := h6562.bit (t:=17740399) rfl
  have h26250 : Residue 23 1155001 26250 768109 := h13125.sq (t:=497835) rfl
  have h52500 : Residue 23 1155001 52500 755067 := h26250.sq (t:=510814) rfl
  have h105000 : Residue 23 1155001 105000 355874 := h52500.sq (t:=493615) rfl
  have f11 : Tests 23 1155001 1155000 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=105000) rfl
    (h105000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h1155000 (((f2.pair f2).pair (f2.pair (f3.pair f5))).pair ((f5.pair f5).pair (f5.pair (f7.pair f11))))

theorem prime_1155001 : Prime 1155001 := lucas (a:=23) (k:=1155000) (by decide) rfl ord_23_1155001_1155000

theorem test_624_1155001 : Case 720719999 Allowed 1155001 624 1 := by
  exact composite_q (nonprime (a:=5) (b:=125) (by decide) (by decide) rfl)

theorem node_624_1155000_1 : Node 720719999 26847 Allowed 624 1155000 1 :=
  leaf (major (b:=1) prime_1155001 rfl test_624_1155001)
theorem node_48_15015000_1 : Node 720719999 26847 Allowed 48 15015000 1 :=
  leaf (split_factor (a:=1811) (b:=8291) (tiny (r:=1811) (by decide) (by decide)) (tiny (r:=8291) (by decide) (by decide)))
theorem node_48_1155000_13 : Node 720719999 26847 Allowed 48 1155000 13 :=
  fork (r:=13) (m:=1) (a:=48) (b:=1155000) Spectrum.Records.prime_13 node_624_1155000_1 node_48_15015000_1
theorem node_48_105000_143 : Node 720719999 26847 Allowed 48 105000 143 :=
  fork (r:=11) (m:=13) (a:=48) (b:=105000) Spectrum.Records.prime_11 node_528_105000_13 node_48_1155000_13
theorem node_48_15000_1001 : Node 720719999 26847 Allowed 48 15000 1001 :=
  fork (r:=7) (m:=143) (a:=48) (b:=15000) Spectrum.Records.prime_7 node_336_15000_143 node_48_105000_143
theorem node_48_3000_5005 : Node 720719999 26847 Allowed 48 3000 5005 :=
  fork (r:=5) (m:=1001) (a:=48) (b:=3000) five_prime node_240_3000_1001 node_48_15000_1001
theorem node_48_600_25025 : Node 720719999 26847 Allowed 48 600 25025 :=
  fork (r:=5) (m:=5005) (a:=48) (b:=600) five_prime node_240_600_5005 node_48_3000_5005
theorem node_48_120_125125 : Node 720719999 26847 Allowed 48 120 125125 :=
  fork (r:=5) (m:=25025) (a:=48) (b:=120) five_prime node_240_120_25025 node_48_600_25025
theorem node_48_24_625625 : Node 720719999 26847 Allowed 48 24 625625 :=
  fork (r:=5) (m:=125125) (a:=48) (b:=24) five_prime node_240_24_125125 node_48_120_125125
theorem node_48_8_1876875 : Node 720719999 26847 Allowed 48 8 1876875 :=
  fork (r:=3) (m:=625625) (a:=48) (b:=8) primeThree node_144_8_625625 node_48_24_625625
theorem node_70000_72_143 : Node 720719999 26847 Allowed 70000 72 143 :=
  prune (by decide) (by decide)
theorem node_110000_504_13 : Node 720719999 26847 Allowed 110000 504 13 :=
  prune (by decide) (by decide)
theorem node_130000_5544_1 : Node 720719999 26847 Allowed 130000 5544 1 :=
  prune (by decide) (by decide)
theorem ord_5_72073_72072 : Order 5 72073 72072 := by
  have h0 := Residue.one 5 72073
  have h1 : Residue 5 72073 1 5 := h0.bit (t:=0) rfl
  have h2 : Residue 5 72073 2 25 := h1.sq (t:=0) rfl
  have h4 : Residue 5 72073 4 625 := h2.sq (t:=0) rfl
  have h8 : Residue 5 72073 8 30260 := h4.sq (t:=5) rfl
  have h17 : Residue 5 72073 17 44821 := h8.bit (t:=63523) rfl
  have h35 : Residue 5 72073 35 12414 := h17.bit (t:=139367) rfl
  have h70 : Residue 5 72073 70 15322 := h35.sq (t:=2138) rfl
  have h140 : Residue 5 72073 140 21923 := h70.sq (t:=3257) rfl
  have h281 : Residue 5 72073 281 31679 := h140.bit (t:=33342) rfl
  have h563 : Residue 5 72073 563 872 := h281.bit (t:=69621) rfl
  have h1126 : Residue 5 72073 1126 39654 := h563.sq (t:=10) rfl
  have h2252 : Residue 5 72073 2252 23075 := h1126.sq (t:=21817) rfl
  have h4504 : Residue 5 72073 4504 52374 := h2252.sq (t:=7387) rfl
  have h9009 : Residue 5 72073 9009 47845 := h4504.bit (t:=190295) rfl
  have h18018 : Residue 5 72073 18018 33472 := h9009.sq (t:=31761) rfl
  have h36036 : Residue 5 72073 36036 72072 := h18018.sq (t:=15544) rfl
  have h72072 : Residue 5 72073 72072 1 := h36036.sq (t:=72071) rfl
  have f2 : Tests 5 72073 72072 2 := Tests.leaf primeTwo.arith (t:=36036) rfl
    (h36036.miss (by decide) (by decide) (by decide))
  have h5 : Residue 5 72073 5 3125 := h2.bit (t:=0) rfl
  have h11 : Residue 5 72073 11 34704 := h5.bit (t:=677) rfl
  have h23 : Residue 5 72073 23 66857 := h11.bit (t:=83551) rfl
  have h46 : Residue 5 72073 46 35135 := h23.sq (t:=62018) rfl
  have h93 : Residue 5 72073 93 9405 := h46.bit (t:=85640) rfl
  have h187 : Residue 5 72073 187 30197 := h93.bit (t:=6136) rfl
  have h375 : Residue 5 72073 375 28138 := h187.bit (t:=63259) rfl
  have h750 : Residue 5 72073 750 25139 := h375.sq (t:=10985) rfl
  have h1501 : Residue 5 72073 1501 22139 := h750.bit (t:=43842) rfl
  have h3003 : Residue 5 72073 3003 50459 := h1501.bit (t:=34002) rfl
  have h6006 : Residue 5 72073 6006 59883 := h3003.sq (t:=35326) rfl
  have h12012 : Residue 5 72073 12012 53647 := h6006.sq (t:=49754) rfl
  have h24024 : Residue 5 72073 24024 53646 := h12012.sq (t:=39931) rfl
  have f3 : Tests 5 72073 72072 3 := Tests.leaf primeThree.arith (t:=24024) rfl
    (h24024.miss (by decide) (by decide) (by decide))
  have h10 : Residue 5 72073 10 35770 := h5.sq (t:=135) rfl
  have h20 : Residue 5 72073 20 53004 := h10.sq (t:=17752) rfl
  have h40 : Residue 5 72073 40 18476 := h20.sq (t:=38980) rfl
  have h80 : Residue 5 72073 80 24848 := h40.sq (t:=4736) rfl
  have h160 : Residue 5 72073 160 45786 := h80.sq (t:=8566) rfl
  have h321 : Residue 5 72073 321 68444 := h160.bit (t:=145432) rfl
  have h643 : Residue 5 72073 643 45556 := h321.bit (t:=324988) rfl
  have h1287 : Residue 5 72073 1287 35505 := h643.bit (t:=143975) rfl
  have h2574 : Residue 5 72073 2574 48255 := h1287.sq (t:=17490) rfl
  have h5148 : Residue 5 72073 5148 10541 := h2574.sq (t:=32308) rfl
  have h10296 : Residue 5 72073 10296 48188 := h5148.sq (t:=1541) rfl
  have f7 : Tests 5 72073 72072 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=10296) rfl
    (h10296.miss (by decide) (by decide) (by decide))
  have h3 : Residue 5 72073 3 125 := h1.bit (t:=0) rfl
  have h6 : Residue 5 72073 6 15625 := h3.sq (t:=0) rfl
  have h12 : Residue 5 72073 12 29374 := h6.sq (t:=3387) rfl
  have h25 : Residue 5 72073 25 13746 := h12.bit (t:=59858) rfl
  have h51 : Residue 5 72073 51 29696 := h25.bit (t:=13108) rfl
  have h102 : Residue 5 72073 102 39261 := h51.sq (t:=12235) rfl
  have h204 : Residue 5 72073 204 870 := h102.sq (t:=21387) rfl
  have h409 : Residue 5 72073 409 36704 := h204.bit (t:=52) rfl
  have h819 : Residue 5 72073 819 47573 := h409.bit (t:=93459) rfl
  have h1638 : Residue 5 72073 1638 26056 := h819.sq (t:=31401) rfl
  have h3276 : Residue 5 72073 3276 59549 := h1638.sq (t:=9419) rfl
  have h6552 : Residue 5 72073 6552 19728 := h3276.sq (t:=49201) rfl
  have f11 : Tests 5 72073 72072 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=6552) rfl
    (h6552.miss (by decide) (by decide) (by decide))
  have h21 : Residue 5 72073 21 48801 := h10.bit (t:=88763) rfl
  have h43 : Residue 5 72073 43 3164 := h21.bit (t:=165217) rfl
  have h86 : Residue 5 72073 86 64822 := h43.sq (t:=138) rfl
  have h173 : Residue 5 72073 173 34774 := h86.bit (t:=291502) rfl
  have h346 : Residue 5 72073 346 62355 := h173.sq (t:=16777) rfl
  have h693 : Residue 5 72073 693 47397 := h346.bit (t:=269736) rfl
  have h1386 : Residue 5 72073 1386 32272 := h693.sq (t:=31169) rfl
  have h2772 : Residue 5 72073 2772 27134 := h1386.sq (t:=14450) rfl
  have h5544 : Residue 5 72073 5544 28261 := h2772.sq (t:=10215) rfl
  have f13 : Tests 5 72073 72072 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=5544) rfl
    (h5544.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h72072 (((f2.pair f2).pair (f2.pair f3)).pair ((f3.pair f7).pair (f11.pair f13)))

theorem prime_72073 : Prime 72073 := lucas (a:=5) (k:=72072) (by decide) rfl ord_5_72073_72072

theorem test_10000_72073 : Case 720719999 Allowed 72073 10000 1 := by
  exact composite_q (nonprime (a:=73) (b:=137) (by decide) (by decide) rfl)

theorem node_10000_72072_1 : Node 720719999 26847 Allowed 10000 72072 1 :=
  leaf (major (b:=1) prime_72073 rfl test_10000_72073)
theorem node_10000_5544_13 : Node 720719999 26847 Allowed 10000 5544 13 :=
  fork (r:=13) (m:=1) (a:=10000) (b:=5544) Spectrum.Records.prime_13 node_130000_5544_1 node_10000_72072_1
theorem node_10000_504_143 : Node 720719999 26847 Allowed 10000 504 143 :=
  fork (r:=11) (m:=13) (a:=10000) (b:=504) Spectrum.Records.prime_11 node_110000_504_13 node_10000_5544_13
theorem node_10000_72_1001 : Node 720719999 26847 Allowed 10000 72 1001 :=
  fork (r:=7) (m:=143) (a:=10000) (b:=72) Spectrum.Records.prime_7 node_70000_72_143 node_10000_504_143
theorem node_154000_360_13 : Node 720719999 26847 Allowed 154000 360 13 :=
  prune (by decide) (by decide)
theorem node_182000_3960_1 : Node 720719999 26847 Allowed 182000 3960 1 :=
  prune (by decide) (by decide)
theorem ord_17_51481_51480 : Order 17 51481 51480 := by
  have h0 := Residue.one 17 51481
  have h1 : Residue 17 51481 1 17 := h0.bit (t:=0) rfl
  have h3 : Residue 17 51481 3 4913 := h1.bit (t:=0) rfl
  have h6 : Residue 17 51481 6 44461 := h3.sq (t:=468) rfl
  have h12 : Residue 17 51481 12 13083 := h6.sq (t:=38398) rfl
  have h25 : Residue 17 51481 25 45512 := h12.bit (t:=56521) rfl
  have h50 : Residue 17 51481 50 4109 := h25.sq (t:=40235) rfl
  have h100 : Residue 17 51481 100 49594 := h50.sq (t:=327) rfl
  have h201 : Residue 17 51481 201 42898 := h100.bit (t:=812194) rfl
  have h402 : Residue 17 51481 402 50059 := h201.sq (t:=35745) rfl
  have h804 : Residue 17 51481 804 14325 := h402.sq (t:=48676) rfl
  have h1608 : Residue 17 51481 1608 2359 := h804.sq (t:=3986) rfl
  have h3217 : Residue 17 51481 3217 32380 := h1608.bit (t:=1837) rfl
  have h6435 : Residue 17 51481 6435 40018 := h3217.bit (t:=346222) rfl
  have h12870 : Residue 17 51481 12870 20857 := h6435.sq (t:=31107) rfl
  have h25740 : Residue 17 51481 25740 51480 := h12870.sq (t:=8449) rfl
  have h51480 : Residue 17 51481 51480 1 := h25740.sq (t:=51479) rfl
  have f2 : Tests 17 51481 51480 2 := Tests.leaf primeTwo.arith (t:=25740) rfl
    (h25740.miss (by decide) (by decide) (by decide))
  have h2 : Residue 17 51481 2 289 := h1.sq (t:=0) rfl
  have h4 : Residue 17 51481 4 32040 := h2.sq (t:=1) rfl
  have h8 : Residue 17 51481 8 30460 := h4.sq (t:=19940) rfl
  have h16 : Residue 17 51481 16 21018 := h8.sq (t:=18022) rfl
  have h33 : Residue 17 51481 33 15152 := h16.bit (t:=145876) rfl
  have h67 : Residue 17 51481 67 35196 := h33.bit (t:=75812) rfl
  have h134 : Residue 17 51481 134 22594 := h67.sq (t:=24062) rfl
  have h268 : Residue 17 51481 268 3240 := h134.sq (t:=9916) rfl
  have h536 : Residue 17 51481 536 46957 := h268.sq (t:=203) rfl
  have h1072 : Residue 17 51481 1072 28619 := h536.sq (t:=42830) rfl
  have h2145 : Residue 17 51481 2145 44553 := h1072.bit (t:=270464) rfl
  have h4290 : Residue 17 51481 4290 16892 := h2145.sq (t:=38557) rfl
  have h8580 : Residue 17 51481 8580 31962 := h4290.sq (t:=5542) rfl
  have h17160 : Residue 17 51481 17160 31961 := h8580.sq (t:=19843) rfl
  have f3 : Tests 17 51481 51480 3 := Tests.leaf primeThree.arith (t:=17160) rfl
    (h17160.miss (by decide) (by decide) (by decide))
  have h5 : Residue 17 51481 5 29870 := h2.bit (t:=27) rfl
  have h10 : Residue 17 51481 10 51170 := h5.sq (t:=17330) rfl
  have h20 : Residue 17 51481 20 45240 := h10.sq (t:=50860) rfl
  have h40 : Residue 17 51481 40 30445 := h20.sq (t:=39755) rfl
  have h80 : Residue 17 51481 80 34101 := h40.sq (t:=18004) rfl
  have h160 : Residue 17 51481 160 25373 := h80.sq (t:=22588) rfl
  have h321 : Residue 17 51481 321 17922 := h160.bit (t:=212591) rfl
  have h643 : Residue 17 51481 643 35163 := h321.bit (t:=106065) rfl
  have h1287 : Residue 17 51481 1287 38259 := h643.bit (t:=408294) rfl
  have h2574 : Residue 17 51481 2574 43289 := h1287.sq (t:=28432) rfl
  have h5148 : Residue 17 51481 5148 29121 := h2574.sq (t:=36400) rfl
  have h10296 : Residue 17 51481 10296 37609 := h5148.sq (t:=16472) rfl
  have f5 : Tests 17 51481 51480 5 := Tests.leaf five_prime.arith (t:=10296) rfl
    (h10296.miss (by decide) (by decide) (by decide))
  have h9 : Residue 17 51481 9 3010 := h4.bit (t:=338990) rfl
  have h18 : Residue 17 51481 18 50925 := h9.sq (t:=175) rfl
  have h36 : Residue 17 51481 36 250 := h18.sq (t:=50375) rfl
  have h73 : Residue 17 51481 73 32880 := h36.bit (t:=20) rfl
  have h146 : Residue 17 51481 146 44881 := h73.sq (t:=20999) rfl
  have h292 : Residue 17 51481 292 7074 := h146.sq (t:=39127) rfl
  have h585 : Residue 17 51481 585 33048 := h292.bit (t:=16524) rfl
  have h1170 : Residue 17 51481 1170 889 := h585.sq (t:=21215) rfl
  have h2340 : Residue 17 51481 2340 18106 := h1170.sq (t:=15) rfl
  have h4680 : Residue 17 51481 4680 47709 := h2340.sq (t:=6367) rfl
  have f11 : Tests 17 51481 51480 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=4680) rfl
    (h4680.miss (by decide) (by decide) (by decide))
  have h7 : Residue 17 51481 7 35103 := h3.bit (t:=7970) rfl
  have h15 : Residue 17 51481 15 28491 := h7.bit (t:=406902) rfl
  have h30 : Residue 17 51481 30 36154 := h15.sq (t:=15767) rfl
  have h61 : Residue 17 51481 61 699 := h30.bit (t:=431633) rfl
  have h123 : Residue 17 51481 123 17776 := h61.bit (t:=161) rfl
  have h247 : Residue 17 51481 247 31528 := h123.bit (t:=104344) rfl
  have h495 : Residue 17 51481 495 24926 := h247.bit (t:=328242) rfl
  have h990 : Residue 17 51481 990 32768 := h495.sq (t:=12068) rfl
  have h1980 : Residue 17 51481 1980 2607 := h990.sq (t:=20857) rfl
  have h3960 : Residue 17 51481 3960 957 := h1980.sq (t:=132) rfl
  have f13 : Tests 17 51481 51480 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=3960) rfl
    (h3960.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h51480 (((f2.pair f2).pair (f2.pair f3)).pair ((f3.pair f5).pair (f11.pair f13)))

theorem prime_51481 : Prime 51481 := lucas (a:=17) (k:=51480) (by decide) rfl ord_17_51481_51480

theorem test_14000_51481 : Case 720719999 Allowed 51481 14000 1 := by
  exact lower_tail (by decide)

theorem node_14000_51480_1 : Node 720719999 26847 Allowed 14000 51480 1 :=
  leaf (major (b:=1) prime_51481 rfl test_14000_51481)
theorem node_14000_3960_13 : Node 720719999 26847 Allowed 14000 3960 13 :=
  fork (r:=13) (m:=1) (a:=14000) (b:=3960) Spectrum.Records.prime_13 node_182000_3960_1 node_14000_51480_1
theorem node_14000_360_143 : Node 720719999 26847 Allowed 14000 360 143 :=
  fork (r:=11) (m:=13) (a:=14000) (b:=360) Spectrum.Records.prime_11 node_154000_360_13 node_14000_3960_13
theorem node_286000_2520_1 : Node 720719999 26847 Allowed 286000 2520 1 :=
  prune (by decide) (by decide)
theorem node_22000_32760_1 : Node 720719999 26847 Allowed 22000 32760 1 :=
  leaf (split_factor (a:=181) (b:=181) (tiny (r:=181) (by decide) (by decide)) (tiny (r:=181) (by decide) (by decide)))
theorem node_22000_2520_13 : Node 720719999 26847 Allowed 22000 2520 13 :=
  fork (r:=13) (m:=1) (a:=22000) (b:=2520) Spectrum.Records.prime_13 node_286000_2520_1 node_22000_32760_1
theorem node_26000_27720_1 : Node 720719999 26847 Allowed 26000 27720 1 :=
  leaf (split_factor (a:=19) (b:=1459) (tiny (r:=19) (by decide) (by decide)) (tiny (r:=1459) (by decide) (by decide)))
theorem node_2000_360360_1 : Node 720719999 26847 Allowed 2000 360360 1 :=
  leaf (split_factor (a:=89) (b:=4049) (tiny (r:=89) (by decide) (by decide)) (tiny (r:=4049) (by decide) (by decide)))
theorem node_2000_27720_13 : Node 720719999 26847 Allowed 2000 27720 13 :=
  fork (r:=13) (m:=1) (a:=2000) (b:=27720) Spectrum.Records.prime_13 node_26000_27720_1 node_2000_360360_1
theorem node_2000_2520_143 : Node 720719999 26847 Allowed 2000 2520 143 :=
  fork (r:=11) (m:=13) (a:=2000) (b:=2520) Spectrum.Records.prime_11 node_22000_2520_13 node_2000_27720_13
theorem node_2000_360_1001 : Node 720719999 26847 Allowed 2000 360 1001 :=
  fork (r:=7) (m:=143) (a:=2000) (b:=360) Spectrum.Records.prime_7 node_14000_360_143 node_2000_2520_143
theorem node_2000_72_5005 : Node 720719999 26847 Allowed 2000 72 5005 :=
  fork (r:=5) (m:=1001) (a:=2000) (b:=72) five_prime node_10000_72_1001 node_2000_360_1001
theorem node_30800_1800_13 : Node 720719999 26847 Allowed 30800 1800 13 :=
  prune (by decide) (by decide)
theorem node_36400_19800_1 : Node 720719999 26847 Allowed 36400 19800 1 :=
  prune (by decide) (by decide)
theorem ord_29_257401_257400 : Order 29 257401 257400 := by
  have h0 := Residue.one 29 257401
  have h1 : Residue 29 257401 1 29 := h0.bit (t:=0) rfl
  have h3 : Residue 29 257401 3 24389 := h1.bit (t:=0) rfl
  have h7 : Residue 29 257401 7 148294 := h3.bit (t:=67015) rfl
  have h15 : Residue 29 257401 15 79623 := h7.bit (t:=2477621) rfl
  have h31 : Residue 29 257401 31 257268 := h15.bit (t:=714273) rfl
  have h62 : Residue 29 257401 62 17689 := h31.sq (t:=257135) rfl
  have h125 : Residue 29 257401 125 220857 := h62.bit (t:=35252) rfl
  have h251 : Residue 29 257401 251 157085 := h125.bit (t:=5495536) rfl
  have h502 : Residue 29 257401 502 207761 := h251.sq (t:=95864) rfl
  have h1005 : Residue 29 257401 1005 92780 := h502.bit (t:=4863129) rfl
  have h2010 : Residue 29 257401 2010 124158 := h1005.sq (t:=33442) rfl
  have h4021 : Residue 29 257401 4021 130607 := h2010.bit (t:=1736749) rfl
  have h8043 : Residue 29 257401 8043 66166 := h4021.bit (t:=1921855) rfl
  have h16087 : Residue 29 257401 16087 35285 := h8043.bit (t:=493239) rfl
  have h32175 : Residue 29 257401 32175 9854 := h16087.bit (t:=140271) rfl
  have h64350 : Residue 29 257401 64350 61139 := h32175.sq (t:=377) rfl
  have h128700 : Residue 29 257401 128700 257400 := h64350.sq (t:=14521) rfl
  have h257400 : Residue 29 257401 257400 1 := h128700.sq (t:=257399) rfl
  have f2 : Tests 29 257401 257400 2 := Tests.leaf primeTwo.arith (t:=128700) rfl
    (h128700.miss (by decide) (by decide) (by decide))
  have h2 : Residue 29 257401 2 841 := h1.sq (t:=0) rfl
  have h5 : Residue 29 257401 5 176470 := h2.bit (t:=79) rfl
  have h10 : Residue 29 257401 10 915 := h5.sq (t:=120985) rfl
  have h20 : Residue 29 257401 20 65022 := h10.sq (t:=3) rfl
  have h41 : Residue 29 257401 41 135706 := h20.bit (t:=476330) rfl
  have h83 : Residue 29 257401 83 256799 := h41.bit (t:=2074845) rfl
  have h167 : Residue 29 257401 167 213676 := h83.bit (t:=7429753) rfl
  have h335 : Residue 29 257401 335 217725 := h167.bit (t:=5143979) rfl
  have h670 : Residue 29 257401 670 177861 := h335.sq (t:=184164) rfl
  have h1340 : Residue 29 257401 1340 209822 := h670.sq (t:=122899) rfl
  have h2681 : Residue 29 257401 2681 237944 := h1340.bit (t:=4960092) rfl
  have h5362 : Residue 29 257401 5362 195379 := h2681.sq (t:=219957) rfl
  have h10725 : Residue 29 257401 10725 106646 := h5362.bit (t:=4300743) rfl
  have h21450 : Residue 29 257401 21450 106131 := h10725.sq (t:=44185) rfl
  have h42900 : Residue 29 257401 42900 178802 := h21450.sq (t:=43759) rfl
  have h85800 : Residue 29 257401 85800 178801 := h42900.sq (t:=124203) rfl
  have f3 : Tests 29 257401 257400 3 := Tests.leaf primeThree.arith (t:=85800) rfl
    (h85800.miss (by decide) (by decide) (by decide))
  have h6 : Residue 29 257401 6 227011 := h3.sq (t:=2310) rfl
  have h12 : Residue 29 257401 12 254713 := h6.sq (t:=200208) rfl
  have h25 : Residue 29 257401 25 10562 := h12.bit (t:=7309539) rfl
  have h50 : Residue 29 257401 50 101211 := h25.sq (t:=433) rfl
  have h100 : Residue 29 257401 100 136325 := h50.sq (t:=39796) rfl
  have h201 : Residue 29 257401 201 73508 := h100.bit (t:=2093817) rfl
  have h402 : Residue 29 257401 402 64272 := h201.sq (t:=20992) rfl
  have h804 : Residue 29 257401 804 118736 := h402.sq (t:=16048) rfl
  have h1608 : Residue 29 257401 1608 127525 := h804.sq (t:=54771) rfl
  have h3217 : Residue 29 257401 3217 110702 := h1608.bit (t:=1832223) rfl
  have h6435 : Residue 29 257401 6435 5418 := h3217.bit (t:=1380698) rfl
  have h12870 : Residue 29 257401 12870 11010 := h6435.sq (t:=114) rfl
  have h25740 : Residue 29 257401 25740 241630 := h12870.sq (t:=470) rfl
  have h51480 : Residue 29 257401 51480 75075 := h25740.sq (t:=226825) rfl
  have f5 : Tests 29 257401 257400 5 := Tests.leaf five_prime.arith (t:=51480) rfl
    (h51480.miss (by decide) (by decide) (by decide))
  have h11 : Residue 29 257401 11 26535 := h5.bit (t:=3508565) rfl
  have h22 : Residue 29 257401 22 114490 := h11.sq (t:=2735) rfl
  have h45 : Residue 29 257401 45 16496 := h22.bit (t:=1476804) rfl
  have h91 : Residue 29 257401 91 22606 := h45.bit (t:=30658) rfl
  have h182 : Residue 29 257401 182 90251 := h91.sq (t:=1985) rfl
  have h365 : Residue 29 257401 365 39948 := h182.bit (t:=917681) rfl
  have h731 : Residue 29 257401 731 25621 := h365.bit (t:=179795) rfl
  have h1462 : Residue 29 257401 1462 63091 := h731.sq (t:=2550) rfl
  have h2925 : Residue 29 257401 2925 216491 := h1462.bit (t:=448458) rfl
  have h5850 : Residue 29 257401 5850 6798 := h2925.sq (t:=182083) rfl
  have h11700 : Residue 29 257401 11700 138025 := h5850.sq (t:=179) rfl
  have h23400 : Residue 29 257401 23400 137813 := h11700.sq (t:=74012) rfl
  have f11 : Tests 29 257401 257400 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=23400) rfl
    (h23400.miss (by decide) (by decide) (by decide))
  have h4 : Residue 29 257401 4 192479 := h2.sq (t:=2) rfl
  have h9 : Residue 29 257401 9 133170 := h4.bit (t:=4174019) rfl
  have h19 : Residue 29 257401 19 99877 := h9.bit (t:=1998023) rfl
  have h38 : Residue 29 257401 38 96775 := h19.sq (t:=38754) rfl
  have h77 : Residue 29 257401 77 210376 := h38.bit (t:=1055149) rfl
  have h154 : Residue 29 257401 154 18634 := h77.sq (t:=171942) rfl
  have h309 : Residue 29 257401 309 25604 := h154.bit (t:=39120) rfl
  have h618 : Residue 29 257401 618 221870 := h309.sq (t:=2546) rfl
  have h1237 : Residue 29 257401 1237 190436 := h618.bit (t:=5546064) rfl
  have h2475 : Residue 29 257401 2475 120102 := h1237.bit (t:=4085882) rfl
  have h4950 : Residue 29 257401 4950 253166 := h2475.sq (t:=56038) rfl
  have h9900 : Residue 29 257401 9900 174556 := h4950.sq (t:=249000) rfl
  have h19800 : Residue 29 257401 19800 211162 := h9900.sq (t:=118374) rfl
  have f13 : Tests 29 257401 257400 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=19800) rfl
    (h19800.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h257400 (((f2.pair f2).pair (f2.pair f3)).pair ((f3.pair f5).pair (f5.pair (f11.pair f13))))

theorem prime_257401 : Prime 257401 := lucas (a:=29) (k:=257400) (by decide) rfl ord_29_257401_257400

theorem test_2800_257401 : Case 720719999 Allowed 257401 2800 1 := by
  have h0 := Residue.one 2801 66255274801
  have h1 : Residue 2801 66255274801 1 2801 := h0.bit (t:=0) rfl
  have h2 : Residue 2801 66255274801 2 7845601 := h1.sq (t:=0) rfl
  have h5 : Residue 2801 66255274801 5 28874106975 := h2.bit (t:=2602226) rfl
  have h10 : Residue 2801 66255274801 10 40055277435 := h5.sq (t:=12583361190) rfl
  have h20 : Residue 2801 66255274801 20 30213832451 := h10.sq (t:=24215811574) rfl
  have h41 : Residue 2801 66255274801 41 35280346507 := h20.bit (t:=38592621692494) rfl
  have h82 : Residue 2801 66255274801 82 57663508080 := h41.sq (t:=18786471769) rfl
  have h164 : Residue 2801 66255274801 164 43579440114 := h82.sq (t:=50185893486) rfl
  have h329 : Residue 2801 66255274801 329 37737611886 := h164.bit (t:=80288980241910) rfl
  have h658 : Residue 2801 66255274801 658 28088503685 := h329.sq (t:=21494550511) rfl
  have h1316 : Residue 2801 66255274801 1316 37339946573 := h658.sq (t:=11907943052) rfl
  have h2632 : Residue 2801 66255274801 2632 19480300231 := h1316.sq (t:=21043933698) rfl
  have h5265 : Residue 2801 66255274801 5265 33405805801 := h2632.bit (t:=16042939330360) rfl
  have h10530 : Residue 2801 66255274801 10530 28435791029 := h5265.sq (t:=16843154972) rfl
  have h21061 : Residue 2801 66255274801 21061 46098513318 := h10530.bit (t:=34184031279923) rfl
  have h42123 : Residue 2801 66255274801 42123 34212082107 := h21061.bit (t:=89839326682617) rfl
  have h84247 : Residue 2801 66255274801 84247 34929963587 := h42123.bit (t:=49482503095462) rfl
  have h168495 : Residue 2801 66255274801 168495 15142068226 := h84247.bit (t:=51580899935143) rfl
  have h336990 : Residue 2801 66255274801 336990 46107862756 := h168495.sq (t:=3460588320) rfl
  have h673980 : Residue 2801 66255274801 673980 38042513669 := h336990.sq (t:=32087030267) rfl
  have h1347961 : Residue 2801 66255274801 1347961 55829456630 := h673980.bit (t:=61183041116931) rfl
  have h2695923 : Residue 2801 66255274801 2695923 51630429241 := h1347961.bit (t:=131770881514459) rfl
  have h5391847 : Residue 2801 66255274801 5391847 21514291214 := h2695923.bit (t:=112694863160067) rfl
  have h10783694 : Residue 2801 66255274801 10783694 65461492646 := h5391847.sq (t:=6986081150) rfl
  have h21567388 : Residue 2801 66255274801 21567388 61049041189 := h10783694.sq (t:=64677220527) rfl
  have h43134776 : Residue 2801 66255274801 43134776 13476797427 := h21567388.sq (t:=56251905094) rfl
  have h86269553 : Residue 2801 66255274801 86269553 26406952932 := h43134776.bit (t:=7678317212997) rfl
  have h172539107 : Residue 2801 66255274801 172539107 17569428366 := h86269553.bit (t:=29480118977058) rfl
  have h345078215 : Residue 2801 66255274801 345078215 10674554674 := h172539107.bit (t:=13049921898482) rfl
  have h690156431 : Residue 2801 66255274801 690156431 52934598659 := h345078215.bit (t:=4817172308817) rfl
  have h1380312862 : Residue 2801 66255274801 1380312862 55915345942 := h690156431.sq (t:=42292055139) rfl
  have h2760625725 : Residue 2801 66255274801 2760625725 29136001247 := h1380312862.bit (t:=132176632053717) rfl
  have h5521251450 : Residue 2801 66255274801 5521251450 44004049094 := h2760625725.sq (t:=12812663915) rfl
  have h11042502900 : Residue 2801 66255274801 11042502900 66255274800 := h5521251450.sq (t:=29225693236) rfl
  have h22085005800 : Residue 2801 66255274801 22085005800 1 := h11042502900.sq (t:=66255274799) rfl
  exact early_square (a:=257400) (i:=22085005800) (q:=2801) (m:=66255274801) (by decide) rfl (by decide) rfl rfl h22085005800

theorem node_2800_257400_1 : Node 720719999 26847 Allowed 2800 257400 1 :=
  leaf (major (b:=1) prime_257401 rfl test_2800_257401)
theorem node_2800_19800_13 : Node 720719999 26847 Allowed 2800 19800 13 :=
  fork (r:=13) (m:=1) (a:=2800) (b:=19800) Spectrum.Records.prime_13 node_36400_19800_1 node_2800_257400_1
theorem node_2800_1800_143 : Node 720719999 26847 Allowed 2800 1800 143 :=
  fork (r:=11) (m:=13) (a:=2800) (b:=1800) Spectrum.Records.prime_11 node_30800_1800_13 node_2800_19800_13
theorem node_57200_12600_1 : Node 720719999 26847 Allowed 57200 12600 1 :=
  prune (by decide) (by decide)
theorem node_4400_163800_1 : Node 720719999 26847 Allowed 4400 163800 1 :=
  leaf (split_factor (a:=11) (b:=14891) (tiny (r:=11) (by decide) (by decide)) (tiny (r:=14891) (by decide) (by decide)))
theorem node_4400_12600_13 : Node 720719999 26847 Allowed 4400 12600 13 :=
  fork (r:=13) (m:=1) (a:=4400) (b:=12600) Spectrum.Records.prime_13 node_57200_12600_1 node_4400_163800_1
theorem node_5200_138600_1 : Node 720719999 26847 Allowed 5200 138600 1 :=
  leaf (split_factor (a:=527) (b:=263) (tiny (r:=527) (by decide) (by decide)) (tiny (r:=263) (by decide) (by decide)))
theorem ord_2_173_172 : Order 2 173 172 := by
  have h0 := Residue.one 2 173
  have h1 : Residue 2 173 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 173 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 173 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 173 10 159 := h5.sq (t:=5) rfl
  have h21 : Residue 2 173 21 46 := h10.bit (t:=292) rfl
  have h43 : Residue 2 173 43 80 := h21.bit (t:=24) rfl
  have h86 : Residue 2 173 86 172 := h43.sq (t:=36) rfl
  have h172 : Residue 2 173 172 1 := h86.sq (t:=171) rfl
  have f2 : Tests 2 173 172 2 := Tests.leaf primeTwo.arith (t:=86) rfl
    (h86.miss (by decide) (by decide) (by decide))
  have h4 : Residue 2 173 4 16 := h2.sq (t:=0) rfl
  have f43 : Tests 2 173 172 43 := Tests.leaf prime_43.arith (t:=4) rfl
    (h4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h172 (f2.pair (f2.pair f43))

theorem prime_173 : Prime 173 := lucas (a:=2) (k:=172) (by decide) rfl ord_2_173_172

theorem ord_2_347_346 : Order 2 347 346 := by
  have h0 := Residue.one 2 347
  have h1 : Residue 2 347 1 2 := h0.bit (t:=0) rfl
  have h2 : Residue 2 347 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 347 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 347 10 330 := h5.sq (t:=2) rfl
  have h21 : Residue 2 347 21 231 := h10.bit (t:=627) rfl
  have h43 : Residue 2 347 43 193 := h21.bit (t:=307) rfl
  have h86 : Residue 2 347 86 120 := h43.sq (t:=107) rfl
  have h173 : Residue 2 347 173 346 := h86.bit (t:=82) rfl
  have h346 : Residue 2 347 346 1 := h173.sq (t:=345) rfl
  have f2 : Tests 2 347 346 2 := Tests.leaf primeTwo.arith (t:=173) rfl
    (h173.miss (by decide) (by decide) (by decide))
  have f173 : Tests 2 347 346 173 := Tests.leaf prime_173.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h346 (f2.pair f173)

theorem prime_347 : Prime 347 := lucas (a:=2) (k:=346) (by decide) rfl ord_2_347_346

theorem ord_2_15269_15268 : Order 2 15269 15268 := by
  have h0 := Residue.one 2 15269
  have h1 : Residue 2 15269 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 15269 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 15269 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 15269 14 1115 := h7.sq (t:=1) rfl
  have h29 : Residue 2 15269 29 12872 := h14.bit (t:=162) rfl
  have h59 : Residue 2 15269 59 8930 := h29.bit (t:=21702) rfl
  have h119 : Residue 2 15269 119 5095 := h59.bit (t:=10445) rfl
  have h238 : Residue 2 15269 238 1725 := h119.sq (t:=1700) rfl
  have h477 : Residue 2 15269 477 11609 := h238.bit (t:=389) rfl
  have h954 : Residue 2 15269 954 4687 := h477.sq (t:=8826) rfl
  have h1908 : Residue 2 15269 1908 11147 := h954.sq (t:=1438) rfl
  have h3817 : Residue 2 15269 3817 8243 := h1908.bit (t:=16275) rfl
  have h7634 : Residue 2 15269 7634 15268 := h3817.sq (t:=4449) rfl
  have h15268 : Residue 2 15269 15268 1 := h7634.sq (t:=15267) rfl
  have f2 : Tests 2 15269 15268 2 := Tests.leaf primeTwo.arith (t:=7634) rfl
    (h7634.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 15269 2 4 := h1.sq (t:=0) rfl
  have h5 : Residue 2 15269 5 32 := h2.bit (t:=0) rfl
  have h10 : Residue 2 15269 10 1024 := h5.sq (t:=0) rfl
  have h21 : Residue 2 15269 21 5299 := h10.bit (t:=137) rfl
  have h43 : Residue 2 15269 43 14689 := h21.bit (t:=3677) rfl
  have h86 : Residue 2 15269 86 482 := h43.sq (t:=14131) rfl
  have h173 : Residue 2 15269 173 6578 := h86.bit (t:=30) rfl
  have h347 : Residue 2 15269 347 10745 := h173.bit (t:=5667) rfl
  have h694 : Residue 2 15269 694 6116 := h347.sq (t:=7561) rfl
  have h1388 : Residue 2 15269 1388 11675 := h694.sq (t:=2449) rfl
  have f11 : Tests 2 15269 15268 11 := Tests.leaf Spectrum.Records.prime_11.arith (t:=1388) rfl
    (h1388.miss (by decide) (by decide) (by decide))
  have h11 : Residue 2 15269 11 2048 := h5.bit (t:=0) rfl
  have h22 : Residue 2 15269 22 10598 := h11.sq (t:=274) rfl
  have h44 : Residue 2 15269 44 14109 := h22.sq (t:=7355) rfl
  have f347 : Tests 2 15269 15268 347 := Tests.leaf prime_347.arith (t:=44) rfl
    (h44.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h15268 ((f2.pair f2).pair (f11.pair f347))

theorem prime_15269 : Prime 15269 := lucas (a:=2) (k:=15268) (by decide) rfl ord_2_15269_15268

theorem ord_2_30539_30538 : Order 2 30539 30538 := by
  have h0 := Residue.one 2 30539
  have h1 : Residue 2 30539 1 2 := h0.bit (t:=0) rfl
  have h3 : Residue 2 30539 3 8 := h1.bit (t:=0) rfl
  have h7 : Residue 2 30539 7 128 := h3.bit (t:=0) rfl
  have h14 : Residue 2 30539 14 16384 := h7.sq (t:=0) rfl
  have h29 : Residue 2 30539 29 25831 := h14.bit (t:=17579) rfl
  have h59 : Residue 2 30539 59 18439 := h29.bit (t:=43697) rfl
  have h119 : Residue 2 30539 119 12068 := h59.bit (t:=22266) rfl
  have h238 : Residue 2 30539 238 26672 := h119.sq (t:=4768) rfl
  have h477 : Residue 2 30539 477 9697 := h238.bit (t:=46589) rfl
  have h954 : Residue 2 30539 954 2228 := h477.sq (t:=3079) rfl
  have h1908 : Residue 2 30539 1908 16666 := h954.sq (t:=162) rfl
  have h3817 : Residue 2 30539 3817 6702 := h1908.bit (t:=18190) rfl
  have h7634 : Residue 2 30539 7634 24474 := h3817.sq (t:=1470) rfl
  have h15269 : Residue 2 30539 15269 30538 := h7634.bit (t:=39226) rfl
  have h30538 : Residue 2 30539 30538 1 := h15269.sq (t:=30537) rfl
  have f2 : Tests 2 30539 30538 2 := Tests.leaf primeTwo.arith (t:=15269) rfl
    (h15269.miss (by decide) (by decide) (by decide))
  have h2 : Residue 2 30539 2 4 := h1.sq (t:=0) rfl
  have f15269 : Tests 2 30539 30538 15269 := Tests.leaf prime_15269.arith (t:=2) rfl
    (h2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h30538 (f2.pair f15269)

theorem prime_30539 : Prime 30539 := lucas (a:=2) (k:=30538) (by decide) rfl ord_2_30539_30538

theorem test_400_30539 : Case 720719999 Allowed 30539 400 59 := by
  exact lower_tail (by decide)

theorem node_400_1801800_1 : Node 720719999 26847 Allowed 400 1801800 1 :=
  leaf (split_factor (a:=30539) (b:=59) (major (b:=59) prime_30539 rfl test_400_30539) (tiny (r:=59) (by decide) (by decide)))
theorem node_400_138600_13 : Node 720719999 26847 Allowed 400 138600 13 :=
  fork (r:=13) (m:=1) (a:=400) (b:=138600) Spectrum.Records.prime_13 node_5200_138600_1 node_400_1801800_1
theorem node_400_12600_143 : Node 720719999 26847 Allowed 400 12600 143 :=
  fork (r:=11) (m:=13) (a:=400) (b:=12600) Spectrum.Records.prime_11 node_4400_12600_13 node_400_138600_13
theorem node_400_1800_1001 : Node 720719999 26847 Allowed 400 1800 1001 :=
  fork (r:=7) (m:=143) (a:=400) (b:=1800) Spectrum.Records.prime_7 node_2800_1800_143 node_400_12600_143
theorem node_400_360_5005 : Node 720719999 26847 Allowed 400 360 5005 :=
  fork (r:=5) (m:=1001) (a:=400) (b:=360) five_prime node_2000_360_1001 node_400_1800_1001
theorem node_400_72_25025 : Node 720719999 26847 Allowed 400 72 25025 :=
  fork (r:=5) (m:=5005) (a:=400) (b:=72) five_prime node_2000_72_5005 node_400_360_5005
theorem node_80080_9000_1 : Node 720719999 26847 Allowed 80080 9000 1 :=
  prune (by decide) (by decide)
theorem node_6160_117000_1 : Node 720719999 26847 Allowed 6160 117000 1 :=
  leaf (split_factor (a:=23) (b:=5087) (tiny (r:=23) (by decide) (by decide)) (tiny (r:=5087) (by decide) (by decide)))
theorem node_6160_9000_13 : Node 720719999 26847 Allowed 6160 9000 13 :=
  fork (r:=13) (m:=1) (a:=6160) (b:=9000) Spectrum.Records.prime_13 node_80080_9000_1 node_6160_117000_1
theorem node_7280_99000_1 : Node 720719999 26847 Allowed 7280 99000 1 :=
  leaf (split_factor (a:=7) (b:=14143) (tiny (r:=7) (by decide) (by decide)) (tiny (r:=14143) (by decide) (by decide)))
theorem node_560_1287000_1 : Node 720719999 26847 Allowed 560 1287000 1 :=
  leaf (split_factor (a:=6533) (b:=197) (tiny (r:=6533) (by decide) (by decide)) (tiny (r:=197) (by decide) (by decide)))
theorem node_560_99000_13 : Node 720719999 26847 Allowed 560 99000 13 :=
  fork (r:=13) (m:=1) (a:=560) (b:=99000) Spectrum.Records.prime_13 node_7280_99000_1 node_560_1287000_1
theorem node_560_9000_143 : Node 720719999 26847 Allowed 560 9000 143 :=
  fork (r:=11) (m:=13) (a:=560) (b:=9000) Spectrum.Records.prime_11 node_6160_9000_13 node_560_99000_13
theorem node_11440_63000_1 : Node 720719999 26847 Allowed 11440 63000 1 :=
  leaf (split_factor (a:=251) (b:=251) (tiny (r:=251) (by decide) (by decide)) (tiny (r:=251) (by decide) (by decide)))
theorem ord_41_819001_819000 : Order 41 819001 819000 := by
  have h0 := Residue.one 41 819001
  have h1 : Residue 41 819001 1 41 := h0.bit (t:=0) rfl
  have h3 : Residue 41 819001 3 68921 := h1.bit (t:=0) rfl
  have h6 : Residue 41 819001 6 717442 := h3.sq (t:=5799) rfl
  have h12 : Residue 41 819001 12 550888 := h6.sq (t:=628476) rfl
  have h24 : Residue 41 819001 24 43998 := h12.sq (t:=370546) rfl
  have h49 : Residue 41 819001 49 216255 := h24.bit (t:=96909) rfl
  have h99 : Residue 41 819001 99 387862 := h49.bit (t:=2341163) rfl
  have h199 : Residue 41 819001 199 442783 := h99.bit (t:=7531021) rfl
  have h399 : Residue 41 819001 399 449853 := h199.bit (t:=9814796) rfl
  have h799 : Residue 41 819001 799 223241 := h399.bit (t:=10130728) rfl
  have h1599 : Residue 41 819001 1599 558455 := h799.bit (t:=2494866) rfl
  have h3199 : Residue 41 819001 3199 75405 := h1599.bit (t:=15612620) rfl
  have h6398 : Residue 41 819001 6398 409083 := h3199.sq (t:=6942) rfl
  have h12796 : Residue 41 819001 12796 788557 := h6398.sq (t:=204332) rfl
  have h25593 : Residue 41 819001 25593 314178 := h12796.bit (t:=31129031) rfl
  have h51187 : Residue 41 819001 51187 711634 := h25593.bit (t:=4941410) rfl
  have h102375 : Residue 41 819001 102375 569163 := h51187.bit (t:=25352033) rfl
  have h204750 : Residue 41 819001 204750 503031 := h102375.sq (t:=395538) rfl
  have h409500 : Residue 41 819001 409500 819000 := h204750.sq (t:=308961) rfl
  have h819000 : Residue 41 819001 819000 1 := h409500.sq (t:=818999) rfl
  have f2 : Tests 41 819001 819000 2 := Tests.leaf primeTwo.arith (t:=409500) rfl
    (h409500.miss (by decide) (by decide) (by decide))
  have h2 : Residue 41 819001 2 1681 := h1.sq (t:=0) rfl
  have h4 : Residue 41 819001 4 368758 := h2.sq (t:=3) rfl
  have h8 : Residue 41 819001 8 450530 := h4.sq (t:=166034) rfl
  have h16 : Residue 41 819001 16 168065 := h8.sq (t:=247835) rfl
  have h33 : Residue 41 819001 33 733211 := h16.bit (t:=1414014) rfl
  have h66 : Residue 41 819001 66 381114 := h33.sq (t:=656407) rfl
  have h133 : Residue 41 819001 133 461584 := h66.bit (t:=7271252) rfl
  have h266 : Residue 41 819001 266 773911 := h133.sq (t:=260145) rfl
  have h533 : Residue 41 819001 533 329321 := h266.bit (t:=29983440) rfl
  have h1066 : Residue 41 819001 1066 208621 := h533.sq (t:=132420) rfl
  have h2132 : Residue 41 819001 2132 189500 := h1066.sq (t:=53141) rfl
  have h4265 : Residue 41 819001 4265 514298 := h2132.bit (t:=1797702) rfl
  have h8531 : Residue 41 819001 8531 296711 := h4265.bit (t:=13241253) rfl
  have h17062 : Residue 41 819001 17062 543028 := h8531.sq (t:=107493) rfl
  have h34125 : Residue 41 819001 34125 672190 := h17062.bit (t:=14761954) rfl
  have h68250 : Residue 41 819001 68250 639405 := h34125.sq (t:=551695) rfl
  have h136500 : Residue 41 819001 136500 6833 := h68250.sq (t:=499192) rfl
  have h273000 : Residue 41 819001 273000 6832 := h136500.sq (t:=57) rfl
  have f3 : Tests 41 819001 819000 3 := Tests.leaf primeThree.arith (t:=273000) rfl
    (h273000.miss (by decide) (by decide) (by decide))
  have h9 : Residue 41 819001 9 453708 := h4.bit (t:=6807416) rfl
  have h19 : Residue 41 819001 19 76722 := h9.bit (t:=10305102) rfl
  have h39 : Residue 41 819001 39 213972 := h19.bit (t:=294672) rfl
  have h79 : Residue 41 819001 79 129151 := h39.bit (t:=2291993) rfl
  have h159 : Residue 41 819001 159 273825 := h79.bit (t:=835016) rfl
  have h319 : Residue 41 819001 319 401046 := h159.bit (t:=3753579) rfl
  have h639 : Residue 41 819001 639 31052 := h319.bit (t:=8051704) rfl
  have h1279 : Residue 41 819001 1279 116594 := h639.bit (t:=48270) rfl
  have h2559 : Residue 41 819001 2559 110739 := h1279.bit (t:=680537) rfl
  have h5118 : Residue 41 819001 5118 224148 := h2559.sq (t:=14973) rfl
  have h10237 : Residue 41 819001 10237 426884 := h5118.bit (t:=2515180) rfl
  have h20475 : Residue 41 819001 20475 396085 := h10237.bit (t:=9122611) rfl
  have h40950 : Residue 41 819001 40950 409671 := h20475.sq (t:=191554) rfl
  have h81900 : Residue 41 819001 81900 643321 := h40950.sq (t:=204920) rfl
  have h163800 : Residue 41 819001 163800 228716 := h81900.sq (t:=505325) rfl
  have f5 : Tests 41 819001 819000 5 := Tests.leaf five_prime.arith (t:=163800) rfl
    (h163800.miss (by decide) (by decide) (by decide))
  have h7 : Residue 41 819001 7 750087 := h3.bit (t:=237794) rfl
  have h14 : Residue 41 819001 14 571598 := h7.sq (t:=686971) rfl
  have h28 : Residue 41 819001 28 204674 := h14.sq (t:=398930) rfl
  have h57 : Residue 41 819001 57 187189 := h28.bit (t:=2097127) rfl
  have h114 : Residue 41 819001 114 401938 := h57.sq (t:=42783) rfl
  have h228 : Residue 41 819001 228 475587 := h114.sq (t:=197257) rfl
  have h457 : Residue 41 819001 457 318385 := h228.bit (t:=11322944) rfl
  have h914 : Residue 41 819001 914 435454 := h457.sq (t:=123771) rfl
  have h1828 : Residue 41 819001 1828 160590 := h914.sq (t:=231526) rfl
  have h3656 : Residue 41 819001 3656 444612 := h1828.sq (t:=31488) rfl
  have h7312 : Residue 41 819001 7312 16177 := h3656.sq (t:=241367) rfl
  have h14625 : Residue 41 819001 14625 595389 := h7312.bit (t:=13100) rfl
  have h29250 : Residue 41 819001 29250 677492 := h14625.sq (t:=432829) rfl
  have h58500 : Residue 41 819001 58500 222631 := h29250.sq (t:=560433) rfl
  have h117000 : Residue 41 819001 117000 259643 := h58500.sq (t:=60518) rfl
  have f7 : Tests 41 819001 819000 7 := Tests.leaf Spectrum.Records.prime_7.arith (t:=117000) rfl
    (h117000.miss (by decide) (by decide) (by decide))
  have h15 : Residue 41 819001 15 503490 := h7.bit (t:=28165839) rfl
  have h30 : Residue 41 819001 30 76574 := h15.sq (t:=309526) rfl
  have h61 : Residue 41 819001 61 398980 := h30.bit (t:=293536) rfl
  have h123 : Residue 41 819001 123 447440 := h61.bit (t:=7968960) rfl
  have h246 : Residue 41 819001 246 216153 := h123.sq (t:=244447) rfl
  have h492 : Residue 41 819001 492 569362 := h246.sq (t:=57047) rfl
  have h984 : Residue 41 819001 984 206229 := h492.sq (t:=395815) rfl
  have h1968 : Residue 41 819001 1968 497512 := h984.sq (t:=51929) rfl
  have h3937 : Residue 41 819001 3937 309899 := h1968.bit (t:=12391005) rfl
  have h7875 : Residue 41 819001 7875 596515 := h3937.bit (t:=4807726) rfl
  have h15750 : Residue 41 819001 15750 418757 := h7875.sq (t:=434468) rfl
  have h31500 : Residue 41 819001 31500 301938 := h15750.sq (t:=214111) rfl
  have h63000 : Residue 41 819001 63000 278530 := h31500.sq (t:=111314) rfl
  have f13 : Tests 41 819001 819000 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=63000) rfl
    (h63000.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h819000 (((f2.pair f2).pair (f2.pair (f3.pair f3))).pair ((f5.pair f5).pair (f5.pair (f7.pair f13))))

theorem prime_819001 : Prime 819001 := lucas (a:=41) (k:=819000) (by decide) rfl ord_41_819001_819000

theorem test_880_819001 : Case 720719999 Allowed 819001 880 1 := by
  have h0 := Residue.one 819001 881
  have h1 : Residue 819001 881 1 552 := h0.bit (t:=929) rfl
  have h3 : Residue 819001 881 3 493 := h1.bit (t:=283260931) rfl
  have h6 : Residue 819001 881 6 774 := h3.sq (t:=275) rfl
  have h13 : Residue 819001 881 13 435 := h6.bit (t:=556916961) rfl
  have h27 : Residue 819001 881 27 840 := h13.bit (t:=175908585) rfl
  have h55 : Residue 819001 881 55 219 := h27.bit (t:=655944501) rfl
  have h110 : Residue 819001 881 110 387 := h55.sq (t:=54) rfl
  have h220 : Residue 819001 881 220 880 := h110.sq (t:=169) rfl
  have h440 : Residue 819001 881 440 1 := h220.sq (t:=879) rfl
  exact early (i:=440) (by decide) (by decide) h440

theorem node_880_819000_1 : Node 720719999 26847 Allowed 880 819000 1 :=
  leaf (major (b:=1) prime_819001 rfl test_880_819001)
theorem node_880_63000_13 : Node 720719999 26847 Allowed 880 63000 13 :=
  fork (r:=13) (m:=1) (a:=880) (b:=63000) Spectrum.Records.prime_13 node_11440_63000_1 node_880_819000_1
theorem node_1040_693000_1 : Node 720719999 26847 Allowed 1040 693000 1 :=
  leaf (split_factor (a:=487) (b:=1423) (tiny (r:=487) (by decide) (by decide)) (tiny (r:=1423) (by decide) (by decide)))
theorem ord_10_68771_68770 : Order 10 68771 68770 := by
  have h0 := Residue.one 10 68771
  have h1 : Residue 10 68771 1 10 := h0.bit (t:=0) rfl
  have h2 : Residue 10 68771 2 100 := h1.sq (t:=0) rfl
  have h4 : Residue 10 68771 4 10000 := h2.sq (t:=0) rfl
  have h8 : Residue 10 68771 8 6966 := h4.sq (t:=1454) rfl
  have h16 : Residue 10 68771 16 41601 := h8.sq (t:=705) rfl
  have h33 : Residue 10 68771 33 3547 := h16.bit (t:=251653) rfl
  have h67 : Residue 10 68771 67 29931 := h33.bit (t:=1829) rfl
  have h134 : Residue 10 68771 134 53715 := h67.sq (t:=13026) rfl
  have h268 : Residue 10 68771 268 13920 := h134.sq (t:=41955) rfl
  have h537 : Residue 10 68771 537 41075 := h268.bit (t:=28175) rfl
  have h1074 : Residue 10 68771 1074 65453 := h537.sq (t:=24532) rfl
  have h2149 : Residue 10 68771 2149 57640 := h1074.bit (t:=622950) rfl
  have h4298 : Residue 10 68771 4298 42590 := h2149.sq (t:=48310) rfl
  have h8596 : Residue 10 68771 8596 4204 := h4298.sq (t:=26376) rfl
  have h17192 : Residue 10 68771 17192 68240 := h8596.sq (t:=256) rfl
  have h34385 : Residue 10 68771 34385 68770 := h17192.bit (t:=677130) rfl
  have h68770 : Residue 10 68771 68770 1 := h34385.sq (t:=68769) rfl
  have f2 : Tests 10 68771 68770 2 := Tests.leaf primeTwo.arith (t:=34385) rfl
    (h34385.miss (by decide) (by decide) (by decide))
  have h3 : Residue 10 68771 3 1000 := h1.bit (t:=0) rfl
  have h6 : Residue 10 68771 6 37206 := h3.sq (t:=14) rfl
  have h13 : Residue 10 68771 13 18541 := h6.bit (t:=201289) rfl
  have h26 : Residue 10 68771 26 51223 := h13.sq (t:=4998) rfl
  have h53 : Residue 10 68771 53 32744 := h26.bit (t:=381526) rfl
  have h107 : Residue 10 68771 107 21376 := h53.bit (t:=155904) rfl
  have h214 : Residue 10 68771 214 18852 := h107.sq (t:=6644) rfl
  have h429 : Residue 10 68771 429 31302 := h214.bit (t:=51678) rfl
  have h859 : Residue 10 68771 859 3815 := h429.bit (t:=142475) rfl
  have h1719 : Residue 10 68771 1719 22814 := h859.bit (t:=2116) rfl
  have h3438 : Residue 10 68771 3438 19668 := h1719.sq (t:=7568) rfl
  have h6877 : Residue 10 68771 6877 2261 := h3438.bit (t:=56249) rfl
  have h13754 : Residue 10 68771 13754 23067 := h6877.sq (t:=74) rfl
  have f5 : Tests 10 68771 68770 5 := Tests.leaf five_prime.arith (t:=13754) rfl
    (h13754.miss (by decide) (by decide) (by decide))
  have h5 : Residue 10 68771 5 31229 := h2.bit (t:=1) rfl
  have h10 : Residue 10 68771 10 8890 := h5.sq (t:=14181) rfl
  have h20 : Residue 10 68771 20 14221 := h10.sq (t:=1149) rfl
  have h41 : Residue 10 68771 41 19613 := h20.bit (t:=29407) rfl
  have h82 : Residue 10 68771 82 33566 := h41.sq (t:=5593) rfl
  have h165 : Residue 10 68771 165 10630 := h82.bit (t:=163830) rfl
  have h330 : Residue 10 68771 330 6147 := h165.sq (t:=1643) rfl
  have h661 : Residue 10 68771 661 28216 := h330.bit (t:=5494) rfl
  have h1322 : Residue 10 68771 1322 49560 := h661.sq (t:=11576) rfl
  have h2645 : Residue 10 68771 2645 29495 := h1322.bit (t:=357155) rfl
  have h5290 : Residue 10 68771 5290 1875 := h2645.sq (t:=12650) rfl
  have f13 : Tests 10 68771 68770 13 := Tests.leaf Spectrum.Records.prime_13.arith (t:=5290) rfl
    (h5290.miss (by decide) (by decide) (by decide))
  have h11 : Residue 10 68771 11 20129 := h5.bit (t:=141811) rfl
  have h23 : Residue 10 68771 23 54174 := h11.bit (t:=58916) rfl
  have h46 : Residue 10 68771 46 19851 := h23.sq (t:=42675) rfl
  have h93 : Residue 10 68771 93 43710 := h46.bit (t:=57300) rfl
  have h186 : Residue 10 68771 186 36949 := h93.sq (t:=27781) rfl
  have h373 : Residue 10 68771 373 4632 := h186.bit (t:=198518) rfl
  have h747 : Residue 10 68771 747 57491 := h373.bit (t:=3119) rfl
  have h1495 : Residue 10 68771 1495 51729 := h747.bit (t:=480611) rfl
  have h2990 : Residue 10 68771 2990 9831 := h1495.sq (t:=38910) rfl
  have f23 : Tests 10 68771 68770 23 := Tests.leaf Spectrum.Records.prime_23.arith (t:=2990) rfl
    (h2990.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) h68770 ((f2.pair f5).pair (f13.pair (f23.pair f23)))


end Spectrum.Records.Large
