module

public import Defect.Certificates

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 2000
/- Exact trial divisions, modular products, return
   certificates, and defect calculations. All roots replay in the kernel. -/
namespace Arithmetic

theorem repeatedReturn {r m e : Nat} (o : Order r m e) (j : Nat) : Residue r m (e*j) 1 :=
  returnMultiple o.2.1 j

theorem p2 : Prime 2 := by
  have t2 := Trial.start 2
  exact smallPrime (by decide) (by decide) t2

theorem p3 : Prime 3 := by
  have t2 := Trial.start 3
  exact smallPrime (by decide) (by decide) t2

theorem p5 : Prime 5 := by
  have t2 := Trial.start 5
  have t3 := t2.step (x:=1) (t:=2) (by decide) (by decide) rfl
  exact smallPrime (by decide) (by decide) t3

theorem p7 : Prime 7 := by
  have t2 := Trial.start 7
  have t3 := t2.step (x:=1) (t:=3) (by decide) (by decide) rfl
  exact smallPrime (by decide) (by decide) t3

theorem ord2m3 : Order 2 3 2 := by
  have x0 := Residue.one 2 3
  have x1 : Residue 2 3 1 2 := x0.bit (t:=0) rfl
  have x2 : Residue 2 3 2 1 := x1.sq (t:=1) rfl
  have f2 : Tests 2 3 2 2 := Tests.leaf p2 (t:=1) rfl
    (x1.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x2 f2

theorem ord2m5 : Order 2 5 4 := by
  have x0 := Residue.one 2 5
  have x1 : Residue 2 5 1 2 := x0.bit (t:=0) rfl
  have x2 : Residue 2 5 2 4 := x1.sq (t:=0) rfl
  have x4 : Residue 2 5 4 1 := x2.sq (t:=3) rfl
  have f2 : Tests 2 5 4 2 := Tests.leaf p2 (t:=2) rfl
    (x2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x4 (f2.pair f2)

theorem ord2m7 : Order 2 7 3 := by
  have x0 := Residue.one 2 7
  have x1 : Residue 2 7 1 2 := x0.bit (t:=0) rfl
  have x3 : Residue 2 7 3 1 := x1.bit (t:=1) rfl
  have f3 : Tests 2 7 3 3 := Tests.leaf p3 (t:=1) rfl
    (x1.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x3 f3

theorem ord2m9 : Order 2 9 6 := by
  have x0 := Residue.one 2 9
  have x1 : Residue 2 9 1 2 := x0.bit (t:=0) rfl
  have x3 : Residue 2 9 3 8 := x1.bit (t:=0) rfl
  have x6 : Residue 2 9 6 1 := x3.sq (t:=7) rfl
  have f2 : Tests 2 9 6 2 := Tests.leaf p2 (t:=3) rfl
    (x3.miss (by decide) (by decide) (by decide))
  have x2 : Residue 2 9 2 4 := x1.sq (t:=0) rfl
  have f3 : Tests 2 9 6 3 := Tests.leaf p3 (t:=2) rfl
    (x2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x6 (f2.pair f3)

theorem ord2m27 : Order 2 27 18 := by
  have x0 := Residue.one 2 27
  have x1 : Residue 2 27 1 2 := x0.bit (t:=0) rfl
  have x2 : Residue 2 27 2 4 := x1.sq (t:=0) rfl
  have x4 : Residue 2 27 4 16 := x2.sq (t:=0) rfl
  have x9 : Residue 2 27 9 26 := x4.bit (t:=18) rfl
  have x18 : Residue 2 27 18 1 := x9.sq (t:=25) rfl
  have f2 : Tests 2 27 18 2 := Tests.leaf p2 (t:=9) rfl
    (x9.miss (by decide) (by decide) (by decide))
  have x3 : Residue 2 27 3 8 := x1.bit (t:=0) rfl
  have x6 : Residue 2 27 6 10 := x3.sq (t:=2) rfl
  have f3 : Tests 2 27 18 3 := Tests.leaf p3 (t:=6) rfl
    (x6.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x18 ((f2.pair f3).pair f3)

theorem ord2m81 : Order 2 81 54 := by
  have x0 := Residue.one 2 81
  have x1 : Residue 2 81 1 2 := x0.bit (t:=0) rfl
  have x3 : Residue 2 81 3 8 := x1.bit (t:=0) rfl
  have x6 : Residue 2 81 6 64 := x3.sq (t:=0) rfl
  have x13 : Residue 2 81 13 11 := x6.bit (t:=101) rfl
  have x27 : Residue 2 81 27 80 := x13.bit (t:=2) rfl
  have x54 : Residue 2 81 54 1 := x27.sq (t:=79) rfl
  have f2 : Tests 2 81 54 2 := Tests.leaf p2 (t:=27) rfl
    (x27.miss (by decide) (by decide) (by decide))
  have x2 : Residue 2 81 2 4 := x1.sq (t:=0) rfl
  have x4 : Residue 2 81 4 16 := x2.sq (t:=0) rfl
  have x9 : Residue 2 81 9 26 := x4.bit (t:=6) rfl
  have x18 : Residue 2 81 18 28 := x9.sq (t:=8) rfl
  have f3 : Tests 2 81 54 3 := Tests.leaf p3 (t:=18) rfl
    (x18.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x54 (((f2.pair f3).pair f3).pair f3)

theorem ord3m5 : Order 3 5 4 := by
  have x0 := Residue.one 3 5
  have x1 : Residue 3 5 1 3 := x0.bit (t:=0) rfl
  have x2 : Residue 3 5 2 4 := x1.sq (t:=1) rfl
  have x4 : Residue 3 5 4 1 := x2.sq (t:=3) rfl
  have f2 : Tests 3 5 4 2 := Tests.leaf p2 (t:=2) rfl
    (x2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x4 (f2.pair f2)

theorem ord3m25 : Order 3 25 20 := by
  have x0 := Residue.one 3 25
  have x1 : Residue 3 25 1 3 := x0.bit (t:=0) rfl
  have x2 : Residue 3 25 2 9 := x1.sq (t:=0) rfl
  have x5 : Residue 3 25 5 18 := x2.bit (t:=9) rfl
  have x10 : Residue 3 25 10 24 := x5.sq (t:=12) rfl
  have x20 : Residue 3 25 20 1 := x10.sq (t:=23) rfl
  have f2 : Tests 3 25 20 2 := Tests.leaf p2 (t:=10) rfl
    (x10.miss (by decide) (by decide) (by decide))
  have x4 : Residue 3 25 4 6 := x2.sq (t:=3) rfl
  have f5 : Tests 3 25 20 5 := Tests.leaf p5 (t:=4) rfl
    (x4.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x20 ((f2.pair f2).pair f5)

theorem ord3m125 : Order 3 125 100 := by
  have x0 := Residue.one 3 125
  have x1 : Residue 3 125 1 3 := x0.bit (t:=0) rfl
  have x3 : Residue 3 125 3 27 := x1.bit (t:=0) rfl
  have x6 : Residue 3 125 6 104 := x3.sq (t:=5) rfl
  have x12 : Residue 3 125 12 66 := x6.sq (t:=86) rfl
  have x25 : Residue 3 125 25 68 := x12.bit (t:=104) rfl
  have x50 : Residue 3 125 50 124 := x25.sq (t:=36) rfl
  have x100 : Residue 3 125 100 1 := x50.sq (t:=123) rfl
  have f2 : Tests 3 125 100 2 := Tests.leaf p2 (t:=50) rfl
    (x50.miss (by decide) (by decide) (by decide))
  have x2 : Residue 3 125 2 9 := x1.sq (t:=0) rfl
  have x5 : Residue 3 125 5 118 := x2.bit (t:=1) rfl
  have x10 : Residue 3 125 10 49 := x5.sq (t:=111) rfl
  have x20 : Residue 3 125 20 26 := x10.sq (t:=19) rfl
  have f5 : Tests 3 125 100 5 := Tests.leaf p5 (t:=20) rfl
    (x20.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x100 (((f2.pair f2).pair f5).pair f5)

theorem ord5m3 : Order 5 3 2 := by
  have x0 := Residue.one 5 3
  have x1 : Residue 5 3 1 2 := x0.bit (t:=1) rfl
  have x2 : Residue 5 3 2 1 := x1.sq (t:=1) rfl
  have f2 : Tests 5 3 2 2 := Tests.leaf p2 (t:=1) rfl
    (x1.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x2 f2

theorem ord5m4 : Order 5 4 1 := by
  have x0 := Residue.one 5 4
  have x1 : Residue 5 4 1 1 := x0.bit (t:=1) rfl
  exact certifyOrder (by decide) (by decide) x1 (fun _ hp h => False.elim (dvdNotSmall (by decide) hp.big h))

theorem ord5m9 : Order 5 9 6 := by
  have x0 := Residue.one 5 9
  have x1 : Residue 5 9 1 5 := x0.bit (t:=0) rfl
  have x3 : Residue 5 9 3 8 := x1.bit (t:=13) rfl
  have x6 : Residue 5 9 6 1 := x3.sq (t:=7) rfl
  have f2 : Tests 5 9 6 2 := Tests.leaf p2 (t:=3) rfl
    (x3.miss (by decide) (by decide) (by decide))
  have x2 : Residue 5 9 2 7 := x1.sq (t:=2) rfl
  have f3 : Tests 5 9 6 3 := Tests.leaf p3 (t:=2) rfl
    (x2.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x6 (f2.pair f3)

theorem ord7m4 : Order 7 4 2 := by
  have x0 := Residue.one 7 4
  have x1 : Residue 7 4 1 3 := x0.bit (t:=1) rfl
  have x2 : Residue 7 4 2 1 := x1.sq (t:=2) rfl
  have f2 : Tests 7 4 2 2 := Tests.leaf p2 (t:=1) rfl
    (x1.miss (by decide) (by decide) (by decide))
  exact certifyOrder (by decide) (by decide) x2 f2

theorem sharp54 : Residual 54 ∧ Defect 54 6 ∧ Tower 54 :=
  ⟨towerInR three (by decide),cubePin three (by decide) ord2m3 ord2m9 ord2m27 rfl,
    3,three,by decide,rfl,2,rfl,ord2m27⟩

theorem sharp75 : Ns 75 ∧ Defect 75 7 := by
  refine ⟨⟨by decide,5,five,3,rfl⟩,pin (by decide) ?_⟩
  intro d D
  have H := exactRibbon five three (by decide) rfl rfl ord3m5 ord5m3 ord3m25 D
  exact Grid.cancel (Grid.cancel (Grid.cancel (Grid.cancel (H.trans (show 4+2+2*4+5*4=7+1+4+2+20 from rfl)))))

end Arithmetic
