module

public import Defect.SecondRepeat

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Arithmetic
open Grid
variable {a b d e f i j k m n p q r t v w y : Nat}

theorem orderBound (hm : 0<m) (co : RelPrime m r) (size : Size (U m) a) (o : Order r m i) : i ≤ a :=
  size.2 ((orbitSize hm co o.2.2).mono fun _ h => h.1)

theorem secondDouble (hp : Prime p) (l : 2<p) (nt : ¬Tower (2*(p*(p*p))))
    (D : Budget (2*(p*(p*p))) d) : Tight (2*(p*(p*p))) d := by
  have rp := (rpMul (hp.odd l).sym (rpMul (hp.odd l).sym (hp.odd l).sym)).sym
  have m := Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hp.pos)
  obtain ⟨a,A⟩ := pred hp.pos
  have ng : ¬Generates 2 (p*(p*p)) := fun G => nt ⟨p,hp,l,rfl,a,A,ordFull m rp (cubeSize hp A) G⟩
  obtain ⟨i,j,h,H,K⟩ := towerCosts hp l
  obtain ⟨t,T,L⟩ := rootCost two m rp (phiCube hp A) ng
  have E := mulbig hp.big hp.pos
  have B := H.triple K L (Nat.mul_pos two.pos m) (Nat.ne_of_lt E)
    (Ne.symm (Nat.ne_of_lt l)) (Ne.symm (Nat.ne_of_lt (Nat.lt_trans l E))) D
  have U : p*p ≤ t := Nat.le_of_mul_le_mul_left (c:=2) (by nb [mulL (p*p) (show 2 ≤ a by nb [l,A]),T]) (by decide)
  exact tightOf (k:=2*p*p) (by nb []) (by nb [U,h,B])

theorem thirdValue (g : Third n) (D : Defect n d) : 8*(n*n)=9*((d+4)*(d+4)*(d+4)) := by
  obtain ⟨q,a,hq,l,rfl,A,V,J⟩ := g
  have co := rpDistinct hq three (Ne.symm (Nat.ne_of_lt l))
  have pm := Nat.mul_pos hq.pos hq.pos
  have rp := (rpMul co.sym co.sym).sym
  have G := genFull (Nat.mul_pos hq.pos pm) (rpMul co.sym rp.sym).sym (cubeSize hq A) V
  have H := fullDown hq (dvdL _ _) G
  have I := ordFull hq.pos co (primeSize hq A) (fullDown hq (dvdRefl _) H)
  have K := ordFull pm rp (squareSize hq A) H
  have B := exactCube hq three (Ne.symm (Nat.ne_of_lt l)) A rfl I J K V D
  have e : d+4 = 2*(q*q) := by nb [B,mulE (2*(q+1)) A.symm]
  rw [e]; nb []

theorem tripleAlt (hp : Prime p) (l : 3<p) (D : Defect (3*(p*(p*p))) d) :
    Tight (3*(p*(p*p))) d ∨ Third (3*(p*(p*p))) := by
  obtain ⟨a,A⟩ := pred hp.pos
  have ne := Ne.symm (Nat.ne_of_lt l)
  have co := rpDistinct hp three ne
  have pm := Nat.mul_pos hp.pos hp.pos
  have rp := (rpMul co.sym co.sym).sym
  have cp := Nat.mul_pos hp.pos pm
  have cr := (rpMul co.sym rp.sym).sym
  obtain ⟨i,I⟩ := orderExists hp.pos co
  obtain ⟨j,J⟩ := orderExists three.pos co.sym
  obtain ⟨k,K⟩ := orderExists pm rp
  obtain ⟨f,F⟩ := orderExists cp cr
  have U := orderBound hp.pos co (primeSize hp A) I
  have V := orderBound three.pos co.sym (primeSize three rfl) J
  have W := orderBound pm rp (squareSize hp A) K
  have X := orderBound cp cr (cubeSize hp A) F
  have e := exactCube hp three ne A rfl I J K F D
  have T : 2*(p*p)+p*p*a ≤ d+2+j+f := by nb [U,W,e.symm,mulE (2*(p+1)) A]
  rcases Nat.eq_or_lt_of_le X with x | x
  · rcases Nat.eq_or_lt_of_le V with y | y
    · rw [x] at F; rw [y] at J; exact .inr ⟨p,a,hp,l,rfl,A,F,J⟩
    · exact .inl (tightOf (k:=2*(p*p)) (by nb []) (by nb [T,x,y]))
  · exact .inl (tightOf (k:=2*(p*p)) (by nb []) (by nb [T,x,V]))

/-- Two elementary ratio tests used only for higher powers. -/
theorem ratio5 (h : 5 ≤ p) (A : p=a+1) : 3*(p*p)*(p*p)*(p*p) ≤ 4*((a*(p+1))*(a*(p+1))*(a*(p+1))) := by
  have l (y : Nat) (hy : 24 ≤ y) : 3*(y+1)*(y+1)*(y+1) ≤ 4*(y*y*y) := by
    nb [mulL (y*y) hy,mulL y hy,hy]
  have E : p*p=a*(p+1)+1 := by nb [mulE (p+1) A]
  rw [E]; exact l _ (by nb [sqMono h,E])

theorem weight5 (hr : Prime r) (B : r=b+1) (hw : 0<w) (large : 5 ≤ r ∨ 5 ≤ w) :
    32*(r*r) ≤ 27*(b*b*b*w) := by
  rcases large with L | L
  · have h : 4*r ≤ 5*b := by nb [L,mulE 5 B]
    have k : 2 ≤ b*w := by nb [L,B,lefac b hw]
    nb [mulL 2 (sqMono h),mulL (27*b*b) k]
  · have h : r ≤ 2*b := by nb [hr.big,mulE 2 B]
    have k : 5 ≤ b*w := Nat.le_trans L (by rw [Nat.mul_comm]; exact lefac _ (by nb [hr.big,B]))
    nb [mulL 32 (sqMono h),mulL (27*b*b) k]

theorem secondHigher (hr : Prime r) (hp : Prime p) (lp : r<p) (sw : Supported p w)
    (large : 5 ≤ r ∨ 1<w) (ne : r*(p*p*(p*w)) ≠ 162) (D : Budget (r*(p*p*(p*w))) d) :
    Tight (r*(p*p*(p*w))) d := by
  obtain ⟨a,A⟩ := pred hp.pos; obtain ⟨b,B⟩ := pred hr.pos
  obtain ⟨i,j,h,H,K⟩ := layers hr hp sw A B
  have pm := Nat.mul_pos hp.pos hp.pos
  have pn := Nat.mul_pos hr.pos (Nat.mul_pos pm (Nat.mul_pos hp.pos sw.1))
  have G := H.pair K pn (Nat.ne_of_lt (mulbig hp.big hp.pos)) D
  apply tightOf (k:=b*(a*(p+1))*w) _ (by nb [h,G])
  have strip (u : Nat) (S : Supported p u) (l : 1<u) : p ∣ u := by
    obtain ⟨q,hq,hd,_⟩ := leastPrime l
    rw [←hp.indiv hq.big (S.2 q hq hd)]; exact hd
  rcases Nat.eq_or_lt_of_le (show 3 ≤ p by nb [hr.big,lp]) with E | E
  · have R : r=2 := Nat.le_antisymm (by nb [lp,E.symm]) hr.big
    have a2 : a=2 := cancel (c:=1) (by nb [A.symm,E.symm])
    have b1 : b=1 := cancel (c:=1) (by nb [B.symm,R])
    have g := large.resolve_left (by rw [R]; decide)
    have W : 9 ≤ w := by
      obtain ⟨u,U⟩ := strip w sw g
      have su : Supported p u := by
        rw [U] at sw; exact ⟨facpos sw.1,fun _ hx h => sw.2 _ hx (dvdTrans h (dvdR _ _))⟩
      rcases Nat.eq_or_lt_of_le su.1 with f | f
      · rw [U,←f,R,←E] at ne; exact False.elim (ne rfl)
      · rw [U]; have V := dvdLe (strip _ su f) su.1; rw [←E] at V ⊢; exact mulL 3 V
    have X : 4*(r*r) ≤ 3*(b*b*b*w) := by rw [R,b1]; nb [mulL 3 W]
    have Y : 2*(p*p)*(p*p)*(p*p) ≤ 3*((a*(p+1))*(a*(p+1))*(a*(p+1))) := by rw [←E,a2]; decide
    apply Nat.le_of_mul_le_mul_left (c:=3) _ (by decide)
    nb [mulL (6*p*p*p*p*p*p*w*w) X,mulL (9*b*b*b*w*w*w) Y]
  · have l := hp.ge5 E
    have W := weight5 hr B sw.1 (large.imp id (fun h => Nat.le_trans l (dvdLe (strip _ sw h) sw.1)))
    apply Nat.le_of_mul_le_mul_left (c:=4) _ (by decide)
    nb [mulL (p*p*p*p*p*p*w*w) W,mulL (9*b*b*b*w*w*w) (ratio5 l A)]

end Arithmetic
