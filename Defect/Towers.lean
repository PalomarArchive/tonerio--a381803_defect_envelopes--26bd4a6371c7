module

public import Defect.Composite

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Arithmetic
open Grid
variable {a b d i j k m n p q r t u v w y z : Nat}

theorem amgm (y z : Nat) : 27*(y*y*z) ≤ 4*((y+z)*(y+z)*(y+z)) := by
  rcases Nat.le_total (2*z) y with l | l
  · obtain ⟨t,e⟩ := diff l; rw [e]; nb []
  obtain ⟨t,e⟩ := diff l
  apply Nat.le_of_mul_le_mul_left (c:=8) _ (by decide)
  rw [show 8*(27*(y*y*z)) = 27*(2*y*(2*y)*(2*z)) by nb [],
      show 8*(4*((y+z)*(y+z)*(y+z))) = 4*((2*y+2*z)*(2*y+2*z)*(2*y+2*z)) by nb [],e]
  nb []

theorem ribbon (hr : Prime r) (hp : Prime p) (hrp : r < p)
    (ne : ¬Exceptional (r*(p*p))) (D : Budget (r*(p*p)) d) : Strict (r*(p*p)) d := by
  obtain ⟨a,he⟩ := pred hp.pos; obtain ⟨b,ge⟩ := pred hr.pos
  have h2 : 2 < p := by nb [hr.big,hrp]
  have rp := rpMul (rpDistinct hr hp (Nat.ne_of_lt hrp)) (rpDistinct hr hp (Nat.ne_of_lt hrp))
  have pos := Nat.mul_pos hp.pos hp.pos
  have ng : ¬Generates r (p*p) := fun G => ne ⟨p,r,hp,hr,Ne.symm (Nat.ne_of_lt hrp),rfl,
    a,he,ordFull pos rp.sym (squareSize hp he) G⟩
  obtain ⟨i,I,H⟩ := primeCost hp (Nat.lt_of_lt_of_le hp.big (lefac _ hr.pos)) (dvdL _ _)
    (show Phi (p*r) (a*b) from phiStep (phiPrime hr ge) hr.pos hp he)
  obtain ⟨j,J,K⟩ := rootCost hr pos rp.sym (phiSquare hp he) ng
  rw [show p*(p*r)=r*(p*p) by nb []] at H
  have L := H.pair K (Nat.mul_pos hr.pos pos) (Ne.symm (Nat.ne_of_lt hrp)) D
  have A : r*p ≤ 3*(a*b) := by
    obtain ⟨x,X⟩ := diff (show 2 ≤ a by nb [h2,he]); obtain ⟨y,Y⟩ := diff (show 1 ≤ b by nb [hr.big,ge])
    rw [ge,he,X,Y]; nb []
  have B : p*p ≤ 3*j := by
    have T : 2*(p*p) ≤ 3*(p*a) := by nb [mulL p h2,mulE (3*p) he]
    exact Nat.le_of_mul_le_mul_left (c:=2) (by nb [T,mulL 3 J]) (by decide)
  have G := Nat.mul_le_mul (sqMono A) B
  exact strictOf (k:=a*b+j) (by nb [G,amgm (a*b) j]) (by nb [I,L])

theorem phiSupported (hp : Prime p) (sw : Supported p w) (hm : 0 < m) (hd : p ∣ m)
    (F : Phi m k) : Phi (m*w) (k*w) := by
  suffices 0 < w ∧ Phi (m*w) (k*w) from this.2
  apply supportedInd (fun x => 0 < x ∧ Phi (m*x) (k*x)) _ _ sw
  · rw [Nat.mul_one,Nat.mul_one]; exact ⟨by decide,F⟩
  · rintro q hq hqp x ⟨hx,H⟩
    rw [hp.indiv hq.big hqp,show m*(p*x)=p*(m*x) by nb [],show k*(p*x)=p*(k*x) by nb []]
    exact ⟨Nat.mul_pos hp.pos hx,phiRepeat H (Nat.mul_pos hm hx) hp (dvdMul hd x)⟩

theorem layers (hr : Prime r) (hp : Prime p) (sw : Supported p w) (he : p=a+1) (ge : r=b+1) :
    ∃ i j, b*(a*(p+1))*w ≤ i+j+2 ∧ Cost (r*(p*p*(p*w))) p i ∧ Cost (r*(p*p*(p*w))) (p*p) j := by
  have pos := Nat.mul_pos hr.pos hp.pos
  have M := Nat.mul_pos pos sw.1
  have lt := Nat.lt_of_lt_of_le hr.big (Nat.le_trans (lefac r hp.pos) (lefac _ sw.1))
  have hd : p ∣ r*p*w := dvdMul (dvdR _ _) _
  have F := phiSupported hp sw pos (dvdR _ _) (phiStep (phiPrime hp he) hp.pos hr ge)
  have G := phiRepeat F M hp hd
  obtain ⟨i,I,H⟩ := primeCost hp (Nat.lt_trans lt (mulbig hp.big M)) (dvdL _ _) G
  obtain ⟨j,J,K⟩ := squareCost hp lt hd F
  rw [show p*(p*(r*p*w))=r*(p*p*(p*w)) by nb []] at H
  rw [show p*p*(r*p*w)=r*(p*p*(p*w)) by nb []] at K
  exact ⟨i,j,by nb [I,J],H,K⟩

theorem higher (hr : Prime r) (hp : Prime p) (lp : r < p) (sw : Supported p w)
    (far : 2 < r ∨ 3 ≤ w) (D : Budget (r*(p*p*(p*w))) d) : Strict (r*(p*p*(p*w))) d := by
  obtain ⟨a,he⟩ := pred hp.pos; obtain ⟨b,ge⟩ := pred hr.pos
  obtain ⟨i,j,h,H,K⟩ := layers hr hp sw he ge
  have pm := Nat.mul_pos hp.pos hp.pos
  have pn := Nat.mul_pos hr.pos (Nat.mul_pos pm (Nat.mul_pos hp.pos sw.1))
  have B := H.pair K pn (Nat.ne_of_lt (mulbig hp.big hp.pos)) D
  have L : 3*(p*p) ≤ 4*(a*(p+1)) := by
    have T := sqMono (show 3 ≤ p by nb [hr.big,lp]); nb [T,mulE (4*(p+1)) he]
  have J : 16*(r*r) < 27*(b*b*b*w) := by
    rcases Nat.eq_or_lt_of_le hr.big with R | R
    · have b1 : b=1 := cancel (c:=1) (by nb [ge.symm,R.symm])
      have W := far.resolve_left (by rw [←R]; exact Nat.lt_irrefl _)
      rw [←R,b1]; nb [mulL 27 W]
    obtain ⟨x,E⟩ := diff (show 2 ≤ b by nb [R,ge])
    have S : 16*(r*r) < 27*(b*b*b) := by rw [ge,E]; nb []
    nb [S,mulL 27 (lefac (b*b*b) sw.1)]
  have X := Nat.mul_lt_mul_of_pos_right J (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pm pm) pm) (Nat.mul_pos sw.1 sw.1))
  have Y := mulL (b*b*b*w*w*w) (cbMono L)
  apply strictStep (k:=b*(a*(p+1))*w) _ (by nb [h,B])
  apply Nat.lt_of_not_ge; intro bad
  have f : 1 ≤ 0 := by nb [X,Y,mulL 16 bad]
  exact Nat.not_succ_le_zero _ f

theorem towerCosts (hp : Prime p) (_l : 2 < p) :
    ∃ i j, p*p ≤ i+j+3 ∧ Cost (2*(p*(p*p))) p i ∧ Cost (2*(p*(p*p))) (p*p) j := by
  obtain ⟨a,he⟩ := pred hp.pos
  obtain ⟨i,j,h,H,K⟩ := layers two hp (supportedOne p) he rfl
  rw [show 2*(p*p*(p*1))=2*(p*(p*p)) by nb []] at H K
  exact ⟨i,j,by nb [h,mulE (p+1) he],H,K⟩

theorem towerLower (hp : Prime p) (l : 2 < p) (D : Budget (2*(p*(p*p))) d) : p*p ≤ d+3 := by
  obtain ⟨i,j,h,H,K⟩ := towerCosts hp l
  have M := Nat.mul_pos two.pos (Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hp.pos))
  nb [h,H.pair K M (Nat.ne_of_lt (mulbig hp.big hp.pos)) D]

theorem towerCut (hp : Prime p) (l : 2 < p) (D : Budget (2*(p*(p*p))) d) :
    Strict (2*(p*(p*p))) d ∨ Tower (2*(p*(p*p))) := by
  obtain ⟨a,he⟩ := pred hp.pos
  have rp := (rpMul (hp.odd l).sym (rpMul (hp.odd l).sym (hp.odd l).sym)).sym
  have m := Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hp.pos)
  obtain ⟨k,o⟩ := orderExists m rp
  rcases outsideOrFull m o with out | G
  · have ng : ¬Generates 2 (p*(p*p)) := by obtain ⟨x,hx,f⟩ := out; exact fun g => f (g x hx)
    obtain ⟨i,j,h,H,K⟩ := towerCosts hp l
    obtain ⟨t,T,L⟩ := rootCost two m rp (phiCube hp he) ng
    have E := mulbig hp.big hp.pos
    have B := H.triple K L (Nat.mul_pos two.pos m) (Nat.ne_of_lt E)
      (Ne.symm (Nat.ne_of_lt l)) (Ne.symm (Nat.ne_of_lt (Nat.lt_trans l E))) D
    have L4 := Nat.mul_le_mul (sqMono (show 3 ≤ p from l)) (show 2 ≤ a by nb [l,he])
    have U : 2 ≤ t := Nat.le_of_mul_le_mul_left (c:=2) (by nb [L4,T]) (by decide)
    left; exact strictOf (k:=p*p) (by nb []) (by nb [U,h,B])
  · exact .inr ⟨p,hp,l,rfl,a,he,ordFull m rp (cubeSize hp he) G⟩

theorem powerCut (hr : Prime r) (hp : Prime p) (lp : r < p) (sw : Supported p w)
    (ne : ¬Exceptional (r*(p*p*w))) (D : Budget (r*(p*p*w)) d) :
    Strict (r*(p*p*w)) d ∨ Tower (r*(p*p*w)) := by
  rcases Nat.eq_or_lt_of_le sw.1 with e | l
  · rw [←e,Nat.mul_one] at ne D ⊢
    exact .inl (ribbon hr hp lp ne D)
  obtain ⟨q,hq,hd,_⟩ := leastPrime l
  have qp := hp.indiv hq.big (sw.2 q hq hd); subst q
  obtain ⟨u,rfl⟩ := hd
  have su : Supported p u := ⟨facpos sw.1,fun _ hz h => sw.2 _ hz (dvdTrans h (dvdR _ _))⟩
  rcases discr r 2 with e | e
  · subst r; rcases Nat.eq_or_lt_of_le su.1 with f | f
    · rw [←f,show 2*(p*p*(p*1))=2*(p*(p*p)) by nb []] at D ⊢
      exact towerCut hp lp D
    obtain ⟨v,hv,vd,_⟩ := leastPrime f
    have V := hp.indiv hv.big (su.2 v hv vd)
    exact .inl (higher two hp lp su (.inr (by nb [lp,V.symm,dvdLe vd su.1])) D)
  · exact .inl (higher hr hp lp su (.inl (hr.other e)) D)

end Arithmetic
