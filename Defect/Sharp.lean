module

public import Defect.Exact

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Arithmetic
open Grid
variable {a b d i j k m n p q r x : Nat}

theorem orderTwo (hp : Prime p) (l : 2 < p) : Order p 2 1 := by
  apply ordFull two.pos (hp.odd l).sym (primeSize two rfl)
  intro x hx
  have pos : 0 < x := Nat.zero_lt_of_ne_zero (by
    intro e; rw [e] at hx; exact hx.2 2 two (dvdRefl _) ⟨0,rfl⟩)
  exact ⟨0,.ofEq _ (Nat.le_antisymm pos (Nat.le_of_lt_succ hx.1))⟩

theorem fullDown (hp : Prime p) (hd : p ∣ m) (G : Generates r (p*m)) : Generates r m := by
  intro x hx
  have l : x < p*m := Nat.lt_of_lt_of_le hx.1 (by rw [Nat.mul_comm]; exact lefac _ hp.pos)
  obtain ⟨i,H⟩ := G x ⟨l,(rpMul (hx.2.of_dvd hd).sym hx.2.sym).sym⟩
  exact ⟨i,H.drop (dvdR _ _)⟩

theorem doubledFormula (hp : Prime p) (l : 2 < p)
    (P : Order 2 p i) (Q : Order 2 (p*p) j) (D : Defect (2*(p*p)) d) : d+3+i+j=p*p+p := by
  obtain ⟨a,A⟩ := pred hp.pos
  have H := exactRibbon hp two (Ne.symm (Nat.ne_of_lt l)) A rfl P (orderTwo hp l) Q D
  nb [H,mulE (p+2) A.symm]

theorem cubedFormula (hp : Prime p) (l : 2 < p) (P : Order 2 p i) (Q : Order 2 (p*p) j)
    (V : Order 2 (p*(p*p)) k) (D : Defect (2*(p*(p*p))) d) : d+4+i+j+k=p*p*p+p*p := by
  obtain ⟨a,A⟩ := pred hp.pos
  have H := exactCube hp two (Ne.symm (Nat.ne_of_lt l)) A rfl P (orderTwo hp l) Q V D
  nb [H,mulE (p*p+2*p+2) A.symm]

theorem doubledExact (hp : Prime p) (l : 2 < p) (f : Full2 p 2) (D : Defect (2*(p*p)) d) : d+2=p := by
  obtain ⟨a,A,O⟩ := f
  have rp := hp.odd l
  have G := genFull (Nat.mul_pos hp.pos hp.pos) (rpMul rp.sym rp.sym).sym (squareSize hp A) O
  have P := ordFull hp.pos rp (primeSize hp A) (fullDown hp (dvdRefl _) G)
  have H := doubledFormula hp l P O D
  exact cancel (c:=1+a+p*a) (by nb [H,mulE (p+1) A])

theorem towerExact (hp : Prime p) (l : 2 < p) (f : Full3 p) (D : Defect (2*(p*(p*p))) d) : d+3=p*p := by
  obtain ⟨a,A,O⟩ := f
  have rp := hp.odd l
  have pp := Nat.mul_pos hp.pos hp.pos
  have G := genFull (Nat.mul_pos hp.pos pp) (rpMul rp.sym (rpMul rp.sym rp.sym)).sym (cubeSize hp A) O
  have H := fullDown hp (dvdL _ _) G
  have Q := ordFull pp (rpMul rp.sym rp.sym).sym (squareSize hp A) H
  have P := ordFull hp.pos rp (primeSize hp A) (fullDown hp (dvdRefl _) H)
  have F := cubedFormula hp l P Q O D
  exact cancel (c:=1+a+p*a+p*p*a) (by nb [F,mulE (p*p+p+1) A])

theorem towerInR (hp : Prime p) (l : 2 < p) : Residual (2*(p*(p*p))) := by
  rw [show 2*(p*(p*p))=p*p*(2*p) by nb []]
  have L := Nat.lt_trans hp.big (mulbig two.big hp.pos)
  refine ⟨⟨Nat.mul_pos (Nat.mul_pos hp.pos hp.pos) (Nat.mul_pos two.pos hp.pos),p,hp,dvdL _ _⟩,
    fun s => Nat.ne_of_lt L (recoverSq hp s),?_⟩
  intro h; have prime := (recoverExc hp h).1
  exact Nat.ne_of_lt (Nat.lt_trans l (mulbig two.big hp.pos)) (prime.indiv two.big (dvdL _ _))

theorem cubicEquality (h : Residual n) (D : Defect n d) :
    n*n=4*((d+3)*(d+3)*(d+3)) ↔ Tower n := by
  constructor
  · intro e; rcases residualSplit h D.2 with s | g
    · exact False.elim (Nat.not_le_of_gt s (by rw [e]; exact mulL 4 (cbMono (Nat.le_succ _))))
    · exact g
  · rintro ⟨p,hp,l,rfl,F⟩; rw [towerExact hp l F D]; nb []

theorem shiftTwo (h : Residual n) (D : Defect n d) :
    4*((d+2)*(d+2)*(d+2)) ≤ n*n ↔ Tower n := by
  constructor
  · intro e; exact (residualSplit h D.2).resolve_left (fun s => Nat.not_le_of_gt s e)
  · intro T; rw [(cubicEquality h D).mpr T]; exact mulL 4 (cbMono (Nat.le_succ _))

theorem squareIff (h : Ns n) (lo : 12 < n) (D : Defect n d) :
    (d+2)*(d+2) ≤ n ↔ Square n ∨ Double n := by
  refine ⟨squareConclusion h lo D,?_⟩
  rintro (⟨p,hp,rfl⟩ | ⟨p,hp,l,rfl,F⟩)
  · rw [defectSquare hp D]; exact Nat.le_refl _
  · rw [doubledExact hp l F D]; nb []

/-- An inverse witness, not just a disjunction: in the two outer branches the
    recovered prime is exactly d+2. The third carries the sharp cap. -/
inductive Gate (n d : Nat) : Type where
  | square (p : Nat) : p=d+2 → Prime p → n=p*p → Gate n d
  | twice (p : Nat) : p=d+2 → Prime p → 2<p → Full2 p 2 → n=2*(p*p) → Gate n d
  | below : n<(d+2)*(d+2) → 27*n ≤ 25*((d+2)*(d+2)) → Gate n d

theorem gateEq (h : Ns n) (lo : 12 < n) (D : Defect n d) (e : n=(d+2)*(d+2)) : Prime (d+2) := by
  rcases squareConclusion h lo D (Nat.le_of_eq e.symm) with ⟨p,hp,rfl⟩ | ⟨p,hp,l,rfl,F⟩
  · rw [defectSquare hp D]; exact hp
  rw [doubledExact hp l F D] at e
  exact False.elim (Nat.ne_of_lt (mulbig two.big (Nat.mul_pos hp.pos hp.pos)) e.symm)

theorem gateGt (h : Ns n) (lo : 12 < n) (D : Defect n d) (e : (d+2)*(d+2) < n) :
    Prime (d+2) ∧ 2 < d+2 ∧ Full2 (d+2) 2 ∧ n=2*((d+2)*(d+2)) := by
  rcases squareConclusion h lo D (Nat.le_of_lt e) with ⟨p,hp,rfl⟩ | ⟨p,hp,l,rfl,F⟩
  · rw [defectSquare hp D] at e; exact False.elim (Nat.lt_irrefl _ e)
  · rw [doubledExact hp l F D]; exact ⟨hp,l,F,rfl⟩

theorem gateLt (h : Ns n) (lo : 12 < n) (D : Defect n d) (e : n<(d+2)*(d+2)) :
    27*n ≤ 25*((d+2)*(d+2)) := by
  rcases gap h lo D.2 with sq | dbl | L
  · exact False.elim (Nat.not_le_of_gt e ((squareIff h lo D).mpr (.inl sq)))
  · exact False.elim (Nat.not_le_of_gt e ((squareIff h lo D).mpr (.inr dbl)))
  · exact L

def decideGate (n d : Nat) (h : Ns n) (lo : 12 < n) (D : Defect n d) : Gate n d :=
  if l : n < (d+2)*(d+2) then .below l (gateLt h lo D l)
  else if e : n=(d+2)*(d+2) then .square (d+2) rfl (gateEq h lo D e) e
  else
    let H := gateGt h lo D (Nat.lt_of_le_of_ne (Nat.le_of_not_lt l) (Ne.symm e))
    .twice (d+2) rfl H.1 H.2.1 H.2.2.1 H.2.2.2

inductive CubicGate (n d : Nat) : Type where
  | interior : Strict n d → CubicGate n d
  | boundary : Tower n → n*n=4*((d+3)*(d+3)*(d+3)) → CubicGate n d

def decideCubic (n d : Nat) (h : Residual n) (D : Defect n d) : CubicGate n d :=
  if l : n*n < 4*((d+2)*(d+2)*(d+2)) then .interior l
  else
    let T := (shiftTwo h D).mp (Nat.le_of_not_lt l)
    .boundary T ((cubicEquality h D).mpr T)

end Arithmetic
