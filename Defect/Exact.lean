module

public import Defect.Sizes

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Arithmetic
open Grid
variable {a b c d e f g i j k m n p q r x y : Nat}

theorem factorLt (h : p*x < p*m) : x < m := Nat.lt_of_not_ge fun l =>
  Nat.not_le_of_gt h (Nat.mul_le_mul_left _ l)

theorem reachZero (hn : 0 < n) : Reach n 0 := ⟨n,supportedDvd hn (dvdRefl _),.zero (dvdRefl _)⟩

theorem missingPos (h : Missing n x) : 0 < x := by
  rcases discr x 0 with e | e
  · rw [e] at h; exact False.elim (h.2.2 (reachZero h.1))
  · exact Nat.zero_lt_of_ne_zero e

theorem scaleRow (hp : Prime p) (hd : p ∣ m) : Reach (p*m) (p*x) ↔ Reach m x := by
  constructor
  · rintro ⟨a,h,H⟩; obtain ⟨b,rfl⟩ := H.sym.dvd (dvdL _ _) (dvdL _ _)
    refine ⟨b,⟨facpos h.1,?_⟩,H.cancel hp.pos⟩
    intro q hq k
    rcases hq.split (h.2 q hq (dvdTrans k (dvdR _ _))) with e | e
    · exact dvdTrans e hd
    · exact e
  · rintro ⟨a,h,H⟩; refine ⟨p*a,(supportedDvd hp.pos (dvdL _ _)).mul ⟨h.1,?_⟩,H.scale p⟩
    intro q hq k; exact dvdTrans (h.2 q hq k) (dvdR _ _)

theorem pullBare (hp : Prime p) (hd : p ∣ m) (h : Image p (Bare m) x) : Missing (p*m) x := by
  obtain ⟨y,⟨l,f⟩,rfl⟩ := h
  exact ⟨Nat.mul_lt_mul_of_pos_left l hp.pos,fun t => t p hp (dvdL _ _) (dvdL _ _),
    fun g => f ((scaleRow hp hd).mp g)⟩

theorem pushBare (hp : Prime p) (hd : p ∣ m) (h : Missing (p*m) x) (k : p ∣ x) : Image p (Bare m) x := by
  obtain ⟨y,rfl⟩ := k
  exact ⟨y,⟨factorLt h.1,fun g => h.2.2 ((scaleRow hp hd).mpr g)⟩,rfl⟩

theorem defectSquare (hp : Prime p) (D : Defect (p*p) d) : d+2=p := by
  have zero : Defect p 0 := by
    refine ⟨.nil _,?_⟩; intro k K; cases K with
    | nil => exact Nat.le_refl _
    | cons hx _ => exact False.elim (hx.2.1 (rpOfPrime hp (dvdNotSmall (missingPos hx) hx.1)))
  obtain ⟨a,e⟩ := pred hp.pos
  obtain ⟨i,H,E⟩ := bareSize hp.big (primeSize hp e) zero
  have T := sizeEquiv (imageSize hp.pos H) (fun _ => pullBare hp (dvdRefl p)) (by
    intro x hx; apply pushBare hp (dvdRefl p) hx
    rcases dvdEM p x with h | h
    · exact h
    · have R := (rpOfPrime hp h).sym; exact False.elim (hx.2.1 (rpMul R R).sym))
  have B := sizeId T D; nb [B.symm,E,e.symm]

theorem pullShort (hp : Prime p) (h : Image p (Undershoot p m) x) : Missing (p*m) x := by
  obtain ⟨y,⟨hy,f⟩,rfl⟩ := h
  refine ⟨Nat.mul_lt_mul_of_pos_left hy.1 hp.pos,fun t => t p hp (dvdL _ _) (dvdL _ _),?_⟩
  intro g; obtain ⟨u,hu,K⟩ := (fibre hp.pos hy).mp g
  obtain ⟨i,rfl⟩ := primePowerOnly hp hu; exact f ⟨i,K⟩

theorem pushShort (hp : Prime p) (h : Missing (p*m) (p*x)) (co : RelPrime m x) :
    Image p (Undershoot p m) (p*x) := by
  have u : U m x := ⟨factorLt h.1,co⟩
  refine ⟨x,⟨u,?_⟩,rfl⟩; rintro ⟨i,H⟩
  exact h.2.2 ((fibre hp.pos u).mpr ⟨p^i,(supportedDvd hp.pos (dvdRefl p)).pow i,H⟩)

theorem shortPrime (hp : Prime p) (hq : Prime q) (h : Missing (p*q) x) (hd : p ∣ x) :
    Image p (Undershoot p q) x := by
  obtain ⟨y,rfl⟩ := hd
  exact pushShort hp h (rpOfPrime hq (dvdNotSmall (facpos (missingPos h)) (factorLt h.1)))

theorem avoidShort (hp : Prime p) (hd : p ∣ m) (rp : RelPrime p q) (h : Image q (Undershoot q m) x) : ¬p ∣ x := by
  obtain ⟨y,⟨hy,_⟩,rfl⟩ := h
  intro t; rcases hp.split t with e | e
  · exact rp _ hp (dvdRefl _) e
  · exact hy.2 _ hp hd e

/-- Exact pq defect: two order deficits, with the zero residue excluded. -/
theorem defectPair (hp : Prime p) (hq : Prime q) (ne : p ≠ q) (A : p=a+1) (B : q=b+1)
    (P : Order q p i) (Q : Order p q j) (D : Defect (q*p) d) : d+i+j=a+b := by
  have rp := rpDistinct hp hq ne
  obtain ⟨l,L,G⟩ := shortSize hp.pos rp P (primeSize hp A)
  obtain ⟨t,T,H⟩ := shortSize hq.pos rp.sym Q (primeSize hq B)
  have S : Defect (q*p) (l+t) := by
    refine sumSize (imageSize hq.pos L) (imageSize hp.pos T) (fun _ => pullShort hq) ?_ ?_ ?_
    · intro x h; rw [Nat.mul_comm]; exact pullShort hp h
    · rintro x h ⟨y,_,e⟩; exact avoidShort hp (dvdRefl p) rp h ⟨y,e⟩
    intro x h
    rcases dvdEM q x with u | u
    · exact .inl (shortPrime hq hp h u)
    rcases dvdEM p x with v | v
    · rw [Nat.mul_comm q p] at h; exact .inr (shortPrime hp hq h v)
    · exact False.elim (h.2.1 (rpMul (rpOfPrime hq u).sym (rpOfPrime hp v).sym).sym)
  nb [defectUnique D S,G,H]

/-- Adding a copy of the repeated prime: the p-divisible layer is all
    inaccessible residues of qm; only the q-layer needs an order. -/
theorem defectStep (hp : Prime p) (hq : Prime q) (ne : p ≠ q) (s : Supported p m) (hd : p ∣ m)
    (X : Size (U (q*m)) a) (Y : Size (U (p*m)) b) (O : Order q (p*m) i)
    (D : Defect (q*m) d) (E : Defect (q*(p*m)) e) : e+1+i=d+a+b := by
  have rp := rpDistinct hp hq ne
  have S : Supported p (p*m) := (supportedDvd hp.pos (dvdRefl _)).mul s
  have co : RelPrime (p*m) q := fun z hz zm zq => rp z hz (S.2 z hz zm) zq
  have dm : p ∣ q*m := dvdTrans hd (dvdR _ _)
  obtain ⟨j,J,L⟩ := bareSize (Nat.lt_of_lt_of_le hq.big (lefac _ s.1)) X D
  obtain ⟨k,K,N⟩ := shortSize S.1 co O Y
  have T : Defect (q*(p*m)) (j+k) := by
    refine sumSize (imageSize hp.pos J) (imageSize hq.pos K) ?_ (fun _ => pullShort hq) ?_ ?_
    · intro x h; rw [show q*(p*m)=p*(q*m) by nb []]; exact pullBare hp dm h
    · rintro x ⟨y,_,f⟩ h; exact avoidShort hp (dvdL _ _) rp h ⟨y,f⟩
    intro x h
    rcases dvdEM p x with u | u
    · rw [show q*(p*m)=p*(q*m) by nb []] at h; exact .inl (pushBare hp dm h u)
    have c : RelPrime (p*m) x := fun z hz zm zx => rpOfPrime hp u _ hz (S.2 _ hz zm) zx
    rcases dvdEM q x with v | v
    · obtain ⟨y,rfl⟩ := v
      exact .inr (pushShort hq h (c.sym.of_dvd (dvdR _ _)).sym)
    · exact False.elim (h.2.1 (rpMul (rpOfPrime hq v).sym c.sym).sym)
  nb [defectUnique E T,L,N]

theorem exactRibbon (hp : Prime p) (hq : Prime q) (ne : p ≠ q) (A : p=a+1) (B : q=b+1)
    (P : Order q p i) (Q : Order p q j) (O : Order q (p*p) k) (D : Defect (q*(p*p)) d) :
    d+1+i+j+k = a+b+b*a+p*a := by
  obtain ⟨e,E⟩ := defectExists (Nat.mul_pos hq.pos hp.pos)
  have X := phiProductSize hq B hp.pos (rpDistinct hp hq ne) (primeSize hp A)
  have T := defectStep hp hq ne (supportedDvd hp.pos (dvdRefl p)) (dvdRefl p) X (squareSize hp A) O E D
  nb [T,defectPair hp hq ne A B P Q E]

theorem exactCube (hp : Prime p) (hq : Prime q) (ne : p ≠ q) (A : p=a+1) (B : q=b+1)
    (P : Order q p i) (Q : Order p q j) (O : Order q (p*p) k) (V : Order q (p*(p*p)) f)
    (D : Defect (q*(p*(p*p))) d) : d+2+i+j+k+f = a+b+b*a+p*a+b*(p*a)+p*p*a := by
  have pos := Nat.mul_pos hp.pos hp.pos
  obtain ⟨e,E⟩ := defectExists (Nat.mul_pos hq.pos pos)
  have rp := rpDistinct hp hq ne
  have X := phiProductSize hq B pos (rpMul rp.sym rp.sym).sym (squareSize hp A)
  have S := supportedDvd hp.pos (dvdRefl p)
  have T := defectStep hp hq ne (S.mul S) (dvdL _ _) X (cubeSize hp A) V E D
  nb [T,exactRibbon hp hq ne A B P Q O E]

end Arithmetic
