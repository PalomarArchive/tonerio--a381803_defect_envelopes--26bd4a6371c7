module

public import Defect.Powers

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Arithmetic
open Grid
variable {a b c d k m n p q r x y : Nat}

/-- Positive integers all of whose prime factors divide the modulus. -/
def Supported (n a : Nat) := 0 < a ∧ ∀ p, Prime p → p ∣ a → p ∣ n
/-- Existence of a product of the prime generators congruent to x. -/
def Reach (n x : Nat) := ∃ a, Supported n a ∧ Cong n a x
def Missing (n x : Nat) := x < n ∧ ¬RelPrime n x ∧ ¬Reach n x
/-- Graph of OEIS A381803 using the actual ambient residue set [0,n). -/
def Defect (n d : Nat) := Size (Missing n) d
abbrev Budget (n d : Nat) := Upper (Missing n) d

theorem supportedOne (n : Nat) : Supported n 1 :=
  ⟨by decide,fun _ hp h => False.elim (dvdNotSmall (by decide) hp.big h)⟩

theorem supportedDvd (ha : 0 < a) (hd : a ∣ n) : Supported n a :=
  ⟨ha,fun _ _ h => dvdTrans h hd⟩

theorem Supported.mul (h : Supported n a) (k : Supported n b) : Supported n (a*b) := by
  refine ⟨Nat.mul_pos h.1 k.1,?_⟩; intro p hp hd
  rcases hp.split hd with ha | hb
  · exact h.2 p hp ha
  · exact k.2 p hp hb

theorem Supported.pow (h : Supported n a) (e : Nat) : Supported n (a^e) := by
  induction e with
  | zero => exact supportedOne n
  | succ e ih => exact ih.mul h

theorem supportedInd (P : Nat → Prop) (one : P 1)
    (step : ∀ p, Prime p → p ∣ n → ∀ b, P b → P (p*b)) (h : Supported n a) : P a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases Nat.eq_or_lt_of_le h.1 with e | l
    · rw [←e]; exact one
    obtain ⟨p,hp,hd,_⟩ := leastPrime l
    have hpn := h.2 p hp hd
    obtain ⟨b,rfl⟩ := hd
    have hb := facpos h.1
    exact step p hp hpn b (ih b (mulbig hp.big hb) ⟨hb,fun q hq hqb => h.2 q hq (dvdTrans hqb (dvdR _ _))⟩)

theorem monoid (n x : Nat) : Reach n x ↔ ∀ P : Nat → Prop, P 1 →
    (∀ p, Prime p → p ∣ n → ∀ b, P b → P (p*b)) → (∀ a b, Cong n a b → P a → P b) → P x := by
  constructor
  · rintro ⟨a,h,H⟩ P one step shift; exact shift a x H (supportedInd P one step h)
  · intro H
    exact H (Reach n) ⟨1,supportedOne n,.refl _ _⟩ (by
      rintro p hp hd b ⟨a,h,k⟩; exact ⟨p*a,(supportedDvd hp.pos hd).mul h,k.times p⟩)
      (by rintro a b g ⟨c,h,k⟩; exact ⟨c,h,k.tr g⟩)

theorem primePowerOnly (hp : Prime p) (h : Supported p a) : ∃ e : Nat, a = p^e := by
  apply supportedInd (fun x => ∃ e : Nat, x = p^e) ⟨0,rfl⟩ _ h
  rintro q hq hd b ⟨e,rfl⟩
  rw [hp.indiv hq.big hd]; exact ⟨e+1,Nat.mul_comm _ _⟩

/-- Constructive closure: extend a partial monoid one residue at a time until
    it is closed. The interval size bounds the number of strict extensions. -/
def Frontier (n : Nat) (P : Nat → Prop) (x : Nat) :=
  x < n ∧ P x ∧ ∃ p, Prime p ∧ p ∣ n ∧ ∃ y, y < n ∧ Cong n (p*x) y ∧ ¬P y

theorem frontierEM (hm : 0 < n) {P : Nat → Prop} (em : ∀ x, P x ∨ ¬P x) (x : Nat) :
    Frontier n P x ∨ ¬Frontier n P x := by
  rcases Nat.lt_or_ge x n with hx | hx
  · rcases em x with H | H
    · let Q := fun p => Prime p ∧ p ∣ n ∧ ∃ y, y < n ∧ Cong n (p*x) y ∧ ¬P y
      have test (p : Nat) : Q p ∨ ¬Q p := by
        rcases primeEM p with hp | hp
        · rcases dvdEM p n with hd | hd
          · obtain ⟨y,hy,C⟩ := reduce hm (p*x)
            rcases em y with e | e
            · right; rintro ⟨_,_,z,hz,K,k⟩; rw [(K.sym.tr C).unique hz hy] at k; exact k e
            · exact .inl ⟨hp,hd,y,hy,C,e⟩
          · exact .inr fun t => hd t.2.1
        · exact .inr fun t => hp t.1
      rcases findSmall Q test (n+1) with ⟨p,_,k,_⟩ | miss
      · exact .inl ⟨hx,H,p,k⟩
      · right; rintro ⟨_,_,p,k⟩; exact miss p (Nat.lt_succ_of_le (dvdLe k.2.1 hm)) k
    · exact .inr fun t => H t.2.1
  · exact .inr fun t => Nat.not_lt_of_ge hx t.1

theorem reachEM (hn : 0 < n) (hy : y < n) : Reach n y ∨ ¬Reach n y := by
  obtain ⟨z,hz,H⟩ := reduce hn 1
  suffices grow : ∀ (fuel k : Nat) (P : Nat → Prop), n ≤ fuel+k → P z →
      (∀ x, P x → x < n ∧ Reach n x) → (∀ x, P x ∨ ¬P x) → Many P k → Reach n y ∨ ¬Reach n y by
    apply grow n 1 (fun x => x = z) (by nb []) rfl _ (fun x => discr x z) (.single (x:=z) rfl)
    intro x e; rw [e]; exact ⟨hz,1,supportedOne n,H⟩
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro k P L start sound em count
    rcases findSmall (Frontier n P) (frontierEM hn em) n with ⟨x,_,⟨_,hx,p,hp,hd,w,hw,C,fresh⟩,_⟩ | closed
    · have big : Many (fun u => u = w ∨ P u) (k+1) := by
        apply Many.cons (x:=w) (.inl rfl)
        apply count.mono; intro u hu; refine ⟨.inr hu,?_⟩; intro e; rw [e] at hu; exact fresh hu
      have sw : Reach n w := by
        obtain ⟨a,h,B⟩ := (sound x hx).2
        exact ⟨p*a,(supportedDvd hp.pos hd).mul h,(B.times p).tr C⟩
      have snd (u : Nat) (hu : u = w ∨ P u) : u < n ∧ Reach n u := by
        rcases hu with e | e
        · rw [e]; exact ⟨hw,sw⟩
        · exact sound u e
      have tests (u : Nat) : (u = w ∨ P u) ∨ ¬(u = w ∨ P u) := by
        rcases discr u w with e | e
        · exact .inl (.inl e)
        rcases em u with h | h
        · exact .inl (.inr h)
        · exact .inr fun t => h (t.resolve_left e)
      cases fuel with
      | zero => exact False.elim (Nat.lt_irrefl k (show k+1 ≤ k by nb [big.bound (fun u hu => (snd u hu).1),L]))
      | succ f => exact ih f (Nat.lt_succ_self f) (k+1) _ (by nb [L]) (.inr start) snd tests big
    · rcases em y with seen | unseen
      · exact .inl (sound y seen).2
      right; rintro ⟨a,ha,C⟩; apply unseen
      have path : ∃ x, x < n ∧ P x ∧ Cong n a x := by
        apply supportedInd (fun b => ∃ x, x < n ∧ P x ∧ Cong n b x) ⟨z,hz,start,H⟩ _ ha
        rintro p hp hd b ⟨x,hx,k,B⟩
        obtain ⟨w,hw,W⟩ := reduce hn (p*x)
        have pw := (em w).resolve_right fun u => closed x hx ⟨hx,k,p,hp,hd,w,hw,W,u⟩
        exact ⟨w,hw,pw,(B.times p).tr W⟩
      obtain ⟨x,hx,k,B⟩ := path; rw [(C.sym.tr B).unique hy hx]; exact k

theorem defectExists (hn : 0 < n) : ∃ d, Defect n d := by
  apply finiteSize (fun _ h => h.1)
  intro x; rcases Nat.lt_or_ge x n with h | h
  · rcases rpEM hn x with k | k
    · exact .inr fun t => t.2.1 k
    rcases reachEM hn h with l | l
    · exact .inr fun t => t.2.2 l
    · exact .inl ⟨h,k,l⟩
  · exact .inr fun t => Nat.not_lt_of_ge h t.1

theorem defectUnique (h : Defect n a) (k : Defect n b) : a = b := Nat.le_antisymm (k.2 h.1) (h.2 k.1)

end Arithmetic
