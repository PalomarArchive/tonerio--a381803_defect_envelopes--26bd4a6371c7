module

public import Defect.SpectrumOddPart

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
namespace Spectrum

variable {n m p q x : Nat}

theorem twelve_only (h : Missing 12 x) : x=10 := by
  have two : 2∣12 := ⟨6,rfl⟩
  have three : 3∣12 := ⟨4,rfl⟩
  have a := supported_prime primeTwo two
  have b := supported_prime primeThree three
  have zero : x≠0 := fun e => h.2.2 (e.symm ▸ hit_zero (by decide : 0<12))
  obtain ⟨r,hr,d,z⟩ := nonunit_factor (by decide : 0<12) h.2.1
  cases hr.split (a:=4) (b:=3) d with
  | inl v =>
    have e := only_prime primeTwo v hr
    subst r
    obtain ⟨u,rfl⟩ := z
    have lo := mLt (c:=6) h.1
    cases u with
    | zero => exact False.elim (zero rfl)
    | succ u => cases u with
      | zero => exact False.elim (miss_ne h a rfl)
      | succ u => cases u with
        | zero => exact False.elim (miss_ne h (a.step primeTwo two) rfl)
        | succ u => cases u with
          | zero => exact False.elim (miss_ne h (a.step primeThree three) rfl)
          | succ u => cases u with
            | zero => exact False.elim (miss_ne h ((a.step primeTwo two).step primeTwo two) rfl)
            | succ u =>
              have e := Nat.le_of_lt_succ lo
              have u0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
                (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ e)))))
              subst u
              rfl
  | inr v =>
      have eq := hr.eq primeThree v
      subst r
      obtain ⟨u,rfl⟩ := z
      have lo := mLt (c:=4) h.1
      cases u with
      | zero => exact False.elim (zero rfl)
      | succ u => cases u with
        | zero => exact False.elim (miss_ne h b rfl)
        | succ u => cases u with
          | zero => exact False.elim (miss_ne h (b.step primeTwo two) rfl)
          | succ u =>
            have u0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
              (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ lo))))
            subst u
            exact False.elim (miss_ne h (b.step primeThree three) rfl)

theorem twelve : defect 12=1 := by
  apply Nat.le_antisymm
  · have a : Pack (fun x => x<1) (defect 12) := (enough _).inject (fun _ => 0)
      (fun _ _ => Nat.zero_lt_one) (fun _ _ h g _ => (twelve_only h).trans (twelve_only g).symm)
    exact a.bounded (fun _ h => h)
  · exact slice_bound primeTwo ⟨3,rfl⟩ (grow (prime_units (p:=1) primeTwo) (q:=2) primeThree)

def IsSquare (n : Nat) := ∃ p, Prime p ∧ n=sq p
def DoubleRay (n : Nat) := ∃ p, Prime p ∧ 2<p ∧ n=2*sq p ∧ Generates 2 (sq p)

theorem four_divides (d : 4∣n) (hn : 0<n) : Slim n ∨ IsSquare n ∨ n=12 ∨ DoubleRay n := by
  obtain ⟨t,rfl⟩ := d
  cases Nat.lt_or_eq_of_le (rpos hn) with
  | inr e => exact .inr (.inl ⟨2,primeTwo,by rw [←e];rfl⟩)
  | inl v =>
    cases four_slope v with
    | inl s =>
      left
      rw [show (4:Nat)=2*2 from rfl,ma]
      exact s
    | inr e => exact .inr (.inr (.inl (by rw [e])))

/-- Classification at and above the normalized square boundary. -/
theorem gap (h : Repeated n) : Slim n ∨ IsSquare n ∨ n=12 ∨ DoubleRay n := by
  cases divTest 4 n with
  | isTrue d => exact four_divides d h.1
  | isFalse no =>
    obtain ⟨np,p,hp,t,rfl⟩ := h
    have tp := rpos np
    have odd := (Nat.lt_or_eq_of_le hp.1).resolve_right (fun e => no ⟨t,by rw [←e]⟩)
    cases divTest 2 t with
    | isTrue ev =>
      obtain ⟨u,rfl⟩ := ev
      have nt : ¬2∣u := by
        intro v
        obtain ⟨l,rfl⟩ := v
        exact no ⟨p*p*l,by rw [←ma 2 2,mlc,ma]⟩
      rw [mlc _ 2]
      cases even_slope hp odd (rpos tp) nt with
      | inl s => exact .inl s
      | inr g => exact .inr (.inr (.inr ⟨p,hp,odd,by rw [g.1,Nat.mul_one];rfl,g.2⟩))
    | isFalse nt =>
      cases Nat.lt_or_eq_of_le tp with
      | inr e => exact .inr (.inl ⟨p,hp,by rw [←e,Nat.mul_one];rfl⟩)
      | inl g => rw [ma]; exact .inl (odd_slope hp odd g nt)

theorem IsSquare.edge (h : IsSquare n) : n=sq (defect n+2) := by
  obtain ⟨p,hp,rfl⟩ := h
  rw [prime_square hp]

theorem DoubleRay.above (h : DoubleRay n) : sq (defect n+2)<n := by
  obtain ⟨p,hp,odd,rfl,gen⟩ := h
  rw [(double_iff hp odd).mpr gen,Nat.two_mul]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hp.pos hp.pos)

theorem excess_iff (h : Repeated n) : sq (defect n+2)<n ↔ n=12 ∨ DoubleRay n := by
  constructor
  · intro g
    exact ((gap h).resolve_left (Nat.lt_asymm g)).resolve_left (fun e => Nat.ne_of_lt g e.edge.symm)
  · intro g
    cases g with
    | inl e => rw [e,twelve]; decide
    | inr s => exact s.above

theorem square_iff (h : Repeated n) : n=sq (defect n+2) ↔ IsSquare n := by
  constructor
  · intro g
    exact ((gap h).resolve_left (fun l => Nat.ne_of_lt l g)).resolve_right
      (fun v => Nat.ne_of_lt ((excess_iff h).mpr v) g.symm)
  · exact IsSquare.edge

/-- A concrete extremizer; the six exponents are a small positive certificate. -/
theorem two_mod_nine : Generates 2 (sq 3) := by
  intro u hu
  have no := hu.2 3 primeThree (Nat.dvd_mul_right 3 3)
  have lt : u<9 := hu.1
  cases u with
  | zero => exact False.elim (no (dzero _))
  | succ u => cases u with
    | zero => exact ⟨0,0,0,rfl⟩
    | succ u => cases u with
      | zero => exact ⟨1,0,0,rfl⟩
      | succ u => cases u with
        | zero => exact False.elim (no (drefl _))
        | succ u => cases u with
          | zero => exact ⟨2,0,0,rfl⟩
          | succ u => cases u with
            | zero => exact ⟨5,0,3,rfl⟩
            | succ u => cases u with
              | zero => exact False.elim (no ⟨2,rfl⟩)
              | succ u => cases u with
                | zero => exact ⟨4,0,1,rfl⟩
                | succ u => cases u with
                  | zero => exact ⟨3,0,0,rfl⟩
                  | succ u => exact False.elim (Nat.not_le_of_lt lt
                     (by exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                       (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                         (Nat.succ_le_succ (Nat.zero_le _)))))))))))

theorem eighteen : defect 18=1 := by
  have z : defect 18+2=1+2 := (double_iff primeThree (by decide)).mpr two_mod_nine
  exact Nat.succ.inj (Nat.succ.inj z)

theorem attained : Repeated 18 ∧ 18=2*sq (defect 18+2) :=
  ⟨⟨by decide,3,primeThree,2,rfl⟩,by rw [eighteen]; rfl⟩

end Spectrum
