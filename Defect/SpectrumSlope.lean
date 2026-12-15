module

public import Defect.SpectrumSplit

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Spectrum

variable {m n k p q t : Nat}

def Slim (n : Nat) := n<sq (defect n+2)

theorem from_units (hp : Prime p) (d : p∣m) (kp : 0<k) (s : Pack (U m) k)
    (h : p*m<sq (k+1)) : Slim (p*m) := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl _ kp)
  | succ k => exact Nat.lt_of_lt_of_le h (sq_mono (Nat.add_le_add_right (slice_bound hp d s) 2))

theorem prime_cases (hq : Prime q) : q=2 ∨ q=3 ∨ ∃ j, 4≤j ∧ q=j+1 := by
  cases Nat.lt_or_eq_of_le hq.1 with
  | inr e => exact .inl e.symm
  | inl h =>
    right
    cases Nat.lt_or_eq_of_le h with
    | inr e => exact .inl e.symm
    | inl g =>
      right
      cases Nat.lt_or_eq_of_le g with
      | inr e =>
        have d : 2∣q := e ▸ (show 2∣4 from ⟨2,rfl⟩)
        exact False.elim (Nat.ne_of_lt h (primeTwo.eq hq d))
      | inl v =>
        cases q with
        | zero => exact False.elim (Nat.not_succ_le_zero _ v)
        | succ j => exact ⟨j,Nat.le_of_lt_succ v,rfl⟩

structure Slope (p m k : Nat) : Prop where
  lo : 2≤k
  pack : Pack (U m) k
  bound : p*m≤sq (k+1)
  small : k=2 → 3∣m ∨ p*m≤8

theorem steady (s : Pack (U m) k) (l : 3≤k) (g : p*m<sq (k+1)) :
    Slope p m k ∧ p*m<sq (k+1) :=
  ⟨⟨Nat.le_of_lt l,s,Nat.le_of_lt g,fun e => False.elim (Nat.ne_of_lt l e.symm)⟩,g⟩

theorem Slope.up {l : Nat} (s : Slope p m k) (g : q*sq (k+1)<sq (l+1)) :
    p*(m*q)<sq (l+1) := by
  have z := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q s.bound) g
  rw [mlc q p,Nat.mul_comm q m] at z
  exact z

theorem Slope.lift (s : Slope p m k) (hq : Prime q) (ok : q=2 → 2∣m) :
    ∃ l, Slope p (m*q) l ∧ p*(m*q)<sq (l+1) := by
  have pos := Nat.lt_of_lt_of_le Nat.two_pos s.lo
  cases divTest q m with
  | isTrue d =>
    have hi := Nat.le_trans (by decide : 3≤2*2) (Nat.mul_le_mul hq.1 s.lo)
    exact ⟨_,steady (grow_same s.pack hq d) hi (s.up (same_gain pos hq.1))⟩
  | isFalse no =>
    cases prime_cases hq with
    | inl e => subst q; exact False.elim (no (ok rfl))
    | inr c =>
      cases c with
      | inl e =>
        subst q
        have h : p*(m*3)<sq (2*k+1) := by
          cases Nat.lt_or_eq_of_le s.lo with
          | inl l => exact s.up (three_gain l)
          | inr e =>
            have small := (s.small e.symm).resolve_left no
            rw [←ma,←e]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 3 small) (by decide)
        exact ⟨_,steady (grow s.pack (q:=2) hq)
          (Nat.le_trans (by decide : 3≤2*2) (Nat.mul_le_mul_left 2 s.lo)) h⟩
      | inr c =>
        obtain ⟨j,l,rfl⟩ := c
        exact ⟨_,steady (grow s.pack hq) (Nat.le_trans (by decide : 3≤4*2) (Nat.mul_le_mul l s.lo))
          (s.up (large_gain pos l))⟩

theorem slope_finish (hp : Prime p) (d : p∣m) (s : Slope p m k) (ht : 0<t)
    (ok : 2∣t → 2∣m) (enter : p*m<sq (k+1) ∨ 1<t) : Slim (p*(m*t)) := by
  induction t using Nat.strongRecOn generalizing m k with
  | ind t ih =>
    cases Nat.lt_or_eq_of_le ht with
    | inr e =>
      rw [←e,Nat.mul_one]
      exact from_units hp d (Nat.lt_of_lt_of_le Nat.two_pos s.lo) s.pack (enter.resolve_right (fun h => Nat.ne_of_lt h e))
    | inl v =>
      obtain ⟨q,hq,r,rfl⟩ := primeFactor _ v
      have rp := rpos ht
      obtain ⟨l,g,b⟩ := s.lift hq (fun e => ok (e ▸ Nat.dvd_mul_right q r))
      rw [←ma m]
      exact ih r (lt_prod hq.1 rp) (dMul d q) g rp (fun e => dMul (ok (dLeft e q)) q) (.inl b)

theorem odd_slope (hp : Prime p) (odd : 2<p) (ht : 1<t) (nt : ¬2∣t) : Slim (p*(p*t)) := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero _ odd)
  | succ k =>
    have s : Slope (k+1) (k+1) k :=
      ⟨Nat.le_of_lt_succ odd,prime_units hp,Nat.le_refl _,fun e => .inl (by rw [e]; exact drefl 3)⟩
    exact slope_finish hp (drefl _) s (Nat.lt_trans Nat.zero_lt_one ht)
      (fun d => False.elim (nt d)) (.inr ht)

theorem twelve_lift (hq : Prime q) : ∃ k, Slope 2 (6*q) k ∧ 2*(6*q)<sq (k+1) := by
  have s := grow (prime_units (p:=1) primeTwo) (q:=2) primeThree
  cases prime_cases hq with
  | inl e => subst q; exact ⟨4,steady (grow_same s primeTwo ⟨3,rfl⟩) (by decide) (by decide)⟩
  | inr v =>
    cases v with
    | inl e => subst q; exact ⟨6,steady (grow_same s primeThree ⟨2,rfl⟩) (by decide) (by decide)⟩
    | inr g =>
      obtain ⟨j,h,rfl⟩ := g
      have jj : 3*(j+1) ≤ sq j := by
        rw [Nat.mul_succ]
        have v := Nat.mul_le_mul_right j h
        rw [show (4:Nat)=3+1 from rfl,Nat.succ_mul] at v
        exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt h) _) v
      have cmp := Nat.mul_le_mul_right (sq 2) jj
      rw [←square_prod] at cmp
      have eq : 2*(6*(j+1))=3*(j+1)*4 := by
        rw [←ma, Nat.mul_comm _ 4,←ma]
      refine ⟨j*2,steady (grow s hq) (Nat.le_trans (by decide : 3≤4*2) (Nat.mul_le_mul_right 2 h)) ?_⟩
      rw [eq]
      exact Nat.lt_of_le_of_lt cmp (sq_lt (Nat.lt_succ_self _))

theorem four_slope (ht : 1<t) : Slim (2*(2*t)) ∨ t=3 := by
  obtain ⟨q,hq,r,rfl⟩ := primeFactor _ ht
  have rp := rpos (Nat.lt_trans Nat.zero_lt_one ht)
  cases prime_cases hq with
  | inl e =>
    subst q
    left
    have s : Slope 2 4 2 := ⟨by decide,grow_same (prime_units (p:=1) primeTwo) primeTwo (drefl 2),
      by decide,fun _ => .inr (by decide)⟩
    rw [←ma 2 2 r]
    exact slope_finish primeTwo ⟨2,rfl⟩ s rp (fun _ => ⟨2,rfl⟩) (.inl (by decide))
  | inr g =>
    cases g with
    | inl e =>
      subst q
      cases Nat.lt_or_eq_of_le rp with
      | inr e => right; rw [←e,Nat.mul_one]
      | inl z =>
        left
        obtain ⟨b,hb,v,rfl⟩ := primeFactor _ z
        obtain ⟨k,s,h⟩ := twelve_lift hb
        rw [←ma 2 3,←ma (2*3)]
        have dv := dMul (Nat.dvd_mul_right 2 3) b
        exact slope_finish primeTwo dv s (rpos rp) (fun _ => dv) (.inl h)
    | inr z =>
      left
      obtain ⟨j,l,rfl⟩ := z
      have a := grow (prime_units (p:=1) primeTwo) hq
      rw [Nat.mul_one] at a
      have v := large_gain Nat.zero_lt_one l
      rw [Nat.mul_one] at v
      have eq : 2*(2*(j+1))=(j+1)*sq (1+1) := by rw [←ma,Nat.mul_comm _ (j+1)]; rfl
      have b : 2*(2*(j+1))<sq (j+1) := eq.symm ▸ v
      have s := steady a (Nat.le_of_lt l) b
      rw [←ma 2 (j+1)]
      exact slope_finish primeTwo (Nat.dvd_mul_right _ _) s.1 rp (fun _ => Nat.dvd_mul_right _ _) (.inl s.2)

end Spectrum
