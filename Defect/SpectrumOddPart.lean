module

public import Defect.SpectrumSlope

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Spectrum

variable {n m p q k t : Nat}

theorem odd_prime (hp : Prime p) (odd : 2<p) : p=3 ∨ ∃ i, 4≤i ∧ p=i+1 :=
  (prime_cases hp).resolve_left (Nat.ne_of_lt odd).symm

theorem two_le_square (h : 4≤k) : 2*(k+1) ≤ sq k := by
  have g := Nat.mul_le_mul_right k h
  rw [show (4:Nat)=2+2 from rfl,am] at g
  rw [Nat.mul_succ]
  have v := Nat.mul_le_mul_left 2 (Nat.le_trans (by decide : 1≤4) h)
  rw [Nat.mul_one] at v
  exact Nat.le_trans (Nat.add_le_add_left v _) g

theorem factor_not_two (nt : ¬2∣q*t) : (¬2∣q) ∧ (¬2∣t) :=
  ⟨fun d => nt (dMul d t),fun d => nt (dLeft d q)⟩

theorem wide_extend (ht : 0<t) (nt : ¬2∣t) (s : Pack (U m) k) (w : 8*m≤sq k) :
    ∃ l, Pack (U (m*t)) l ∧ 8*(m*t)≤sq l := by
  induction t using Nat.strongRecOn generalizing k m with
  | ind t ih =>
    cases Nat.lt_or_eq_of_le ht with
    | inr e => rw [←e,Nat.mul_one]; exact ⟨_,s,w⟩
    | inl g =>
      obtain ⟨q,hq,r,rfl⟩ := primeFactor _ g
      have h := factor_not_two nt
      have rp := rpos ht
      cases q with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hq.1)
      | succ q =>
        have lo : 2≤q := by
          cases Nat.lt_or_eq_of_le hq.1 with
          | inl z => exact Nat.le_of_lt_succ z
          | inr e => exact False.elim (h.1 ⟨1,by rw [Nat.mul_one];exact e.symm⟩)
        have a : q+1≤sq q := by
          have z := Nat.mul_le_mul_right q lo
          rw [Nat.two_mul] at z
          exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt lo) _) z
        rw [←ma m]
        apply ih r (lt_prod hq.1 rp) rp h.2 (grow s hq)
        rw [←ma, Nat.mul_comm _ (q+1),square_prod]
        exact Nat.mul_le_mul a w

theorem nine_extra (ht : 1<t) (nt : ¬2∣t) : ∃ l, Pack (U (9*t)) l ∧ 8*(9*t)≤sq l := by
  obtain ⟨q,hq,r,rfl⟩ := primeFactor _ ht
  have h := factor_not_two nt
  have rp := rpos (Nat.lt_trans Nat.zero_lt_one ht)
  have s : Pack (U 9) 6 := grow_same (prime_units (p:=2) primeThree) primeThree (drefl 3)
  cases prime_cases hq with
  | inl e => subst q; exact False.elim (h.1 (drefl 2))
  | inr a =>
    rw [←ma]
    cases a with
    | inl e =>
      subst q
      exact wide_extend rp h.2 (grow_same s primeThree ⟨3,rfl⟩) (by decide)
    | inr v =>
      obtain ⟨j,hj,rfl⟩ := v
      apply wide_extend rp h.2 (grow s hq)
      rw [square_prod,←ma, Nat.mul_comm (sq j)]
      have g := Nat.mul_le_mul_left (sq 6) (two_le_square hj)
      rw [←ma] at g
      exact g

theorem wide_odd (hp : Prime p) (odd : 2<p) (ht : 0<t) (nt : ¬2∣t) :
    sq p*t=9 ∨ ∃ l, Pack (U (sq p*t)) l ∧ 8*(sq p*t)≤sq l := by
  cases odd_prime hp odd with
  | inl e =>
    subst p
    cases Nat.lt_or_eq_of_le ht with
    | inr eq => left; rw [←eq]; rfl
    | inl g => exact .inr (nine_extra g nt)
  | inr v =>
    obtain ⟨j,hj,rfl⟩ := v
    right
    apply wide_extend ht nt (grow_same (prime_units hp) hp (drefl _))
    rw [square_prod,Nat.mul_comm 8]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 8≤sq 4) (sq_mono hj))

theorem two_unit (h : ¬2∣m) : UnitAt m 2 :=
  fun _ hr d g => h (hr.eq primeTwo g ▸ d)

/-- If the 2-orbit is not full, its unit-fibre losses alone usually suffice. -/
theorem nonfull (hm : 0<m) (nt : ¬2∣m) (s : m=9 ∨ ∃ l, Pack (U m) l ∧ 8*m≤sq l)
    (w : ¬Generates 2 m) : Slim (2*m) := by
  cases orbitGate primeTwo hm with
  | full g => exact False.elim (w g)
  | gap u hu _ bad =>
    have go : ∀ {l}, Pack (U m) l → l≤2*defect (2*m) := by
      intro l z
      obtain ⟨j,e,g⟩ := orbit_half primeTwo hm (two_unit nt) z hu.2 bad
      have lo := lower (g.mono fun _ h => h.1)
      rw [Nat.two_mul]
      exact Nat.le_trans e (Nat.add_le_add lo lo)
    cases s with
    | inl eq =>
      subst m
      have lo := mLe Nat.two_pos (a:=3) (go (grow_same (prime_units (p:=2) primeThree) primeThree (drefl 3)))
      exact Nat.lt_of_lt_of_le (by decide : 2*9<sq (3+2)) (sq_mono (Nat.add_le_add_right lo 2))
    | inr g =>
      obtain ⟨l,a,b⟩ := g
      have e := Nat.le_trans b (sq_mono (go a))
      rw [square_prod,show (8:Nat)=sq 2*2 from rfl,ma] at e
      exact Nat.lt_of_le_of_lt (mLe (by decide : 0<sq 2) e)
        (sq_lt (Nat.lt_add_of_pos_right Nat.two_pos))

theorem five_prime : Prime 5 := by
  letI := primeTest 5
  decide

/-- A second layer is indispensable here: the d=3 bound only gives 7²<54. -/
theorem hole45 : Missing 54 45 := by
  have d : 3∣54 := ⟨18,rfl⟩
  refine ⟨by decide, fun g => g 3 primeThree d ⟨15,rfl⟩,?_⟩
  intro h
  obtain ⟨x,s,c⟩ := h
  obtain ⟨y,rfl⟩ := c.sym.dv (by decide : 0<9) ⟨6,rfl⟩ ⟨5,rfl⟩
  have cg := Cong.cancel (m:=6) (b:=5) (p:=9) (by decide) c
  have sy := s.factor
  cases Nat.lt_or_eq_of_le sy.1 with
  | inr e =>
    subst y
    exact Nat.ne_of_lt (by decide : 1<5) (cg.eq (by decide) (by decide))
  | inl h =>
    obtain ⟨q,hq,dy⟩ := primeFactor _ h
    have d6 : q∣6 := by
      cases hq.split (a:=9) (b:=6) (sy.2 q hq dy) with
      | inl z => exact (only_prime primeThree z hq).symm ▸ (show 3∣6 from ⟨2,rfl⟩)
      | inr z => exact z
    have e := hq.eq five_prime (cg.dv hq.pos d6 dy)
    subst q
    exact five_prime.not_one (dDrop five_prime.pos (drefl 5) (b:=1) d6)

theorem slim54 : Slim 54 := by
  have units : Pack (U 18) 6 := grow_same (double_width (k:=2) primeThree (by decide)).pack primeThree ⟨2,rfl⟩
  have s : Pack (fun r => Missing 54 r ∧ r≠45) 5 := by
    refine (units.exclude 1).inject (fun x => 3*x) ?_ (fun _ _ _ _ => mCancel primeThree.pos)
    intro i h
    refine ⟨⟨Nat.mul_lt_mul_of_pos_left h.1.1 primeThree.pos,
      fun v => v 3 primeThree ⟨18,rfl⟩ ⟨i,rfl⟩,
      fun g => h.2 (fixed_fibre primeThree ⟨6,rfl⟩ h.1 g)⟩,?_⟩
    intro e
    have eq := mCancel (a:=i) (b:=15) primeThree.pos e
    exact h.1.2 3 primeThree ⟨6,rfl⟩ ⟨5,eq⟩
  have d := lower (.add hole45 s)
  exact Nat.lt_of_lt_of_le (by decide : 54<sq (6+2)) (sq_mono (Nat.add_le_add_right d 2))

theorem slim54more (ht : 0<t) : Slim (3*(6*3*t)) := by
  cases Nat.lt_or_eq_of_le ht with
  | inr e => rw [←e,Nat.mul_one]; exact slim54
  | inl g =>
    obtain ⟨q,hq,u,rfl⟩ := primeFactor _ g
    have up := rpos ht
    have s : Pack (U 18) 6 := grow_same (double_width (k:=2) primeThree (by decide)).pack primeThree ⟨2,rfl⟩
    have l : ∃ z, Slope 3 (18*q) z ∧ 3*(18*q)<sq (z+1) := by
      cases prime_cases hq with
      | inl e => subst q; exact ⟨12,steady (grow_same s primeTwo ⟨9,rfl⟩) (by decide) (by decide)⟩
      | inr v =>
        cases v with
        | inl e => subst q; exact ⟨18,steady (grow_same s primeThree ⟨6,rfl⟩) (by decide) (by decide)⟩
        | inr a =>
          obtain ⟨j,hj,rfl⟩ := a
          have b := Nat.mul_le_mul_left (sq 6) (two_le_square hj)
          rw [←ma,Nat.mul_comm (sq 6) (sq j),←square_prod] at b
          have z := Nat.le_trans (Nat.mul_le_mul_right (j+1) (by decide : 3*18≤sq 6*2)) b
          rw [ma 3 18] at z
          exact ⟨_,steady (grow s hq) (Nat.le_trans (by decide : 3≤4*6) (Nat.mul_le_mul_right 6 hj))
            (Nat.lt_of_le_of_lt z (sq_lt (Nat.lt_succ_self _)))⟩
    obtain ⟨z,c,d⟩ := l
    rw [←ma (6*3)]
    exact slope_finish primeThree (dMul ⟨6,rfl⟩ q) c up (fun _ => dMul ⟨9,rfl⟩ q) (.inl d)

theorem twice_cube (hp : Prime p) (odd : 2<p) (ht : 0<t) : Slim (2*(sq p*(p*t))) := by
  have eq : 2*(sq p*(p*t))=p*((p*2*p)*t) := by unfold sq; poly
  rw [eq]
  cases odd_prime hp odd with
  | inl e => subst p; exact slim54more ht
  | inr v =>
    obtain ⟨j,hj,rfl⟩ := v
    have z := grow_same (double_width hp odd).pack hp (Nat.dvd_mul_right _ _)
    have w := Nat.mul_le_mul_left (sq (j+1)) (two_le_square hj)
    rw [←square_prod] at w
    have lt : (j+1)*((j+1)*2*(j+1)) < sq ((j+1)*j+1) := by
      apply Nat.lt_of_le_of_lt _ (sq_lt (Nat.lt_succ_self _))
      rw [show (j+1)*((j+1)*2*(j+1))=sq (j+1)*(2*(j+1)) by unfold sq; rw [ma,ma]]
      exact w
    have l := Nat.le_trans (by decide : 3≤2*4) (Nat.mul_le_mul hp.1 hj)
    exact slope_finish hp (Nat.dvd_mul_left _ _) (steady z l lt).1 ht
      (fun _ => dMul (Nat.dvd_mul_left 2 _) _) (.inl lt)

theorem even_slope (hp : Prime p) (odd : 2<p) (ht : 0<t) (nt : ¬2∣t) :
    Slim (2*(sq p*t)) ∨ (t=1 ∧ Generates 2 (sq p)) := by
  have up := odd_of_prime hp odd
  have np : 0<sq p*t := Nat.mul_pos (Nat.mul_pos hp.pos hp.pos) ht
  have ne : ¬2∣sq p*t := by
    intro d
    have v := (primeTwo.split d).resolve_right nt
    exact (primeTwo.split (a:=p) (b:=p) v).elim up up
  cases divTest p t with
  | isTrue d =>
    obtain ⟨u,rfl⟩ := d
    exact .inl (twice_cube hp odd (rpos ht))
  | isFalse d =>
    cases orbitGate primeTwo np with
    | gap u _ _ no =>
      apply Or.inl
      apply nonfull np ne (wide_odd hp odd ht nt)
      intro gen
      exact no (gen u (by assumption))
    | full gen =>
      cases Nat.lt_or_eq_of_le ht with
      | inr e => rw [←e,Nat.mul_one] at gen; exact .inr ⟨e.symm,gen⟩
      | inl v =>
        have tg := (Nat.lt_or_eq_of_le v).resolve_right (fun e => nt ⟨1,by rw [Nat.mul_one]; exact e.symm⟩)
        have h : UnitAt t p := fun q hq dq g => d (hq.eq hp g ▸ dq)
        exact False.elim (split_obstruction (Nat.lt_of_lt_of_le odd (le_square hp.pos)) tg (h.product h) gen)

end Spectrum
