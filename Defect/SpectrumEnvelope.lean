module

public import Defect.SpectrumCensus

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
namespace Spectrum

def sq (a : Nat) := a*a
variable {k m n p q t : Nat}

theorem sq_mono {a b : Nat} (g : a≤b) : sq a≤sq b := Nat.mul_le_mul g g

theorem sq_lt {a b : Nat} (h : a<b) : sq a<sq b := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt h)) (Nat.mul_lt_mul_of_pos_left h pos)

theorem le_square {a : Nat} (h : 0<a) : a≤sq a := by
  have g := Nat.mul_le_mul_left a h
  rw [Nat.mul_one] at g
  exact g

theorem plus_pos {a b c : Nat} (h : 0<c) (e : b=a+c) : a<b := e.symm ▸ Nat.lt_add_of_pos_right h

theorem tick (k : Nat) : sq (k+1) = sq k+(k+k)+1 := by
  unfold sq
  rw [Nat.mul_succ,Nat.succ_mul, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

theorem square_prod (q k : Nat) : sq (q*k) = sq q*sq k := by
  unfold sq
  rw [ma,mlc k q,ma q q]

theorem linear (q k : Nat) : q*sq (k+1) = (q*sq k+q)+(q*k+q*k) := by
  rw [tick,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one, Nat.add_right_comm]

theorem same_gain (hk : 0<k) (hq : 1<q) : q*sq (k+1)<sq (q*k+1) := by
  have g : sq k+1 ≤ q*sq k := by
    have l := Nat.mul_le_mul_right (sq k) hq
    rw [Nat.two_mul] at l
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_pos hk hk) _) l
  have w := Nat.mul_le_mul_left q g
  rw [Nat.mul_add,Nat.mul_one,←ma] at w
  rw [linear, tick (q*k), square_prod]
  exact Nat.lt_succ_of_le (Nat.add_le_add_right w _)

theorem gain (h : (q*sq k+q)+(sq k+(k+k)) < sq q*sq k) : (q+1)*sq (k+1)<sq (q*k+1) := by
  rw [Nat.succ_mul,linear,tick k,tick (q*k),square_prod,←Nat.add_assoc _ _ 1,
      Nat.add_right_comm (q*sq k+q)]
  exact Nat.succ_lt_succ (Nat.add_lt_add_right h _)

theorem three_gain (hk : 3≤k) : 3*sq (k+1)<sq (2*k+1) := by
  apply gain (q:=2)
  have h : 2 + (k+k) < sq k := by
    have v := Nat.mul_le_mul_right k hk
    rw [show (3:Nat)=2+1 from rfl,Nat.succ_mul,Nat.two_mul,Nat.add_comm (k+k)] at v
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hk _) v
  rw [Nat.add_assoc, Nat.add_left_comm 2]
  have z : sq 2*sq k=2*sq k+(sq k+sq k) := by
    rw [show sq 2 = 2+2 from rfl,am,Nat.two_mul]
  rw [z]
  exact Nat.add_lt_add_left (Nat.add_lt_add_left h _) _

theorem large_gain (hk : 0<k) (hq : 4≤q) : (q+1)*sq (k+1)<sq (q*k+1) := by
  apply gain
  have kp : 0<sq k := Nat.mul_pos hk hk
  have e : q≤q*sq k := by
    have z := Nat.mul_le_mul_left q kp
    rw [Nat.mul_one] at z
    exact z
  have b : sq k+(k+k) ≤ 3*sq k := by
    rw [show (3:Nat)=2+1 from rfl,Nat.succ_mul,Nat.two_mul,Nat.add_comm (sq k+sq k)]
    exact Nat.add_le_add_left (Nat.add_le_add (le_square hk) (le_square hk)) _
  have c : q+q+3<sq q := by
    have v := Nat.mul_le_mul_right q hq
    rw [show (4:Nat) = 2+2 from rfl,am,Nat.two_mul] at v
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_add_right q hq) _) v
  have j := Nat.mul_lt_mul_of_pos_right c kp
  rw [am,am] at j
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left e _) b) j

/-- State invariant for a constructive totient lower bound, including small widths.
    Tiny widths need an extra guard: 3|m means all three lifts will survive. -/
structure Width (p m k : Nat) : Prop where
  pos : 0<k
  pack : Pack (U m) k
  bound : p*m≤2*sq (k+1)
  guard : k≤2 → 3∣m ∨ p*m≤4*sq k

def StrictWidth (p m k : Nat) := Width p m k ∧ p*m<2*sq (k+1)

theorem widen {b : Nat} (s : Width p m k) (h : q*sq (k+1)<sq (b+1)) :
    p*(m*q)<2*sq (b+1) := by
  have v := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q s.bound)
    (by rw [mlc q]; exact Nat.mul_lt_mul_of_pos_left h Nat.two_pos : q*(2*sq (k+1)) < 2*sq (b+1))
  rw [show q*(p*m)=p*(m*q) by poly] at v
  exact v

theorem same_step (s : Width p m k) (hq : Prime q) (d : q∣m) : StrictWidth p (m*q) (q*k) := by
  have lt := widen s (same_gain s.pos hq.1)
  refine ⟨⟨Nat.mul_pos hq.pos s.pos, grow_same s.pack hq d, Nat.le_of_lt lt,?_⟩,lt⟩
  intro tiny
  have qq : q≤q*k := by
    have v := Nat.mul_le_mul_left q s.pos
    rw [Nat.mul_one] at v
    exact v
  have eq : q=2 := Nat.le_antisymm (Nat.le_trans qq tiny) hq.1
  subst q
  have ke : k=1 := Nat.le_antisymm (mLe Nat.two_pos (b:=1) tiny) s.pos
  subst k
  right
  rw [←ma]
  exact Nat.le_trans (Nat.mul_le_mul_right 2 s.bound) (by decide)

theorem three_step (s : Width p m k) : ∃ l, StrictWidth p (m*3) l := by
  cases divTest 3 m with
  | isTrue d => exact ⟨_,same_step s primeThree d⟩
  | isFalse nd =>
    have lt : p*(m*3)<2*sq (2*k+1) := by
      cases Nat.lt_or_ge k 3 with
      | inr g => exact widen s (three_gain g)
      | inl small =>
        have z := (s.guard (Nat.le_of_lt_succ small)).resolve_left nd
        rw [←ma]
        apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 3 z)
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with
        | inr e => rw [e]; decide
        | inl l => rw [Nat.le_antisymm (Nat.le_of_lt_succ l) s.pos]; decide
    exact ⟨_,⟨Nat.mul_pos Nat.two_pos s.pos,grow s.pack (q:=2) primeThree,Nat.le_of_lt lt,
      fun _ => .inl (Nat.dvd_mul_left 3 m)⟩,lt⟩

theorem width_step (s : Width p m k) (hq : Prime q) (ok : q=2 → 2∣m) :
    ∃ l, StrictWidth p (m*q) l := by
  cases Nat.lt_or_eq_of_le hq.1 with
  | inr e => subst q; exact ⟨_,same_step s primeTwo (ok rfl)⟩
  | inl gt =>
    cases Nat.lt_or_eq_of_le gt with
    | inr e => rw [←e]; exact three_step s
    | inl h =>
      have v : 4<q := by
        cases Nat.lt_or_eq_of_le h with
        | inl v => exact v
        | inr e =>
          subst q
          have eq := primeTwo.eq hq ⟨2,rfl⟩
          exact False.elim (Nat.ne_of_lt (by decide : 2<4) eq)
      cases q with
      | zero => exact False.elim (Nat.not_succ_le_zero _ v)
      | succ q =>
        have z := Nat.le_of_lt_succ v
        have lt := widen s (large_gain s.pos z)
        refine ⟨q*k, ⟨Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0<4) z) s.pos, grow s.pack hq,
          Nat.le_of_lt lt, ?_⟩,lt⟩
        intro tiny
        have qle := Nat.mul_le_mul_left q s.pos
        rw [Nat.mul_one] at qle
        exact False.elim (Nat.not_le_of_lt (by decide : 2<4) (Nat.le_trans z (Nat.le_trans qle tiny)))

/-- Strip a prime at a time, with 2 already present if an even cofactor remains. -/
theorem width_iterate (s : Width p m k) (ht : 0<t) (ok : 2∣t → 2∣m) :
    ∃ l, Width p (m*t) l ∧ (p*(m*t)<2*sq (l+1) ∨ t=1 ∧ l=k) := by
  induction t using Nat.strongRecOn generalizing m k with
  | ind t ih =>
    cases Nat.lt_or_eq_of_le ht with
    | inr e => rw [←e,Nat.mul_one]; exact ⟨k,s,.inr ⟨rfl,rfl⟩⟩
    | inl h =>
      obtain ⟨q,hq,v,rfl⟩ := primeFactor _ h
      have vp : 0<v := by
        cases Nat.eq_zero_or_pos v with
        | inl e => rw [e] at ht; exact False.elim (Nat.lt_irrefl _ ht)
        | inr g => exact g
      have lt := Nat.mul_lt_mul_of_pos_right hq.1 vp
      rw [Nat.one_mul] at lt
      obtain ⟨l,a,b⟩ := width_step s hq (fun e => ok (e ▸ Nat.dvd_mul_right q v))
      obtain ⟨j,c,w⟩ := ih v lt a vp (fun d => dMul (ok (dLeft d q)) q)
      rw [←ma m]
      refine ⟨j,c,.inl ?_⟩
      cases w with
      | inl g => exact g
      | inr pair => rw [pair.1,Nat.mul_one,pair.2]; exact b

theorem prime_width (hp : Prime (k+1)) : StrictWidth (k+1) (k+1) k := by
  have kp := Nat.le_of_lt_succ hp.1
  have z : sq (k+1)<2*sq (k+1) := by
    rw [Nat.two_mul]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hp.pos hp.pos)
  refine ⟨⟨kp,prime_units hp,Nat.le_of_lt z,?_⟩,z⟩
  intro small
  cases Nat.lt_or_eq_of_le small with
  | inr e => rw [e]; exact .inl (drefl 3)
  | inl lt => rw [Nat.le_antisymm (Nat.le_of_lt_succ lt) kp]; right; decide

theorem double_width (hp : Prime (k+1)) (odd : 2<k+1) : Width (k+1) ((k+1)*2) k := by
  have a := grow (prime_units hp) (q:=1) primeTwo
  rw [Nat.one_mul] at a
  refine ⟨Nat.le_of_lt_succ hp.1,a,?_,?_⟩
  · exact Nat.le_of_eq (by unfold sq; rw [←ma, Nat.mul_comm _ 2])
  · intro small
    rw [Nat.le_antisymm small (Nat.le_of_lt_succ odd)]
    exact .inl (Nat.dvd_mul_right 3 2)

theorem width_bound (hp : Prime p) (d : p∣m) (s : Width p m k) : k+1≤defect (p*m)+2 := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl _ s.pos)
  | succ k => exact Nat.succ_le_succ (Nat.succ_le_succ (slice_bound hp d s.pack))

def Small (n : Nat) : Prop := n<2*sq (defect n+2)

theorem strict_iterate (hp : Prime p) (d : p∣m) (s : StrictWidth p m k)
    (ht : 0<t) (ok : 2∣t → 2∣m) : Small (p*(m*t)) := by
  obtain ⟨j,w,a⟩ := width_iterate s.1 ht ok
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 2 (sq_mono (width_bound hp (dMul d t) w)))
  cases a with
  | inl lt => exact lt
  | inr e => rw [e.1,Nat.mul_one,e.2]; exact s.2

/-- Either there is strict slack, or the first doubling consumed it and no subsequent lift occurred. -/
theorem envelope_at (hp : Prime p) (ht : 0<t) :
    Small (p*(p*t)) ∨ (2<p ∧ t=2 ∧ defect (p*(p*t))+2=p) := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hp.1)
  | succ k =>
    have base := prime_width hp
    cases Nat.lt_or_eq_of_le hp.1 with
    | inr e => exact .inl (strict_iterate hp (drefl _) base ht (fun _ => ⟨1,by rw [Nat.mul_one]; exact e.symm⟩))
    | inl odd =>
      cases divTest 2 t with
      | isFalse h => exact .inl (strict_iterate hp (drefl _) base ht (fun d => False.elim (h d)))
      | isTrue h =>
        obtain ⟨u,rfl⟩ := h
        have up : 0<u := by
          cases Nat.eq_zero_or_pos u with
          | inr g => exact g
          | inl e => rw [e] at ht; exact False.elim (Nat.lt_irrefl _ ht)
        obtain ⟨j,w,alt⟩ := width_iterate (double_width hp odd) up (fun _ => Nat.dvd_mul_left 2 _)
        have lo := width_bound hp (dMul (Nat.dvd_mul_right _ 2) u) w
        rw [←ma (k+1) 2]
        cases alt with
        | inl g => exact .inl (Nat.lt_of_lt_of_le g (Nat.mul_le_mul_left 2 (sq_mono lo)))
        | inr e =>
          cases Nat.lt_or_eq_of_le lo with
          | inl g => exact .inl (Nat.lt_of_le_of_lt w.bound (Nat.mul_lt_mul_of_pos_left (sq_lt g) Nat.two_pos))
          | inr g => exact .inr ⟨odd,by rw [e.1,Nat.mul_one],g.symm.trans (congrArg Nat.succ e.2)⟩

def Repeated (n : Nat) : Prop := 0<n ∧ ∃ p, Prime p ∧ p*p∣n

theorem classify (h : Repeated n) : Small n ∨ (∃ p, Prime p ∧ 2<p ∧ n=2*sq p ∧ defect n+2=p) := by
  obtain ⟨pos,p,hp,t,rfl⟩ := h
  have ht : 0<t := by
    cases Nat.eq_zero_or_pos t with
    | inr v => exact v
    | inl e => rw [e] at pos; exact False.elim (Nat.lt_irrefl _ pos)
  rw [ma]
  cases envelope_at hp ht with
  | inl lt => exact .inl lt
  | inr g => exact .inr ⟨p,hp,g.1,by rw [g.2.1,←ma,Nat.mul_comm _ 2]; rfl,g.2.2⟩

/-- Sharp inverse bound for the actual count of nonunit holes, over every nonsquarefree n. -/
theorem envelope (h : Repeated n) : n≤2*sq (defect n+2) := by
  cases classify h with
  | inl lt => exact Nat.le_of_lt lt
  | inr e =>
    obtain ⟨p,_,_,a,b⟩ := e
    rw [b]; exact Nat.le_of_eq a

end Spectrum
