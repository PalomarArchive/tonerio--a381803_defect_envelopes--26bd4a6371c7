module

public import Defect.SpectrumNat

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Spectrum

/-- k different witnesses of P. This cardinality definition does not quotient lists. -/
inductive Pack : (Nat → Prop) → Nat → Prop where
  | nil {P} : Pack P 0
  | add {P : Nat → Prop} {k x} (hx : P x) (rest : Pack (fun y => P y ∧ y≠x) k) : Pack P (k+1)

variable {P Q R : Nat → Prop} {k l n : Nat}

theorem Pack.mono (s : Pack P k) (g : ∀ x, P x → Q x) : Pack Q k := by
  induction s generalizing Q with
  | nil => exact .nil
  | add hx _ ih => exact .add (g _ hx) (ih (fun a h => ⟨g a h.1,h.2⟩))

theorem Pack.inject (s : Pack P k) (f : Nat → Nat) (hf : ∀ x, P x → Q (f x))
    (inj : ∀ x y, P x → P y → f x = f y → x=y) : Pack Q k := by
  induction s generalizing Q with
  | nil => exact .nil
  | @add P k x hx _ ih =>
    refine .add (hf x hx) (ih ?_ ?_)
    · exact fun y h => ⟨hf _ h.1,fun e => h.2 (inj y x h.1 hx e)⟩
    · exact fun a b ha hb => inj a b ha.1 hb.1

theorem Pack.plus (s : Pack P k) (t : Pack Q l) (a : ∀ x, P x → R x)
    (b : ∀ y, Q y → R y) (disj : ∀ x, P x → Q x → False) : Pack R (k+l) := by
  induction t generalizing R with
  | nil => exact s.mono a
  | @add Q l y hy _ ih =>
    refine .add (b _ hy) (ih ?_ ?_ ?_)
    · exact fun x hx => ⟨a x hx,fun e => disj y (e ▸ hx) hy⟩
    · exact fun z hz => ⟨b z hz.1,hz.2⟩
    · exact fun z hz g => disj _ hz g.1

theorem Pack.substitute (s : Pack P k) (layer : Nat → Nat → Prop)
    (make : ∀ x, P x → Pack (layer x) l)
    (sub : ∀ x y, P x → layer x y → Q y)
    (unique : ∀ x z y, P x → P z → layer x y → layer z y → x=z) : Pack Q (l*k) := by
  induction s generalizing Q with
  | nil => exact .nil
  | @add P k x hx _ ih =>
    rw [Nat.mul_succ]
    have left : Pack (fun y => ∃ z, (P z ∧ z≠x) ∧ layer z y) (l*k) :=
      ih (fun z h => make _ h.1) (fun z y h v => ⟨z,h,v⟩) (fun u v y h g => unique u v y h.1 g.1)
    refine left.plus (make x hx) ?_ (fun y => sub x y hx) ?_
    · intro y h
      obtain ⟨z,hz,v⟩ := h
      exact sub z y hz.1 v
    · intro y h g
      obtain ⟨z,hz,v⟩ := h
      exact hz.2 (unique z x y hz.1 hx v g)

theorem Pack.pop (s : Pack P k) (e : k=l+1) : ∃ x, P x ∧ Pack (fun y => P y ∧ y≠x) l := by
  cases s with
  | nil => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) e)
  | add hx rest => exact ⟨_,hx,(Nat.succ.inj e) ▸ rest⟩

/-- Removing at most one failed test from a witness set. -/
theorem Pack.drop (s : Pack P (k+1)) (test : ∀ x, Decidable (Q x))
    (one : ∀ x y, P x → P y → ¬Q x → ¬Q y → x=y) : Pack (fun x => P x ∧ Q x) k := by
  induction k generalizing P with
  | zero => exact .nil
  | succ k ih =>
    obtain ⟨x,hx,rest⟩ := s.pop (l:=k+1) rfl
    cases test x with
    | isTrue ok =>
      refine .add ⟨hx,ok⟩ ?_
      have sub := ih rest (fun y z a b => one y z a.1 b.1)
      exact sub.mono (fun y h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
    | isFalse bad =>
      refine rest.mono ?_
      intro y hy
      cases test y with
      | isTrue ok => exact ⟨hy.1,ok⟩
      | isFalse no => exact False.elim (hy.2 (one y x hy.1 hx no bad))

theorem Pack.exclude (s : Pack P (k+1)) (x : Nat) : Pack (fun y => P y ∧ y≠x) k := by
  refine s.drop (fun y => inferInstanceAs (Decidable (y≠x))) ?_
  intro u v _ _ nu nv
  cases Nat.decEq u x with
  | isFalse h => exact False.elim (nu h)
  | isTrue h =>
    cases Nat.decEq v x with
    | isFalse g => exact False.elim (nv g)
    | isTrue g => exact h.trans g.symm

theorem Pack.range (n : Nat) : Pack (fun x => x<n) n := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .add (Nat.lt_succ_self n) (ih.mono (fun x h => ⟨Nat.lt_succ_of_lt h,Nat.ne_of_lt h⟩))

theorem Pack.bounded (s : Pack P k) (b : ∀ x, P x → x<n) : k≤n := by
  induction n generalizing P k with
  | zero =>
    cases s with
    | nil => exact Nat.le_refl _
    | add h _ => exact False.elim (Nat.not_succ_le_zero _ (b _ h))
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      apply Nat.succ_le_succ
      refine ih (s.exclude n) ?_
      exact fun x h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (b x h.1))).resolve_right h.2

/-- A census also carries its finite upper-bound proof. -/
structure Size (P : Nat → Prop) where
  val : Nat
  enough : Pack P val
  upper : ∀ j, Pack P j → j≤val

def prefixSize (P : Nat → Prop) (test : ∀ x, Decidable (P x)) (n : Nat) :
    Size (fun x => x<n ∧ P x) :=
  Nat.rec (motive:=fun k => Size (fun x => x<k ∧ P x))
    ⟨0,.nil,fun _ s => s.bounded (fun _ h => h.1)⟩
    (fun k a => match test k with
    | .isTrue yes => ⟨a.val+1,.add ⟨Nat.lt_succ_self _,yes⟩ (a.enough.mono
        (fun _ h => ⟨⟨Nat.lt_succ_of_lt h.1,h.2⟩,Nat.ne_of_lt h.1⟩)),by
          intro j pack
          cases j with
          | zero => exact Nat.zero_le _
          | succ j =>
            apply Nat.succ_le_succ
            exact a.upper j ((pack.exclude k).mono fun _ h =>
              ⟨(Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h.1.1)).resolve_right h.2,h.1.2⟩)⟩
    | .isFalse no => ⟨a.val,a.enough.mono (fun _ h => ⟨Nat.lt_succ_of_lt h.1,h.2⟩),by
        intro j pack
        exact a.upper j (pack.mono fun _ h =>
          ⟨(Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h.1)).resolve_right (fun e => no (e ▸ h.2)),h.2⟩)⟩) n

end Spectrum
