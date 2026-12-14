prelude

-- Lean 4's LCNF IR stage looks up root lcErased/lcAny on every inductive under prelude.
inductive lcErased : Type
inductive lcAny : Type

namespace Dec11ConjecturesCore

noncomputable section

inductive False : Prop
def Not (P : Prop) : Prop := P → False
def False.elim {C : Sort u} (h : False) : C := False.rec (motive := fun _ => C) h
inductive True : Prop where | intro : True
inductive And (A B : Prop) : Prop where | intro : A → B → And A B
theorem And.left {A B : Prop} (h : And A B) : A := And.rec (fun a _ => a) h
theorem And.right {A B : Prop} (h : And A B) : B := And.rec (fun _ b => b) h
inductive Exists {α : Sort u} (P : α → Prop) : Prop where | intro (w : α) (h : P w) : Exists P
inductive Eq {α : Sort u} (a : α) : α → Prop where | refl : Eq a a
theorem Eq.symm {α : Sort u} {a b : α} (h : Eq a b) : Eq b a := Eq.rec (motive := fun x _ => Eq x a) Eq.refl h
theorem Eq.trans {α : Sort u} {a b c : α} (h1 : Eq a b) (h2 : Eq b c) : Eq a c := Eq.rec (motive := fun x _ => Eq a x) h1 h2
theorem congrArg {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : Eq a b) : Eq (f a) (f b) := Eq.rec (motive := fun x _ => Eq (f a) (f x)) Eq.refl h

inductive Nat : Type where
  | zero : Nat
  | succ : Nat → Nat

def N0 : Nat := Nat.zero
def N1 : Nat := Nat.succ N0
def N2 : Nat := Nat.succ N1

def pred (n : Nat) : Nat := Nat.rec N0 (fun m _ => m) n
def isZeroProp (n : Nat) : Prop := Nat.rec True (fun _ _ => False) n
theorem succ_ne_zero (n : Nat) (h : Eq (Nat.succ n) N0) : False :=
  @Eq.rec Nat N0 (fun x _ => isZeroProp x) True.intro (Nat.succ n) (Eq.symm h)
theorem succ_inj {a b : Nat} (h : Eq (Nat.succ a) (Nat.succ b)) : Eq a b := congrArg pred h

def add (a b : Nat) : Nat := Nat.rec a (fun _ ih => Nat.succ ih) b
theorem add_zero (a : Nat) : Eq (add a N0) a := Eq.refl
theorem add_succ (a b : Nat) : Eq (add a (Nat.succ b)) (Nat.succ (add a b)) := Eq.refl
theorem zero_add (a : Nat) : Eq (add N0 a) a :=
  Nat.rec (motive := fun x => Eq (add N0 x) x) Eq.refl (fun _ ih => congrArg Nat.succ ih) a
theorem succ_add (a b : Nat) : Eq (add (Nat.succ a) b) (Nat.succ (add a b)) :=
  Nat.rec (motive := fun x => Eq (add (Nat.succ a) x) (Nat.succ (add a x))) Eq.refl (fun _ ih => congrArg Nat.succ ih) b
theorem add_assoc (a b c : Nat) : Eq (add (add a b) c) (add a (add b c)) :=
  Nat.rec (motive := fun x => Eq (add (add a b) x) (add a (add b x))) Eq.refl (fun _ ih => congrArg Nat.succ ih) c
theorem add_comm (a b : Nat) : Eq (add a b) (add b a) :=
  Nat.rec (motive := fun x => Eq (add a x) (add x a)) (Eq.symm (zero_add a))
    (fun x ih => Eq.trans (congrArg Nat.succ ih) (Eq.symm (succ_add x a))) b
theorem add_right_cancel {a b c : Nat} : Eq (add a c) (add b c) → Eq a b :=
  Nat.rec (motive := fun x => Eq (add a x) (add b x) → Eq a b) (fun h => h) (fun _ ih h => ih (succ_inj h)) c
theorem add_left_cancel {a b c : Nat} (h : Eq (add a b) (add a c)) : Eq b c :=
  add_right_cancel (c := a) (Eq.trans (add_comm b a) (Eq.trans h (add_comm a c)))
theorem add_eq_zero_left {a b : Nat} : Eq (add a b) N0 → Eq a N0 :=
  Nat.rec (motive := fun y => Eq (add a y) N0 → Eq a N0) (fun h => h) (fun y _ h => False.elim (succ_ne_zero (add a y) h)) b

def mul (a b : Nat) : Nat := Nat.rec N0 (fun _ ih => add ih a) b
theorem mul_add (a b c : Nat) : Eq (mul a (add b c)) (add (mul a b) (mul a c)) :=
  Nat.rec (motive := fun x => Eq (mul a (add b x)) (add (mul a b) (mul a x))) Eq.refl
    (fun x ih => Eq.trans (congrArg (fun z => add z a) ih) (add_assoc (mul a b) (mul a x) a)) c

def Le (a b : Nat) : Prop := Exists (fun k => Eq (add a k) b)
def Lt (a b : Nat) : Prop := Le (Nat.succ a) b

theorem le_refl (a : Nat) : Le a a := Exists.intro N0 Eq.refl
theorem le_trans {a b c : Nat} (h1 : Le a b) (h2 : Le b c) : Le a c :=
  Exists.rec (fun k1 hk1 =>
    Exists.rec (fun k2 hk2 =>
      Exists.intro (add k1 k2)
        (Eq.trans (Eq.symm (add_assoc a k1 k2)) (Eq.trans (congrArg (fun z => add z k2) hk1) hk2))) h2) h1

theorem le_antisymm {a b : Nat} (h1 : Le a b) (h2 : Le b a) : Eq a b :=
  Exists.rec (fun k1 hk1 =>
    Exists.rec (fun k2 hk2 =>
      have hsum : Eq (add a (add k1 k2)) (add a N0) :=
        Eq.trans (Eq.symm (add_assoc a k1 k2)) (Eq.trans (congrArg (fun z => add z k2) hk1) hk2)
      have hk10 : Eq k1 N0 := add_eq_zero_left (add_left_cancel hsum)
      Eq.trans (Eq.symm (congrArg (add a) hk10)) hk1) h2) h1

theorem le_add_right (a b : Nat) : Le a (add a b) := Exists.intro b Eq.refl
theorem le_add_left (a b : Nat) : Le b (add a b) := Exists.intro a (add_comm b a)

theorem add_le_add {a b c d : Nat} (h1 : Le a b) (h2 : Le c d) : Le (add a c) (add b d) :=
  Exists.rec (fun k1 hk1 =>
    Exists.rec (fun k2 hk2 =>
      have mid : Eq (add (add a c) (add k1 k2)) (add (add a k1) (add c k2)) :=
        Eq.trans (add_assoc a c (add k1 k2))
          (Eq.trans (congrArg (add a)
            (Eq.trans (Eq.symm (add_assoc c k1 k2))
              (Eq.trans (congrArg (fun z => add z k2) (add_comm c k1)) (add_assoc k1 c k2))))
            (Eq.symm (add_assoc a k1 (add c k2))))
      Exists.intro (add k1 k2)
        (Eq.trans mid (Eq.trans (congrArg (fun z => add z (add c k2)) hk1) (congrArg (add b) hk2)))) h2) h1

theorem mul_le_mul_left (k : Nat) {a b : Nat} (h : Le a b) : Le (mul k a) (mul k b) :=
  Exists.rec (fun d hd =>
    Exists.intro (mul k d) (Eq.trans (Eq.symm (mul_add k a d)) (congrArg (mul k) hd))) h

theorem abc_uniform_bound_implies_finite_box
    (a b c radHalf K M : Nat)
    (hSum : Eq (add a b) c)
    (hUnif : Le c (mul K radHalf))
    (hRadCap : Le radHalf M) :
    And (Le a (mul K M)) (And (Le b (mul K M)) (Le c (mul K M))) :=
  have hc : Le c (mul K M) := le_trans hUnif (mul_le_mul_left K hRadCap)
  have ha : Le a (mul K M) :=
    le_trans (Eq.rec (motive := fun z _ => Le a z) (le_add_right a b) hSum) hc
  have hb : Le b (mul K M) :=
    le_trans (Eq.rec (motive := fun z _ => Le b z) (le_add_left a b) hSum) hc
  And.intro ha (And.intro hb hc)

theorem abc_quality_exceeds_implies_radical_exceeds
    (logC radScaled logRadPlusEps : Nat)
    (hQual : Lt radScaled logC)
    (hEquiv : Eq radScaled logRadPlusEps) :
    Lt logRadPlusEps logC :=
  Eq.rec (motive := fun z _ => Lt z logC) hQual hEquiv

theorem schanuel_transcendence_rank_lower_bound
    (qRank diffDim trdeg : Nat)
    (hRank : Le qRank diffDim)
    (hSchanuel : Le diffDim trdeg) :
    Le qRank trdeg :=
  le_trans hRank hSchanuel

theorem schanuel_e_pi_algebraic_independence_reduction
    (trdegEPi : Nat)
    (hLower : Le N2 trdegEPi)
    (hUpper : Le trdegEPi N2) :
    Eq trdegEPi N2 :=
  le_antisymm hUpper hLower

theorem vojta_truncated_height_to_northcott_bound
    (ampleH ramif C hMax : Nat)
    (hVojta : Le ampleH (add ramif C))
    (hCap : Le (add ramif C) hMax) :
    Le ampleH hMax :=
  le_trans hVojta hCap

theorem zilber_pink_optimal_degree_sum_bound
    (deg1 deg2 bound1 bound2 : Nat)
    (h1 : Le deg1 bound1)
    (h2 : Le deg2 bound2) :
    Le (add deg1 deg2) (add bound1 bound2) :=
  add_le_add h1 h2

theorem leopoldt_gross_kuzmin_rank_conservation
    (rp unitRank spanDim places : Nat)
    (hLeopoldt : Eq rp unitRank)
    (hGK : Eq (add spanDim N1) places) :
    Eq (add rp (add spanDim N1)) (add unitRank places) :=
  Eq.trans (congrArg (fun z => add z (add spanDim N1)) hLeopoldt) (congrArg (add unitRank) hGK)

theorem atg_root_withdrawal_taints_corpus_chain
    (ATG Adelic Monodromy Schanuel : Prop)
    (h1 : ATG → Adelic)
    (h2 : Adelic → Monodromy)
    (h3 : Monodromy → Schanuel) :
    Not Schanuel → Not ATG :=
  fun hNoS hATG => hNoS (h3 (h2 (h1 hATG)))

end
end Dec11ConjecturesCore
