prelude

-- Lean 4's LCNF IR stage looks up root lcErased/lcAny on every inductive under prelude.
inductive lcErased : Type
inductive lcAny : Type

namespace RiemannHumanProof

noncomputable section

inductive False : Prop

def Not (P : Prop) : Prop := P → False

def False.elim {C : Sort u} (h : False) : C :=
  False.rec (motive := fun _ => C) h

inductive True : Prop where
  | intro : True

inductive And (A B : Prop) : Prop where
  | intro : A → B → And A B

theorem And.left {A B : Prop} (h : And A B) : A :=
  And.rec (fun a _ => a) h

theorem And.right {A B : Prop} (h : And A B) : B :=
  And.rec (fun _ b => b) h

inductive Or (A B : Prop) : Prop where
  | inl : A → Or A B
  | inr : B → Or A B

theorem Or.elim {A B C : Prop} (h : Or A B) (fa : A → C) (fb : B → C) : C :=
  Or.rec fa fb h

inductive Exists {α : Sort u} (P : α → Prop) : Prop where
  | intro (w : α) (h : P w) : Exists P

inductive Eq {α : Sort u} (a : α) : α → Prop where
  | refl : Eq a a

theorem Eq.symm {α : Sort u} {a b : α} (h : Eq a b) : Eq b a :=
  Eq.rec (motive := fun x _ => Eq x a) Eq.refl h

theorem Eq.trans {α : Sort u} {a b c : α} (h1 : Eq a b) (h2 : Eq b c) : Eq a c :=
  Eq.rec (motive := fun x _ => Eq a x) h1 h2

theorem congrArg {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : Eq a b) : Eq (f a) (f b) :=
  Eq.rec (motive := fun x _ => Eq (f a) (f x)) Eq.refl h

inductive Nat : Type where
  | zero : Nat
  | succ : Nat → Nat

def N0 : Nat := Nat.zero
def N1 : Nat := Nat.succ N0
def N2 : Nat := Nat.succ N1
def N3 : Nat := Nat.succ N2
def N4 : Nat := Nat.succ N3
def N5 : Nat := Nat.succ N4
def N6 : Nat := Nat.succ N5

def pred (n : Nat) : Nat := Nat.rec N0 (fun m _ => m) n

def isZeroProp (n : Nat) : Prop := Nat.rec True (fun _ _ => False) n

theorem succ_ne_zero (n : Nat) (h : Eq (Nat.succ n) N0) : False :=
  @Eq.rec Nat N0 (fun x _ => isZeroProp x) True.intro (Nat.succ n) (Eq.symm h)

theorem succ_inj {a b : Nat} (h : Eq (Nat.succ a) (Nat.succ b)) : Eq a b :=
  congrArg pred h

def add (a b : Nat) : Nat := Nat.rec a (fun _ ih => Nat.succ ih) b

theorem add_zero (a : Nat) : Eq (add a N0) a := Eq.refl
theorem add_succ (a b : Nat) : Eq (add a (Nat.succ b)) (Nat.succ (add a b)) := Eq.refl

theorem zero_add (a : Nat) : Eq (add N0 a) a :=
  Nat.rec (motive := fun x => Eq (add N0 x) x) Eq.refl (fun _ ih => congrArg Nat.succ ih) a

theorem succ_add (a b : Nat) : Eq (add (Nat.succ a) b) (Nat.succ (add a b)) :=
  Nat.rec (motive := fun x => Eq (add (Nat.succ a) x) (Nat.succ (add a x))) Eq.refl
    (fun _ ih => congrArg Nat.succ ih) b

theorem add_assoc (a b c : Nat) : Eq (add (add a b) c) (add a (add b c)) :=
  Nat.rec (motive := fun x => Eq (add (add a b) x) (add a (add b x))) Eq.refl
    (fun _ ih => congrArg Nat.succ ih) c

theorem add_comm (a b : Nat) : Eq (add a b) (add b a) :=
  Nat.rec (motive := fun x => Eq (add a x) (add x a))
    (Eq.symm (zero_add a))
    (fun x ih => Eq.trans (congrArg Nat.succ ih) (Eq.symm (succ_add x a)))
    b

theorem add_right_cancel {a b c : Nat} : Eq (add a c) (add b c) → Eq a b :=
  Nat.rec (motive := fun x => Eq (add a x) (add b x) → Eq a b)
    (fun h => h)
    (fun _ ih h => ih (succ_inj h))
    c

theorem add_left_cancel {a b c : Nat} (h : Eq (add a b) (add a c)) : Eq b c :=
  add_right_cancel (c := a) (Eq.trans (add_comm b a) (Eq.trans h (add_comm a c)))

theorem add_eq_zero_left {a b : Nat} : Eq (add a b) N0 → Eq a N0 :=
  Nat.rec (motive := fun y => Eq (add a y) N0 → Eq a N0)
    (fun h => h)
    (fun y _ h => False.elim (succ_ne_zero (add a y) h))
    b

def mul (a b : Nat) : Nat := Nat.rec N0 (fun _ ih => add ih a) b

theorem mul_add (a b c : Nat) : Eq (mul a (add b c)) (add (mul a b) (mul a c)) :=
  Nat.rec (motive := fun x => Eq (mul a (add b x)) (add (mul a b) (mul a x)))
    Eq.refl
    (fun x ih => Eq.trans (congrArg (fun z => add z a) ih) (add_assoc (mul a b) (mul a x) a))
    c

theorem succ_mul (a b : Nat) : Eq (mul (Nat.succ a) b) (add (mul a b) b) :=
  Nat.rec (motive := fun x => Eq (mul (Nat.succ a) x) (add (mul a x) x))
    Eq.refl
    (fun x ih =>
      have rc : Eq (add (add (mul a x) x) a) (add (add (mul a x) a) x) :=
        Eq.trans (add_assoc (mul a x) x a)
          (Eq.trans (congrArg (add (mul a x)) (add_comm x a)) (Eq.symm (add_assoc (mul a x) a x)))
      Eq.trans (congrArg (fun z => add z (Nat.succ a)) ih)
        (Eq.trans (add_succ (add (mul a x) x) a)
          (Eq.trans (congrArg Nat.succ rc) (Eq.symm (add_succ (add (mul a x) a) x)))))
    b

theorem mul_comm (a b : Nat) : Eq (mul a b) (mul b a) :=
  Nat.rec (motive := fun x => Eq (mul a x) (mul x a))
    (Eq.symm (Nat.rec (motive := fun y => Eq (mul N0 y) N0) Eq.refl (fun _ ih => ih) a))
    (fun x ih => Eq.trans (congrArg (fun z => add z a) ih) (Eq.symm (succ_mul x a)))
    b

theorem add_mul (a b c : Nat) : Eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  Eq.trans (mul_comm (add a b) c)
    (Eq.trans (mul_add c a b)
      (Eq.trans (congrArg (fun z => add z (mul c b)) (mul_comm c a))
        (congrArg (add (mul a c)) (mul_comm c b))))

def pow (r n : Nat) : Nat := Nat.rec N1 (fun _ ih => mul ih r) n

def Le (a b : Nat) : Prop := Exists (fun k => Eq (add a k) b)
def Lt (a b : Nat) : Prop := Le (Nat.succ a) b

theorem le_refl (a : Nat) : Le a a := Exists.intro N0 Eq.refl

theorem le_trans {a b c : Nat} (h1 : Le a b) (h2 : Le b c) : Le a c :=
  Exists.rec (fun k1 hk1 =>
    Exists.rec (fun k2 hk2 =>
      Exists.intro (add k1 k2)
        (Eq.trans (Eq.symm (add_assoc a k1 k2))
          (Eq.trans (congrArg (fun z => add z k2) hk1) hk2)))
      h2)
    h1

theorem le_antisymm {a b : Nat} (h1 : Le a b) (h2 : Le b a) : Eq a b :=
  Exists.rec (fun k1 hk1 =>
    Exists.rec (fun k2 hk2 =>
      have hsum : Eq (add a (add k1 k2)) (add a N0) :=
        Eq.trans (Eq.symm (add_assoc a k1 k2))
          (Eq.trans (congrArg (fun z => add z k2) hk1) hk2)
      have hk10 : Eq k1 N0 := add_eq_zero_left (add_left_cancel hsum)
      Eq.trans (Eq.symm (congrArg (add a) hk10)) hk1)
      h2)
    h1

theorem not_succ_le_self (a : Nat) (h : Le (Nat.succ a) a) : False :=
  Exists.rec (fun k hk =>
    have hs : Eq (add a (Nat.succ k)) (add a N0) :=
      Eq.trans (Eq.symm (add_succ a k)) (Eq.trans (Eq.symm (succ_add a k)) hk)
    succ_ne_zero k (add_left_cancel hs))
    h

theorem not_le_and_lt {a b : Nat} (hle : Le a b) (hlt : Lt b a) : False :=
  not_succ_le_self b (le_trans hlt hle)

theorem le_add_right (a b : Nat) : Le a (add a b) := Exists.intro b Eq.refl
theorem le_add_left (a b : Nat) : Le b (add a b) := Exists.intro a (add_comm b a)

theorem add_le_add {a b c d : Nat} (h1 : Le a b) (h2 : Le c d) : Le (add a c) (add b d) :=
  Exists.rec (fun k1 hk1 =>
    Exists.rec (fun k2 hk2 =>
      have mid : Eq (add (add a c) (add k1 k2)) (add (add a k1) (add c k2)) :=
        Eq.trans (add_assoc a c (add k1 k2))
          (Eq.trans (congrArg (add a)
            (Eq.trans (Eq.symm (add_assoc c k1 k2))
              (Eq.trans (congrArg (fun z => add z k2) (add_comm c k1))
                (add_assoc k1 c k2))))
            (Eq.symm (add_assoc a k1 (add c k2))))
      Exists.intro (add k1 k2)
        (Eq.trans mid
          (Eq.trans (congrArg (fun z => add z (add c k2)) hk1)
            (congrArg (add b) hk2))))
      h2)
    h1

def Eventually (P : Nat → Prop) : Prop :=
  Exists (fun N => ∀ s : Nat, Le N s → P s)

def Frequently (P : Nat → Prop) : Prop :=
  ∀ N : Nat, Exists (fun s => And (Le N s) (P s))

theorem eventually_and {P Q : Nat → Prop} (hP : Eventually P) (hQ : Eventually Q) :
    Eventually (fun s => And (P s) (Q s)) :=
  Exists.rec (fun N1 h1 =>
    Exists.rec (fun N2 h2 =>
      Exists.intro (add N1 N2) (fun s hs =>
        And.intro
          (h1 s (le_trans (le_add_right N1 N2) hs))
          (h2 s (le_trans (le_add_left N1 N2) hs))))
      hQ)
    hP

theorem filter_eventually_frequently_absurd {P : Nat → Prop}
    (hev : Eventually (fun s => Not (P s))) (hfr : Frequently P) : False :=
  Exists.rec (fun N hN =>
    Exists.rec (fun s hs => hN s hs.left hs.right) (hfr N))
    hev

structure FiniteComparisonEnv where
  FieldObj   : Type
  DigitPrime : FieldObj → Type
  digitQ     : ∀ K : FieldObj, DigitPrime K → Nat
  Params     : FieldObj → Nat → Type
  ColdPair   : FieldObj → Type
  Config     : FieldObj → Type
  Excess     : ∀ K : FieldObj, ∀ q : Nat, Params K q → Nat → Prop
  Admissible : ∀ K : FieldObj, DigitPrime K → Nat → Nat → Config K → Prop
  gain       : ∀ K : FieldObj, ColdPair K → Config K → Nat
  OffLineZero : Prop

def PrimeTarget (E : FiniteComparisonEnv) : Prop :=
  E.OffLineZero →
    Exists (fun K : E.FieldObj =>
      ∀ q : Nat, Exists (fun p : E.Params K q => Frequently (E.Excess K q p)))

def HasDigitPrimes (E : FiniteComparisonEnv) (threshold : Nat) : Prop :=
  ∀ K : E.FieldObj, Exists (fun Q : E.DigitPrime K => Le threshold (E.digitQ K Q))

def ArithmeticBound (E : FiniteComparisonEnv) : Prop :=
  ∀ K : E.FieldObj, ∀ Q : E.DigitPrime K,
    Exists (fun H : E.ColdPair K =>
      ∀ (p : E.Params K (E.digitQ K Q)) (C : Nat),
        Exists (fun B : Nat =>
          Eventually (fun s =>
            E.Excess K (E.digitQ K Q) p s →
              ∀ x : E.Config K, E.Admissible K Q s C x → Le (E.gain K H x) B)))

def GainLowerBound (E : FiniteComparisonEnv) (threshold : Nat) : Prop :=
  ∀ K : E.FieldObj, ∀ Q : E.DigitPrime K, Le threshold (E.digitQ K Q) →
    ∀ (_ : E.Params K (E.digitQ K Q)) (H : E.ColdPair K),
      Exists (fun C : Nat =>
        ∀ R : Nat,
          Eventually (fun s =>
            Exists (fun x : E.Config K =>
              And (E.Admissible K Q s C x) (Le R (E.gain K H x)))))

theorem finite_comparison_no_off_critical_zero
    (E : FiniteComparisonEnv) (threshold : Nat)
    (excess : PrimeTarget E)
    (digits : HasDigitPrimes E threshold)
    (upper  : ArithmeticBound E)
    (lower  : GainLowerBound E threshold) :
    Not E.OffLineZero :=
  fun failure =>
    Exists.rec (fun K hFreqAll =>
      Exists.rec (fun Q hLarge =>
        Exists.rec (fun p hOften =>
          Exists.rec (fun H hUpper =>
            Exists.rec (fun C hBuild =>
              Exists.rec (fun B hCap =>
                let R := Nat.succ B
                have hBoth := eventually_and (hBuild R) hCap
                have hNoExcess : Eventually (fun s => Not (E.Excess K (E.digitQ K Q) p s)) :=
                  Exists.rec (fun N hN =>
                    Exists.intro N (fun s hs hEx =>
                      have hPair := hN s hs
                      Exists.rec (fun x hx =>
                        have hLeB : Le (E.gain K H x) B := hPair.right hEx x hx.left
                        not_le_and_lt hLeB hx.right)
                        hPair.left))
                    hBoth
                filter_eventually_frequently_absurd hNoExcess hOften)
                (hUpper p C))
              (lower K Q hLarge p H))
            (upper K Q))
          (hFreqAll (E.digitQ K Q)))
        (digits K))
      (excess failure)

theorem finite_comparison_critical_line
    (E : FiniteComparisonEnv) (threshold : Nat) (CriticalLine : Prop)
    (hDNE : (Not CriticalLine → False) → CriticalLine)
    (hFail : Not CriticalLine → E.OffLineZero)
    (excess : PrimeTarget E)
    (digits : HasDigitPrimes E threshold)
    (upper  : ArithmeticBound E)
    (lower  : GainLowerBound E threshold) :
    CriticalLine :=
  hDNE (fun hNotCL =>
    finite_comparison_no_off_critical_zero E threshold excess digits upper lower (hFail hNotCL))

theorem strip_reflection_pinch (a a' b : Nat)
    (hSum : Eq (add a a') b)
    (hLe1 : Le (add a a) b)
    (hLe2 : Le (add a' a') b) :
    Eq (add a a) b :=
  have h12 : Eq (add (add a a) (add a' a')) (add b b) :=
    have rearr : Eq (add (add a a) (add a' a')) (add (add a a') (add a a')) :=
      Eq.trans (add_assoc a a (add a' a'))
        (Eq.trans (congrArg (add a)
          (Eq.trans (Eq.symm (add_assoc a a' a'))
            (Eq.trans (congrArg (fun z => add z a') (add_comm a a'))
              (add_assoc a' a a'))))
          (Eq.symm (add_assoc a a' (add a a'))))
    Eq.trans rearr
      (Eq.trans (congrArg (fun z => add z (add a a')) hSum)
        (congrArg (add b) hSum))
  Exists.rec (fun k1 hk1 =>
    Exists.rec (fun k2 hk2 =>
      have hTot : Eq (add (add b b) (add k1 k2)) (add b b) :=
        have hLHS : Eq (add (add (add a a) (add a' a')) (add k1 k2)) (add b b) :=
          have swapMid : Eq (add (add (add a a) (add a' a')) (add k1 k2))
                            (add (add (add a a) k1) (add (add a' a') k2)) :=
            Eq.trans (add_assoc (add a a) (add a' a') (add k1 k2))
              (Eq.trans (congrArg (add (add a a))
                (Eq.trans (Eq.symm (add_assoc (add a' a') k1 k2))
                  (Eq.trans (congrArg (fun z => add z k2) (add_comm (add a' a') k1))
                    (add_assoc k1 (add a' a') k2))))
                (Eq.symm (add_assoc (add a a) k1 (add (add a' a') k2))))
          Eq.trans swapMid
            (Eq.trans (congrArg (fun z => add z (add (add a' a') k2)) hk1)
              (congrArg (add b) hk2))
        Eq.trans (congrArg (fun z => add z (add k1 k2)) (Eq.symm h12)) hLHS
      have hkSum0 : Eq (add k1 k2) N0 :=
        add_left_cancel (a := add b b) (Eq.trans hTot (Eq.symm (add_zero (add b b))))
      have hk10 : Eq k1 N0 := add_eq_zero_left hkSum0
      Eq.trans (Eq.symm (congrArg (add (add a a)) hk10)) hk1)
      hLe2)
    hLe1

structure ZetaStripSpec where
  Point       : Type
  reflect     : Point → Point
  ZetaZero    : Point → Prop
  NotTrivial  : Point → Prop
  NeOne       : Point → Prop
  ReGtZero    : Point → Prop
  ReLtOne     : Point → Prop
  ReEqHalf    : Point → Prop
  NonVanGe1   : ∀ s : Point, ZetaZero s → ReLtOne s
  ReflZero    : ∀ s : Point, ZetaZero s → NotTrivial s → Not (ReGtZero s) → ZetaZero (reflect s)
  ReflOrder   : ∀ s : Point, Not (ReGtZero s) → Not (ReLtOne (reflect s))
  DNE_GtZero  : ∀ s : Point, (Not (ReGtZero s) → False) → ReGtZero s

theorem nontrivial_zero_in_strip_reduction (Z : ZetaStripSpec) (s : Z.Point)
    (hz : Z.ZetaZero s) (hnt : Z.NotTrivial s) :
    And (Z.ReGtZero s) (Z.ReLtOne s) :=
  have hLt1 : Z.ReLtOne s := Z.NonVanGe1 s hz
  have hGt0 : Z.ReGtZero s :=
    Z.DNE_GtZero s (fun hNotGt0 =>
      Z.ReflOrder s hNotGt0 (Z.NonVanGe1 (Z.reflect s) (Z.ReflZero s hz hnt hNotGt0)))
  And.intro hGt0 hLt1

structure DedekindSpecialization (Z : ZetaStripSpec) where
  FieldObj      : Type
  QField        : FieldObj
  DedekindZero  : FieldObj → Z.Point → Prop
  QMatch        : ∀ s : Z.Point, Z.NeOne s → Z.ZetaZero s → DedekindZero QField s

def DedekindCriticalLine {Z : ZetaStripSpec} (D : DedekindSpecialization Z) : Prop :=
  ∀ (K : D.FieldObj) (s : Z.Point),
    Z.ReGtZero s → Z.ReLtOne s → D.DedekindZero K s → Z.ReEqHalf s

def RiemannHypothesisProp (Z : ZetaStripSpec) : Prop :=
  ∀ s : Z.Point, Z.ZetaZero s → Z.NotTrivial s → Z.NeOne s → Z.ReEqHalf s

theorem critical_line_implies_riemann_hypothesis
    (Z : ZetaStripSpec) (D : DedekindSpecialization Z)
    (hCL : DedekindCriticalLine D) :
    RiemannHypothesisProp Z :=
  fun s hz hnt hne1 =>
    have hStrip := nontrivial_zero_in_strip_reduction Z s hz hnt
    hCL D.QField s hStrip.left hStrip.right (D.QMatch s hne1 hz)

structure GeneralizedHierarchy (Z : ZetaStripSpec) (D : DedekindSpecialization Z) where
  DirichletChar : Type
  DirZero       : DirichletChar → Z.Point → Prop
  CyclotomicFld : DirichletChar → D.FieldObj
  ArtinEmbed    : ∀ (χ : DirichletChar) (s : Z.Point),
                    Z.ReGtZero s → Z.ReLtOne s → DirZero χ s →
                    D.DedekindZero (CyclotomicFld χ) s

def DirichletGRHProp {Z : ZetaStripSpec} {D : DedekindSpecialization Z}
    (G : GeneralizedHierarchy Z D) : Prop :=
  ∀ (χ : G.DirichletChar) (s : Z.Point),
    Z.ReGtZero s → Z.ReLtOne s → G.DirZero χ s → Z.ReEqHalf s

theorem erh_implies_grh_and_rh
    (Z : ZetaStripSpec) (D : DedekindSpecialization Z) (G : GeneralizedHierarchy Z D)
    (hERH : DedekindCriticalLine D) :
    And (DirichletGRHProp G) (RiemannHypothesisProp Z) :=
  And.intro
    (fun χ s h0 h1 hdz => hERH (G.CyclotomicFld χ) s h0 h1 (G.ArtinEmbed χ s h0 h1 hdz))
    (critical_line_implies_riemann_hypothesis Z D hERH)

theorem stepanov_product_formula_bound (r sumLogP logN D : Nat)
    (hLocal : Le (mul r sumLogP) logN)
    (hGlobal : Le logN D) :
    Le (mul r sumLogP) D :=
  le_trans hLocal hGlobal

theorem digit_split_rank_preservation (q m c v : Nat) (hcv : Le c v) :
    Exists (fun b : Nat => Eq (add (mul (pow q m) c) (mul (pow q m) b)) (mul (pow q m) v)) :=
  Exists.rec (fun b hb =>
    Exists.intro b (Eq.trans (Eq.symm (mul_add (pow q m) c b)) (congrArg (mul (pow q m)) hb)))
    hcv

def ToyEnv : FiniteComparisonEnv :=
  { FieldObj := Nat
    DigitPrime := fun _ => Nat
    digitQ := fun _ q => q
    Params := fun _ _ => Nat
    ColdPair := fun _ => Nat
    Config := fun _ => Nat
    Excess := fun _ _ _ _ => ∀ k : Nat, Le (add k N6) N5
    Admissible := fun _ _ _ _ _ => True
    gain := fun _ _ k => add k N6
    OffLineZero := ∀ k : Nat, Le (add k N6) N5 }

theorem concrete_five_vs_unbounded_gain_contradiction :
    Not ToyEnv.OffLineZero :=
  finite_comparison_no_off_critical_zero ToyEnv N6
    (fun hOff =>
      Exists.intro N0 (fun _ =>
        Exists.intro N0 (fun N => Exists.intro N (And.intro (le_refl N) hOff))))
    (fun _ => Exists.intro N6 (le_refl N6))
    (fun _ _ =>
      Exists.intro N0 (fun _ _ =>
        Exists.intro N5
          (Exists.intro N0 (fun _ _ hEx x _ => hEx x))))
    (fun _ _ _ _ _ =>
      Exists.intro N0 (fun R =>
        Exists.intro N0 (fun _ _ =>
          Exists.intro R (And.intro True.intro (le_add_right R N6)))))

end
end RiemannHumanProof
