/-
  Core definitions for 1-hidden-layer feedforward ReLU networks over `Rat`,
  the ReLU-NNV decision problem, the 1-ReLU tent discretization gadget (Lemma 1),
  and the single-output collapse (Corollary 1).
-/

namespace NNVComplexity

/-- Element-wise ReLU activation over rationals: `max 0 x`. -/
def relu (x : Rat) : Rat :=
  if 0 ≤ x then x else 0

theorem relu_nonneg (x : Rat) : 0 ≤ relu x := by
  unfold relu
  split <;> grind

theorem relu_of_nonneg {x : Rat} (h : 0 ≤ x) : relu x = x := by
  simp [relu, h]

theorem relu_of_nonpos {x : Rat} (h : x ≤ 0) : relu x = 0 := by
  unfold relu
  split <;> grind

theorem relu_eq_zero_iff (x : Rat) : relu x = 0 ↔ x ≤ 0 := by
  unfold relu
  split <;> grind

/-- Finite sum over `Fin n` in `Rat`. -/
def finSum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_nonneg {n : Nat} (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    grind

theorem finSum_eq_zero_of_all_zero {n : Nat} (f : Fin n → Rat) (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => h i.castSucc), h (Fin.last n)]
    grind

theorem finSum_nonneg_le_zero_iff {n : Nat} (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) :
    finSum f ≤ 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro hle
    induction n with
    | zero => intro i; exact i.elim0
    | succ n ih =>
      simp only [finSum] at hle
      have h1 : 0 ≤ finSum (fun i : Fin n => f i.castSucc) :=
        finSum_nonneg _ (fun i => h i.castSucc)
      have h2 : 0 ≤ f (Fin.last n) := h (Fin.last n)
      have hsum0 : finSum (fun i : Fin n => f i.castSucc) ≤ 0 := by grind
      have hlast0 : f (Fin.last n) = 0 := by grind
      have hprev := ih (fun i => f i.castSucc) (fun i => h i.castSucc) hsum0
      intro i
      refine Fin.lastCases hlast0 (fun j => hprev j) i
  · intro hall
    rw [finSum_eq_zero_of_all_zero f hall]
    grind

theorem finSum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]; grind
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem finSum_two_mul {n : Nat} (f : Fin (2 * n) → Rat) :
    finSum f = finSum (fun i : Fin n => f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    have hsplit :
        ∀ (k : Nat) (g : Fin (k + 2) → Rat),
          finSum g = finSum (fun i : Fin k => g ⟨i.val, by omega⟩) +
            (g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩) := by
      intro k g
      simp only [finSum]
      have h1 : (fun i : Fin k => g i.castSucc.castSucc) = (fun i : Fin k => g ⟨i.val, by omega⟩) := rfl
      have h2 : (Fin.last k).castSucc = (⟨k, by omega⟩ : Fin (k + 2)) := rfl
      have h3 : Fin.last (k + 1) = (⟨k + 1, by omega⟩ : Fin (k + 2)) := rfl
      rw [h1, h2, h3]
      grind
    have eq1 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [show finSum f = finSum (fun i : Fin (2 * n + 2) => f ⟨i.val, by omega⟩) from by
      cases eq1; rfl]
    rw [hsplit (2 * n) (fun i : Fin (2 * n + 2) => f ⟨i.val, by omega⟩)]
    rw [ih (fun i : Fin (2 * n) => f ⟨i.val, by omega⟩)]
    simp only [finSum]
    congr 1

/--
A 1-hidden-layer feedforward ReLU network `N : (Fin n → Rat) → (Fin m → Rat)`
with `h` hidden ReLU neurons, rational weights `w1, w2`, and rational biases `b1, b2`.
-/
structure FNN1 (n h m : Nat) where
  w1 : Fin h → Fin n → Rat
  b1 : Fin h → Rat
  w2 : Fin m → Fin h → Rat
  b2 : Fin m → Rat

/-- Hidden-layer post-activation output of `FNN1`. -/
def FNN1.hidden {n h m : Nat} (net : FNN1 n h m) (x : Fin n → Rat) (j : Fin h) : Rat :=
  relu (finSum (fun i => net.w1 j i * x i) + net.b1 j)

/-- Output-layer evaluation `N(x)` of `FNN1`. -/
def FNN1.eval {n h m : Nat} (net : FNN1 n h m) (x : Fin n → Rat) (o : Fin m) : Rat :=
  finSum (fun j => net.w2 o j * net.hidden x j) + net.b2 o

/--
An instance of `ReLU-NNV` with unit-box input precondition `x ∈ [0, 1]^n`
and upper-bound output target `∀ o, N(x)_o ≤ 0`.
(Any linear lower bound `y ≥ c` is equivalently `c - y ≤ 0` via output weights/bias.)
-/
structure NNVInstance where
  n : Nat
  h : Nat
  m : Nat
  net : FNN1 n h m

/-- Unit-box precondition `0 ≤ x_i ≤ 1`. -/
def InUnitBox {n : Nat} (x : Fin n → Rat) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ 1

/-- Feasibility (counterexample existence) for `NNVInstance`. -/
def Feasible (inst : NNVInstance) : Prop :=
  ∃ x : Fin inst.n → Rat, InUnitBox x ∧ ∀ o : Fin inst.m, inst.net.eval x o ≤ 0

/-! ### The 1-ReLU Tent Discretization Gadget (Lemma 1) -/

/-- The tent penalty `g(x) = relu(x) - 2 * relu(x - 1/2)`. -/
def tent (x : Rat) : Rat :=
  relu x - 2 * relu (x - 1 / 2)

/-- Lemma 1 (1a): `g(x) ≥ 0` on `[0, 1]`. -/
theorem tent_nonneg {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ tent x := by
  have _ := h0; have _ := h1
  unfold tent relu
  split <;> split <;> grind

/-- Lemma 1 (1b): on `[0, 1]`, `g(x) = 0 ↔ x = 0 ∨ x = 1`. -/
theorem tent_eq_zero_iff {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    tent x = 0 ↔ x = 0 ∨ x = 1 := by
  have _ := h0; have _ := h1
  unfold tent relu
  split <;> split <;> grind

/-- Lemma 1 (2): `∑ g(x_i) ≤ 0 ↔ ∀ i, x_i = 0 ∨ x_i = 1` on `[0, 1]^n`. -/
theorem tentSum_le_zero_iff {n : Nat} {x : Fin n → Rat} (hbox : InUnitBox x) :
    finSum (fun i => tent (x i)) ≤ 0 ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  have hnn : ∀ i, 0 ≤ tent (x i) := fun i => tent_nonneg (hbox i).1 (hbox i).2
  rw [finSum_nonneg_le_zero_iff (fun i => tent (x i)) hnn]
  constructor
  · intro h i
    exact (tent_eq_zero_iff (hbox i).1 (hbox i).2).mp (h i)
  · intro h i
    exact (tent_eq_zero_iff (hbox i).1 (hbox i).2).mpr (h i)

/-! ### Shared 1-Hidden-Layer Tent Hidden Layer (`2n` ReLUs) -/

/-- First-layer weight matrix for the `2n` tent neurons `h_i^+ = relu(x_i)` and `h_i^- = relu(x_i - 1/2)`. -/
def tentW1 (n : Nat) (j : Fin (2 * n)) (i : Fin n) : Rat :=
  if j.val / 2 = i.val then 1 else 0

/-- First-layer bias vector: `0` on even indices `2i` (`h_i^+`), `-1/2` on odd indices `2i+1` (`h_i^-`). -/
def tentB1 (n : Nat) (j : Fin (2 * n)) : Rat :=
  if j.val % 2 = 0 then 0 else -(1 / 2)

/-- Output-layer weights for the discretization output `y_0 = ∑ (h_i^+ - 2 h_i^-)`. -/
def tentOutW (n : Nat) (j : Fin (2 * n)) : Rat :=
  if j.val % 2 = 0 then 1 else -2

theorem finSum_indicator {n : Nat} (k : Fin n) (x : Fin n → Rat) :
    finSum (fun i : Fin n => (if k.val = i.val then (1 : Rat) else 0) * x i) = x k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ k
    · simp only [Fin.val_last, Fin.val_castSucc]
      have hzero : finSum (fun i : Fin n => (if n = i.val then (1 : Rat) else 0) * x i.castSucc) = 0 := by
        apply finSum_eq_zero_of_all_zero
        intro i
        have hne : n ≠ i.val := by omega
        simp [hne]
      rw [hzero]
      grind
    · intro j
      simp only [Fin.val_last, Fin.val_castSucc]
      have hlast : (if j.val = n then (1 : Rat) else 0) * x (Fin.last n) = 0 := by
        have hne : j.val ≠ n := by omega
        simp [hne]
      rw [hlast]
      have hrec := ih j (fun i => x i.castSucc)
      grind

theorem finSum_single {n : Nat} (k : Fin n) (c : Rat) (x : Fin n → Rat) :
    finSum (fun i : Fin n => (if k = i then c else 0) * x i) = c * x k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ k
    · have hzero : finSum (fun i : Fin n => (if Fin.last n = i.castSucc then c else 0) * x i.castSucc) = 0 := by
        apply finSum_eq_zero_of_all_zero
        intro i
        have hne : Fin.last n ≠ i.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      rw [hzero]
      grind
    · intro j
      have hlast : (if j.castSucc = Fin.last n then c else 0) * x (Fin.last n) = 0 := by
        have hne : j.castSucc ≠ Fin.last n := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      rw [hlast]
      have hrec := ih j (fun i => x i.castSucc)
      have heq : (fun i : Fin n => (if j.castSucc = i.castSucc then c else 0) * x i.castSucc) =
                 (fun i : Fin n => (if j = i then c else 0) * x i.castSucc) := by
        funext i
        by_cases h : j = i
        · subst h; simp
        · have hne : j.castSucc ≠ i.castSucc := fun he =>
            h (Fin.ext (by have := congrArg Fin.val he; simpa using this))
          simp [h, hne]
      rw [heq, hrec]
      grind

theorem tentHidden_even {n m : Nat} (w2 : Fin m → Fin (2 * n) → Rat) (b2 : Fin m → Rat)
    (x : Fin n → Rat) (i : Fin n) :
    let net : FNN1 n (2 * n) m := ⟨tentW1 n, tentB1 n, w2, b2⟩
    net.hidden x ⟨2 * i.val, by omega⟩ = relu (x i) := by
  dsimp only [FNN1.hidden, tentW1, tentB1]
  have hdiv : (2 * i.val) / 2 = i.val := by omega
  have hmod : (2 * i.val) % 2 = 0 := by omega
  simp only [hdiv, hmod, ↓reduceIte, Rat.add_zero]
  rw [finSum_indicator i x]

theorem tentHidden_odd {n m : Nat} (w2 : Fin m → Fin (2 * n) → Rat) (b2 : Fin m → Rat)
    (x : Fin n → Rat) (i : Fin n) :
    let net : FNN1 n (2 * n) m := ⟨tentW1 n, tentB1 n, w2, b2⟩
    net.hidden x ⟨2 * i.val + 1, by omega⟩ = relu (x i - 1 / 2) := by
  dsimp only [FNN1.hidden, tentW1, tentB1]
  have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
  have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
  simp only [hdiv, hmod, ↓reduceIte]
  rw [finSum_indicator i x]
  grind

/-- Evaluating the discretization output `y_0` computes `∑ tent(x_i)` exactly. -/
theorem tentOut_eval {n m : Nat} (w2 : Fin m → Fin (2 * n) → Rat) (b2 : Fin m → Rat)
    (o : Fin m) (hw : w2 o = tentOutW n) (hb : b2 o = 0) (x : Fin n → Rat) :
    let net : FNN1 n (2 * n) m := ⟨tentW1 n, tentB1 n, w2, b2⟩
    net.eval x o = finSum (fun i => tent (x i)) := by
  dsimp only [FNN1.eval]
  rw [hw, hb, Rat.add_zero, finSum_two_mul]
  apply finSum_congr
  intro i
  have he := tentHidden_even w2 b2 x i
  have ho := tentHidden_odd w2 b2 x i
  dsimp only [tentOutW, tent] at *
  have hm0 : (2 * i.val) % 2 = 0 := by omega
  have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
  simp only [hm0, hm1, ↓reduceIte]
  rw [he, ho]
  grind

/-- Evaluating a linear output reading only `h_i^+` (weight `coeff i` on even `2i`, `0` on odd `2i+1`). -/
def linearOutW {n : Nat} (coeff : Fin n → Rat) (j : Fin (2 * n)) : Rat :=
  if h : j.val % 2 = 0 then coeff ⟨j.val / 2, by omega⟩ else 0

theorem linearOut_eval {n m : Nat} (w2 : Fin m → Fin (2 * n) → Rat) (b2 : Fin m → Rat)
    (o : Fin m) (coeff : Fin n → Rat) (hw : w2 o = linearOutW coeff)
    (x : Fin n → Rat) (hbox : InUnitBox x) :
    let net : FNN1 n (2 * n) m := ⟨tentW1 n, tentB1 n, w2, b2⟩
    net.eval x o = finSum (fun i => coeff i * x i) + b2 o := by
  dsimp only [FNN1.eval]
  rw [hw, finSum_two_mul]
  congr 1
  apply finSum_congr
  intro i
  have he := tentHidden_even w2 b2 x i
  dsimp only [linearOutW] at *
  have hm0 : (2 * i.val) % 2 = 0 := by omega
  have hm1 : ¬ ((2 * i.val + 1) % 2 = 0) := by omega
  simp only [hm0, hm1, ↓reduceDIte]
  have hdiv : (⟨(2 * i.val) / 2, by omega⟩ : Fin n) = i := by
    apply Fin.ext; dsimp; omega
  rw [hdiv, he, relu_of_nonneg (hbox i).1]
  grind

/-! ### Single-Output Collapse (Corollary 1) -/

/-- Corollary 1: `y_0 + ∑ relu(y_r) ≤ 0 ↔ y_0 = 0 ∧ ∀ r, y_r ≤ 0` whenever `y_0 ≥ 0`. -/
theorem single_output_collapse {m : Nat} (y0 : Rat) (hy0 : 0 ≤ y0) (y : Fin m → Rat) :
    y0 + finSum (fun r => relu (y r)) ≤ 0 ↔ y0 = 0 ∧ ∀ r, y r ≤ 0 := by
  have hnn : 0 ≤ finSum (fun r => relu (y r)) :=
    finSum_nonneg _ (fun r => relu_nonneg (y r))
  constructor
  · intro hle
    have hy0_eq : y0 = 0 := by grind
    have hsum_le : finSum (fun r => relu (y r)) ≤ 0 := by grind
    have hall := (finSum_nonneg_le_zero_iff (fun r => relu (y r)) (fun r => relu_nonneg (y r))).mp hsum_le
    exact ⟨hy0_eq, fun r => (relu_eq_zero_iff (y r)).mp (hall r)⟩
  · rintro ⟨hy0_eq, hall⟩
    have hzeros : ∀ r, relu (y r) = 0 := fun r => (relu_eq_zero_iff (y r)).mpr (hall r)
    rw [hy0_eq, finSum_eq_zero_of_all_zero _ hzeros]
    grind

end NNVComplexity
