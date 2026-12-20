import NNVComplexity.ReLUNNV

/-!
# Reduction II: `0-1 ILP ≤_p ReLU-NNV`

Mechanizes Theorem 3 of the paper: every `0-1` integer linear program
`A x ≤ b, x ∈ {0, 1}^n` with `m` constraints reduces in polynomial time to a
1-hidden-layer ReLU-NNV instance with `2n` hidden neurons and `m + 1` outputs
(`y_0 = ∑ tent(x_i) ≤ 0` and `y_r = (A x)_r - b_r ≤ 0` for each row `r`).
-/

namespace NNVComplexity

/-! ### 0-1 ILP Syntax and Semantics -/

/-- A `0-1` ILP instance with `n` binary variables and `m` linear inequalities `A x ≤ b`. -/
structure ILPInstance (n m : Nat) where
  A : Fin m → Fin n → Rat
  b : Fin m → Rat

/-- `inst` is feasible iff some binary vector `x ∈ {0, 1}^n` satisfies `A x ≤ b`. -/
def FeasibleILP {n m : Nat} (inst : ILPInstance n m) : Prop :=
  ∃ x : Fin n → Rat,
    (∀ i, x i = 0 ∨ x i = 1) ∧
    ∀ r : Fin m, finSum (fun i => inst.A r i * x i) ≤ inst.b r

/-! ### Reduction Construction -/

def ilpW2 {n m : Nat} (inst : ILPInstance n m) (o : Fin (m + 1)) : Fin (2 * n) → Rat :=
  if h : o.val = 0 then
    tentOutW n
  else
    linearOutW (inst.A ⟨o.val - 1, by omega⟩)

def ilpB2 {n m : Nat} (inst : ILPInstance n m) (o : Fin (m + 1)) : Rat :=
  if h : o.val = 0 then
    0
  else
    -(inst.b ⟨o.val - 1, by omega⟩)

/-- Polynomial-time reduction from `0-1 ILP` to 1-hidden-layer `ReLU-NNV`. -/
def reduceILP {n m : Nat} (inst : ILPInstance n m) : NNVInstance where
  n := n
  h := 2 * n
  m := m + 1
  net := ⟨tentW1 n, tentB1 n, ilpW2 inst, ilpB2 inst⟩

/-! ### Main Correctness and Size Theorems -/

/-- Theorem 3 (Correctness): `inst` is `0-1 ILP` feasible iff `reduceILP inst` is `ReLU-NNV` feasible. -/
theorem reduceILP_correct {n m : Nat} (inst : ILPInstance n m) :
    FeasibleILP inst ↔ Feasible (reduceILP inst) := by
  dsimp only [Feasible, reduceILP]
  constructor
  · rintro ⟨x, hbin, hrows⟩
    have hbox : InUnitBox x := by
      intro i; rcases hbin i with h0 | h1 <;> grind
    refine ⟨x, hbox, ?_⟩
    intro o
    by_cases h0 : o.val = 0
    · have hw : ilpW2 inst o = tentOutW n := by simp [ilpW2, h0]
      have hb : ilpB2 inst o = 0 := by simp [ilpB2, h0]
      rw [tentOut_eval (ilpW2 inst) (ilpB2 inst) o hw hb x]
      exact (tentSum_le_zero_iff hbox).mpr hbin
    · let r : Fin m := ⟨o.val - 1, by omega⟩
      have hw : ilpW2 inst o = linearOutW (inst.A r) := by simp [ilpW2, h0, r]
      have hb : ilpB2 inst o = -(inst.b r) := by simp [ilpB2, h0, r]
      rw [linearOut_eval (ilpW2 inst) (ilpB2 inst) o (inst.A r) hw x hbox, hb]
      have hr := hrows r
      grind
  · rintro ⟨x, hbox, hout⟩
    have htent_le : finSum (fun i => tent (x i)) ≤ 0 := by
      let o0 : Fin (m + 1) := ⟨0, by omega⟩
      have hw : ilpW2 inst o0 = tentOutW n := by simp [ilpW2, o0]
      have hb : ilpB2 inst o0 = 0 := by simp [ilpB2, o0]
      have ho0 := hout o0
      rw [tentOut_eval (ilpW2 inst) (ilpB2 inst) o0 hw hb x] at ho0
      exact ho0
    have hbin : ∀ i, x i = 0 ∨ x i = 1 := (tentSum_le_zero_iff hbox).mp htent_le
    refine ⟨x, hbin, ?_⟩
    intro r
    let or : Fin (m + 1) := ⟨r.val + 1, by omega⟩
    have hne : or.val ≠ 0 := by simp [or]
    have hidx : (⟨or.val - 1, by omega⟩ : Fin m) = r := Fin.ext (by simp [or])
    have hw : ilpW2 inst or = linearOutW (inst.A r) := by simp [ilpW2, hne, hidx]
    have hb : ilpB2 inst or = -(inst.b r) := by simp [ilpB2, hne, hidx]
    have hor := hout or
    rw [linearOut_eval (ilpW2 inst) (ilpB2 inst) or (inst.A r) hw x hbox, hb] at hor
    grind

/-- Polynomial size bound for `reduceILP`: `2n` hidden ReLUs and `m + 1` outputs. -/
theorem reduceILP_size {n m : Nat} (inst : ILPInstance n m) :
    (reduceILP inst).h = 2 * n ∧ (reduceILP inst).m = m + 1 :=
  ⟨rfl, rfl⟩

/-! ### Concrete Check: Example 2 from the Paper -/

/-- `2 x1 + 2 x2 - x3 ≤ 2` and `-x1 - x2 - x3 ≤ -2` on 3 binary variables. -/
def ex2ILP : ILPInstance 3 2 where
  A := fun r i =>
    match r.val, i.val with
    | 0, 0 => 2
    | 0, 1 => 2
    | 0, _ => -1
    | _, _ => -1
  b := fun r =>
    match r.val with
    | 0 => 2
    | _ => -2

theorem ex2_feasible : Feasible (reduceILP ex2ILP) := by
  rw [← reduceILP_correct]
  refine ⟨fun i => match i.val with | 0 => 1 | 1 => 0 | _ => 1, ?_, ?_⟩
  · intro ⟨i, hi⟩; match i with | 0 => simp | 1 => simp | 2 => simp
  · intro ⟨r, hr⟩; match r with
    | 0 => simp [ex2ILP, finSum]; grind
    | 1 => simp [ex2ILP, finSum]; grind

end NNVComplexity
