import NNVComplexity.ReLUNNV

/-!
# Reduction I: `3-SAT ≤_p ReLU-NNV`

Mechanizes Theorem 2 of the paper: every 3-CNF formula `Φ` over `n` variables and
`k` clauses reduces in polynomial time to a 1-hidden-layer ReLU-NNV instance with
`2n` hidden neurons and `k + 1` outputs (`y_0 = ∑ tent(x_i) ≤ 0` and
`y_j = 1 - (l̂_{j,1} + l̂_{j,2} + l̂_{j,3}) ≤ 0` for each clause `j`).
-/

namespace NNVComplexity

/-! ### 3-SAT Syntax and Semantics -/

/-- A Boolean literal over `n` variables (`pos = true` for `x_i`, `pos = false` for `¬x_i`). -/
structure Literal (n : Nat) where
  var : Fin n
  pos : Bool
  deriving DecidableEq, Repr

/-- A 3-SAT clause with three literals. -/
structure Clause3 (n : Nat) where
  l1 : Literal n
  l2 : Literal n
  l3 : Literal n
  deriving DecidableEq, Repr

/-- A 3-CNF formula with `n` variables and `k` clauses. -/
abbrev Formula3SAT (n k : Nat) := Fin k → Clause3 n

/-- A Boolean truth assignment to `n` variables. -/
abbrev Assignment (n : Nat) := Fin n → Bool

def evalLit {n : Nat} (a : Assignment n) (l : Literal n) : Bool :=
  if l.pos then a l.var else !(a l.var)

def evalClause {n : Nat} (a : Assignment n) (c : Clause3 n) : Bool :=
  evalLit a c.l1 || evalLit a c.l2 || evalLit a c.l3

/-- A 3-CNF formula is satisfiable iff some Boolean assignment satisfies every clause. -/
def Satisfiable3SAT {n k : Nat} (Φ : Formula3SAT n k) : Prop :=
  ∃ a : Assignment n, ∀ j : Fin k, evalClause a (Φ j) = true

/-! ### Arithmetization of Literals and Clauses -/

/-- Arithmetic encoding `l̂(x)`: `x_i` if positive, `1 - x_i` if negative. -/
def litVal {n : Nat} (l : Literal n) (x : Fin n → Rat) : Rat :=
  if l.pos then x l.var else 1 - x l.var

/-- Linear coefficient of variable `i` in `-l̂(x)`. -/
def litCoeff {n : Nat} (l : Literal n) (i : Fin n) : Rat :=
  if l.var = i then (if l.pos then -1 else 1) else 0

/-- Constant term of `-l̂(x)`. -/
def litBias {n : Nat} (l : Literal n) : Rat :=
  if l.pos then 0 else -1

/-- Linear coefficient of variable `i` in `1 - (l̂_1 + l̂_2 + l̂_3)`.
Summing over the three literals handles repeated variables in a clause automatically. -/
def clauseCoeff {n : Nat} (c : Clause3 n) (i : Fin n) : Rat :=
  litCoeff c.l1 i + litCoeff c.l2 i + litCoeff c.l3 i

/-- Constant term of `1 - (l̂_1 + l̂_2 + l̂_3)`. -/
def clauseBias {n : Nat} (c : Clause3 n) : Rat :=
  1 + litBias c.l1 + litBias c.l2 + litBias c.l3

theorem litLinear_eval {n : Nat} (l : Literal n) (x : Fin n → Rat) :
    finSum (fun i => litCoeff l i * x i) + litBias l = -(litVal l x) := by
  unfold litCoeff litBias litVal
  rw [finSum_single l.var (if l.pos then -1 else 1) x]
  cases l.pos <;> simp <;> grind

theorem clauseLinear_eval {n : Nat} (c : Clause3 n) (x : Fin n → Rat) :
    finSum (fun i => clauseCoeff c i * x i) + clauseBias c =
      1 - (litVal c.l1 x + litVal c.l2 x + litVal c.l3 x) := by
  unfold clauseCoeff clauseBias
  have hdist :
      (fun i => (litCoeff c.l1 i + litCoeff c.l2 i + litCoeff c.l3 i) * x i) =
      (fun i => (litCoeff c.l1 i * x i + litCoeff c.l2 i * x i) + litCoeff c.l3 i * x i) := by
    funext i; grind
  rw [hdist, finSum_add, finSum_add]
  have h1 := litLinear_eval c.l1 x
  have h2 := litLinear_eval c.l2 x
  have h3 := litLinear_eval c.l3 x
  grind

/-! ### Reduction Construction -/

/-- Output-layer weight matrix for `reduce3SAT`:
output `0` is the tent penalty `G(x)`, output `j + 1` is `1 - (l̂_{j,1} + l̂_{j,2} + l̂_{j,3})`. -/
def satW2 {n k : Nat} (Φ : Formula3SAT n k) (o : Fin (k + 1)) : Fin (2 * n) → Rat :=
  if h : o.val = 0 then
    tentOutW n
  else
    linearOutW (clauseCoeff (Φ ⟨o.val - 1, by omega⟩))

def satB2 {n k : Nat} (Φ : Formula3SAT n k) (o : Fin (k + 1)) : Rat :=
  if h : o.val = 0 then
    0
  else
    clauseBias (Φ ⟨o.val - 1, by omega⟩)

/-- Polynomial-time reduction from `3-SAT` to 1-hidden-layer `ReLU-NNV`. -/
def reduce3SAT {n k : Nat} (Φ : Formula3SAT n k) : NNVInstance where
  n := n
  h := 2 * n
  m := k + 1
  net := ⟨tentW1 n, tentB1 n, satW2 Φ, satB2 Φ⟩

/-! ### Helper Lemmas for Binary-Boolean Correspondence -/

def boolToRat (b : Bool) : Rat := if b then 1 else 0

theorem litVal_boolToRat {n : Nat} (a : Assignment n) (l : Literal n) :
    litVal l (fun i => boolToRat (a i)) = boolToRat (evalLit a l) := by
  unfold litVal evalLit boolToRat
  cases hpos : l.pos <;> cases ha : a l.var <;> simp <;> grind

theorem litVal_of_binary {n : Nat} (x : Fin n → Rat) (hbin : ∀ i, x i = 0 ∨ x i = 1)
    (l : Literal n) :
    litVal l x = boolToRat (evalLit (fun i => decide (x i = 1)) l) := by
  unfold litVal evalLit boolToRat
  rcases hbin l.var with h0 | h1
  · cases l.pos <;> simp [h0] <;> grind
  · cases l.pos <;> simp [h1] <;> grind

/-! ### Main Correctness and Size Theorems -/

/-- Theorem 2 (Correctness): `Φ` is satisfiable iff `reduce3SAT Φ` is ReLU-NNV feasible. -/
theorem reduce3SAT_correct {n k : Nat} (Φ : Formula3SAT n k) :
    Satisfiable3SAT Φ ↔ Feasible (reduce3SAT Φ) := by
  dsimp only [Feasible, reduce3SAT]
  constructor
  · rintro ⟨a, hsat⟩
    let x : Fin n → Rat := fun i => boolToRat (a i)
    have hbox : InUnitBox x := by
      intro i; dsimp [x, boolToRat]; cases a i <;> grind
    refine ⟨x, hbox, ?_⟩
    intro o
    by_cases h0 : o.val = 0
    · have hw : satW2 Φ o = tentOutW n := by simp [satW2, h0]
      have hb : satB2 Φ o = 0 := by simp [satB2, h0]
      rw [tentOut_eval (satW2 Φ) (satB2 Φ) o hw hb x]
      apply (tentSum_le_zero_iff hbox).mpr
      intro i; dsimp [x, boolToRat]; cases a i <;> simp
    · let j : Fin k := ⟨o.val - 1, by omega⟩
      have hw : satW2 Φ o = linearOutW (clauseCoeff (Φ j)) := by simp [satW2, h0, j]
      have hb : satB2 Φ o = clauseBias (Φ j) := by simp [satB2, h0, j]
      rw [linearOut_eval (satW2 Φ) (satB2 Φ) o (clauseCoeff (Φ j)) hw x hbox, hb]
      rw [clauseLinear_eval (Φ j) x]
      rw [litVal_boolToRat a (Φ j).l1, litVal_boolToRat a (Φ j).l2, litVal_boolToRat a (Φ j).l3]
      have hcj := hsat j
      unfold evalClause at hcj
      unfold boolToRat
      cases h1 : evalLit a (Φ j).l1 <;> cases h2 : evalLit a (Φ j).l2 <;>
        cases h3 : evalLit a (Φ j).l3 <;> simp_all <;> grind
  · rintro ⟨x, hbox, hout⟩
    have htent_le : finSum (fun i => tent (x i)) ≤ 0 := by
      let o0 : Fin (k + 1) := ⟨0, by omega⟩
      have hw : satW2 Φ o0 = tentOutW n := by simp [satW2, o0]
      have hb : satB2 Φ o0 = 0 := by simp [satB2, o0]
      have ho0 := hout o0
      rw [tentOut_eval (satW2 Φ) (satB2 Φ) o0 hw hb x] at ho0
      exact ho0
    have hbin : ∀ i, x i = 0 ∨ x i = 1 := (tentSum_le_zero_iff hbox).mp htent_le
    let a : Assignment n := fun i => decide (x i = 1)
    refine ⟨a, ?_⟩
    intro j
    let oj : Fin (k + 1) := ⟨j.val + 1, by omega⟩
    have hne : oj.val ≠ 0 := by simp [oj]
    have hidx : (⟨oj.val - 1, by omega⟩ : Fin k) = j := Fin.ext (by simp [oj])
    have hw : satW2 Φ oj = linearOutW (clauseCoeff (Φ j)) := by
      simp [satW2, hne, hidx]
    have hb : satB2 Φ oj = clauseBias (Φ j) := by
      simp [satB2, hne, hidx]
    have hoj := hout oj
    rw [linearOut_eval (satW2 Φ) (satB2 Φ) oj (clauseCoeff (Φ j)) hw x hbox, hb] at hoj
    rw [clauseLinear_eval (Φ j) x] at hoj
    rw [litVal_of_binary x hbin (Φ j).l1,
        litVal_of_binary x hbin (Φ j).l2,
        litVal_of_binary x hbin (Φ j).l3] at hoj
    unfold evalClause
    unfold boolToRat at hoj
    cases h1 : evalLit a (Φ j).l1 <;> cases h2 : evalLit a (Φ j).l2 <;>
      cases h3 : evalLit a (Φ j).l3 <;> simp_all <;> grind

/-- Polynomial size bound for `reduce3SAT`: `2n` hidden ReLUs and `k + 1` outputs. -/
theorem reduce3SAT_size {n k : Nat} (Φ : Formula3SAT n k) :
    (reduce3SAT Φ).h = 2 * n ∧ (reduce3SAT Φ).m = k + 1 :=
  ⟨rfl, rfl⟩

/-! ### Concrete Check: Example 1 from the Paper -/

/-- `Φ = (x1 ∨ ¬x2 ∨ x3) ∧ (¬x1 ∨ x2 ∨ ¬x3)` on 3 variables and 2 clauses. -/
def ex1Formula : Formula3SAT 3 2 :=
  fun j =>
    match j.val with
    | 0 => ⟨⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩⟩
    | _ => ⟨⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩⟩

theorem ex1_feasible : Feasible (reduce3SAT ex1Formula) := by
  rw [← reduce3SAT_correct]
  refine ⟨fun i => match i.val with | 0 => true | 1 => true | _ => false, ?_⟩
  intro ⟨j, hj⟩
  match j with
  | 0 => simp [ex1Formula, evalClause, evalLit]
  | 1 => simp [ex1Formula, evalClause, evalLit]

end NNVComplexity
