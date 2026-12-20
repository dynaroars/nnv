import NNVComplexity.ReLUNNV

/-!
# Reduction III: `VertexCover ≤_p ReLU-NNV`

Mechanizes Theorem 4 of the paper: every undirected graph `G = (V, E)` with
`|V| = n` vertices and `|E| = m` edges, together with a budget `k : Nat`,
reduces in polynomial time to a 1-hidden-layer ReLU-NNV instance with `2n`
hidden neurons, `m + 2` outputs, and constant-bounded weights:
- `y_0 = ∑ tent(x_v) ≤ 0` (binary vertex indicators),
- `y_1 = ∑ x_v - k ≤ 0` (cover size at most `k`),
- `y_{e+2} = 1 - x_u - x_v ≤ 0` for each edge `e = (u, v)` (every edge covered).
-/

namespace NNVComplexity

/-! ### Undirected Graph and Vertex Cover Semantics -/

/-- An undirected graph with `n` vertices (`Fin n`) and `m` edges. -/
structure Graph (n m : Nat) where
  edges : Fin m → Fin n × Fin n

/-- Number of selected vertices (`S v = true`) in a vertex subset `S : Fin n → Bool`. -/
def finCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S => finCount (fun i : Fin n => S i.castSucc) + (if S (Fin.last n) then 1 else 0)

theorem finCount_eq_finSum {n : Nat} (S : Fin n → Bool) :
    ((finCount S : Nat) : Rat) = finSum (fun v => if S v then (1 : Rat) else 0) := by
  induction n with
  | zero => simp [finCount, finSum]
  | succ n ih =>
    simp only [finCount, finSum]
    rw [← ih (fun i => S i.castSucc)]
    cases S (Fin.last n) <;> simp <;> grind

/-- `S` is a vertex cover of `G` iff every edge has at least one endpoint in `S`. -/
def IsVertexCover {n m : Nat} (G : Graph n m) (S : Fin n → Bool) : Prop :=
  ∀ e : Fin m, S (G.edges e).1 = true ∨ S (G.edges e).2 = true

/-- `G` has a vertex cover of size at most `k`. -/
def HasVertexCover {n m : Nat} (G : Graph n m) (k : Nat) : Prop :=
  ∃ S : Fin n → Bool, IsVertexCover G S ∧ finCount S ≤ k

/-! ### Edge Linearization and Reduction Construction -/

/-- Coefficient of vertex `i` in `1 - x_u - x_v`.
Summing both endpoints handles self-loops (`u = v`) cleanly without extra assumptions. -/
def edgeCoeff {n : Nat} (e : Fin n × Fin n) (i : Fin n) : Rat :=
  (if e.1 = i then (-1 : Rat) else 0) + (if e.2 = i then (-1 : Rat) else 0)

theorem edgeLinear_eval {n : Nat} (e : Fin n × Fin n) (x : Fin n → Rat) :
    finSum (fun i => edgeCoeff e i * x i) + 1 = 1 - x e.1 - x e.2 := by
  unfold edgeCoeff
  have hdist :
      (fun i => ((if e.1 = i then (-1 : Rat) else 0) + (if e.2 = i then (-1 : Rat) else 0)) * x i) =
      (fun i => (if e.1 = i then (-1 : Rat) else 0) * x i + (if e.2 = i then (-1 : Rat) else 0) * x i) := by
    funext i; grind
  rw [hdist, finSum_add, finSum_single e.1 (-1) x, finSum_single e.2 (-1) x]
  grind

def vcW2 {n m : Nat} (G : Graph n m) (o : Fin (m + 2)) : Fin (2 * n) → Rat :=
  if h0 : o.val = 0 then
    tentOutW n
  else if h1 : o.val = 1 then
    linearOutW (fun _ => 1)
  else
    linearOutW (edgeCoeff (G.edges ⟨o.val - 2, by omega⟩))

def vcB2 {m : Nat} (k : Nat) (o : Fin (m + 2)) : Rat :=
  if o.val = 0 then
    0
  else if o.val = 1 then
    -(k : Rat)
  else
    1

/-- Polynomial-time reduction from `VertexCover` to 1-hidden-layer `ReLU-NNV`. -/
def reduceVC {n m : Nat} (G : Graph n m) (k : Nat) : NNVInstance where
  n := n
  h := 2 * n
  m := m + 2
  net := ⟨tentW1 n, tentB1 n, vcW2 G, vcB2 (m := m) k⟩

/-! ### Main Correctness, Size, and Constant-Weight Theorems -/

/-- Theorem 4 (Correctness): `G` has a vertex cover of size `≤ k` iff `reduceVC G k` is feasible. -/
theorem reduceVC_correct {n m : Nat} (G : Graph n m) (k : Nat) :
    HasVertexCover G k ↔ Feasible (reduceVC G k) := by
  dsimp only [Feasible, reduceVC]
  constructor
  · rintro ⟨S, hcov, hsize⟩
    let x : Fin n → Rat := fun v => if S v then 1 else 0
    have hbox : InUnitBox x := by
      intro v; dsimp [x]; cases S v <;> grind
    refine ⟨x, hbox, ?_⟩
    intro o
    by_cases h0 : o.val = 0
    · have hw : vcW2 G o = tentOutW n := by simp [vcW2, h0]
      have hb : vcB2 (m := m) k o = 0 := by simp [vcB2, h0]
      rw [tentOut_eval (vcW2 G) (vcB2 (m := m) k) o hw hb x]
      apply (tentSum_le_zero_iff hbox).mpr
      intro v; dsimp [x]; cases S v <;> simp
    · by_cases h1 : o.val = 1
      · have hw : vcW2 G o = linearOutW (fun _ => 1) := by simp [vcW2, h1]
        have hb : vcB2 (m := m) k o = -(k : Rat) := by simp [vcB2, h1]
        rw [linearOut_eval (vcW2 G) (vcB2 (m := m) k) o (fun _ => 1) hw x hbox, hb]
        have hsum : finSum (fun i => (1 : Rat) * x i) = ((finCount S : Nat) : Rat) := by
          rw [finCount_eq_finSum S]
          apply finSum_congr
          intro v; dsimp [x]; grind
        rw [hsum]
        have hcast : ((finCount S : Nat) : Rat) ≤ (k : Rat) := by exact_mod_cast hsize
        grind
      · let e : Fin m := ⟨o.val - 2, by omega⟩
        have hw : vcW2 G o = linearOutW (edgeCoeff (G.edges e)) := by simp [vcW2, h0, h1, e]
        have hb : vcB2 (m := m) k o = 1 := by simp [vcB2, h0, h1]
        rw [linearOut_eval (vcW2 G) (vcB2 (m := m) k) o (edgeCoeff (G.edges e)) hw x hbox, hb]
        rw [edgeLinear_eval (G.edges e) x]
        dsimp [x]
        rcases hcov e with hu | hv
        · simp only [hu, ↓reduceIte]; cases S (G.edges e).2 <;> grind
        · simp only [hv, ↓reduceIte]; cases S (G.edges e).1 <;> grind
  · rintro ⟨x, hbox, hout⟩
    have htent_le : finSum (fun i => tent (x i)) ≤ 0 := by
      let o0 : Fin (m + 2) := ⟨0, by omega⟩
      have hw : vcW2 G o0 = tentOutW n := by simp [vcW2, o0]
      have hb : vcB2 (m := m) k o0 = 0 := by simp [vcB2, o0]
      have ho0 := hout o0
      rw [tentOut_eval (vcW2 G) (vcB2 (m := m) k) o0 hw hb x] at ho0
      exact ho0
    have hbin : ∀ v, x v = 0 ∨ x v = 1 := (tentSum_le_zero_iff hbox).mp htent_le
    let S : Fin n → Bool := fun v => decide (x v = 1)
    have hxS : ∀ v, x v = if S v then 1 else 0 := by
      intro v; dsimp [S]; rcases hbin v with h0 | h1
      · simp [h0]
      · simp [h1]
    refine ⟨S, ?_, ?_⟩
    · intro e
      let oe : Fin (m + 2) := ⟨e.val + 2, by omega⟩
      have hne0 : oe.val ≠ 0 := by simp [oe]
      have hne1 : oe.val ≠ 1 := by simp [oe]
      have hidx : (⟨oe.val - 2, by omega⟩ : Fin m) = e := Fin.ext (by dsimp [oe]; omega)
      have hw : vcW2 G oe = linearOutW (edgeCoeff (G.edges e)) := by
        simp [vcW2, hne0, hne1, hidx]
      have hb : vcB2 (m := m) k oe = 1 := by
        simp [vcB2, hne0, hne1]
      have hoe := hout oe
      rw [linearOut_eval (vcW2 G) (vcB2 (m := m) k) oe (edgeCoeff (G.edges e)) hw x hbox, hb] at hoe
      rw [edgeLinear_eval (G.edges e) x] at hoe
      rw [hxS (G.edges e).1, hxS (G.edges e).2] at hoe
      cases hu : S (G.edges e).1 <;> cases hv : S (G.edges e).2 <;> simp_all <;> grind
    · let o1 : Fin (m + 2) := ⟨1, by omega⟩
      have heq1 : o1.val = 1 := by simp [o1]
      have hw : vcW2 G o1 = linearOutW (fun _ => 1) := by simp [vcW2, heq1]
      have hb : vcB2 (m := m) k o1 = -(k : Rat) := by simp [vcB2, heq1]
      have ho1 := hout o1
      rw [linearOut_eval (vcW2 G) (vcB2 (m := m) k) o1 (fun _ => 1) hw x hbox, hb] at ho1
      have hsum : finSum (fun i => (1 : Rat) * x i) = ((finCount S : Nat) : Rat) := by
        rw [finCount_eq_finSum S]
        apply finSum_congr
        intro v; rw [hxS v]; grind
      rw [hsum] at ho1
      have hle_rat : ((finCount S : Nat) : Rat) ≤ (k : Rat) := by grind
      exact_mod_cast hle_rat

/-- Polynomial size bound for `reduceVC`: `2n` hidden ReLUs and `m + 2` outputs. -/
theorem reduceVC_size {n m : Nat} (G : Graph n m) (k : Nat) :
    (reduceVC G k).h = 2 * n ∧ (reduceVC G k).m = m + 2 :=
  ⟨rfl, rfl⟩

/-- Constant weight bound (Theorem 4): every first-layer weight is in `{0, 1}` and
every second-layer weight is in `{-2, -1, 0, 1}` (independent of graph size and budget `k`). -/
theorem reduceVC_weights_bounded {n m : Nat} (G : Graph n m) (k : Nat) :
    (∀ j i, (reduceVC G k).net.w1 j i = 0 ∨ (reduceVC G k).net.w1 j i = 1) ∧
    (∀ o j,
      (reduceVC G k).net.w2 o j = -2 ∨
      (reduceVC G k).net.w2 o j = -1 ∨
      (reduceVC G k).net.w2 o j = 0 ∨
      (reduceVC G k).net.w2 o j = 1) := by
  constructor
  · intro j i
    dsimp [reduceVC, tentW1]
    split <;> simp
  · intro o j
    dsimp [reduceVC, vcW2]
    split
    · dsimp [tentOutW]; split <;> simp
    · split
      · dsimp [linearOutW]; split <;> simp
      · dsimp [linearOutW, edgeCoeff]
        split
        · split <;> split <;> grind
        · simp

/-! ### Concrete Check: Example 3 (Diamond Graph) from the Paper -/

/-- Diamond graph on 4 vertices (`0,1,2,3`) with 5 edges
`(0,1), (0,2), (1,2), (1,3), (2,3)`. Minimum vertex cover is `{1, 2}` of size `2`. -/
def ex3Diamond : Graph 4 5 where
  edges := fun e =>
    match e.val with
    | 0 => (0, 1)
    | 1 => (0, 2)
    | 2 => (1, 2)
    | 3 => (1, 3)
    | _ => (2, 3)

theorem ex3_feasible_k2 : Feasible (reduceVC ex3Diamond 2) := by
  rw [← reduceVC_correct]
  refine ⟨fun v => match v.val with | 1 => true | 2 => true | _ => false, ?_, ?_⟩
  · intro ⟨e, he⟩
    match e with
    | 0 => right; rfl
    | 1 => right; rfl
    | 2 => left; rfl
    | 3 => left; rfl
    | 4 => left; rfl
  · decide

theorem ex3_infeasible_k1 : ¬ Feasible (reduceVC ex3Diamond 1) := by
  rw [← reduceVC_correct]
  rintro ⟨S, hcov, hsize⟩
  have he0 := hcov ⟨0, by omega⟩
  have he1 := hcov ⟨1, by omega⟩
  have he2 := hcov ⟨2, by omega⟩
  have he3 := hcov ⟨3, by omega⟩
  have he4 := hcov ⟨4, by omega⟩
  simp only [ex3Diamond] at he0 he1 he2 he3 he4
  simp only [finCount] at hsize
  cases h0 : S 0 <;> cases h1 : S 1 <;> cases h2 : S 2 <;> cases h3 : S 3 <;>
    simp_all <;> omega

end NNVComplexity
