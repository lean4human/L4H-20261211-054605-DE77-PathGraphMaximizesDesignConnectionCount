import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let LocalMatrix (q : ℕ) := Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ
  let GlobalMatrix (n q : ℕ) := Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ
  let Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
  let normalizedHaar (ι : Type) [Fintype ι] [DecidableEq ι]
      (μ : MeasureTheory.Measure (Matrix ι ι ℂ)) : Prop :=
    let unitary := fun U : Matrix ι ι ℂ => U * Matrix.conjTranspose U = 1
    μ Set.univ = 1 ∧ μ {U | unitary U} = 1 ∧
      ∀ U, unitary U → MeasureTheory.Measure.map (fun V => U * V) μ = μ
  let embedGate (n q : ℕ) (e : Edge n) (U : LocalMatrix q) : GlobalMatrix n q :=
    fun r c =>
      if ∀ i : Fin n, i ≠ e.val.1 → i ≠ e.val.2 → r i = c i then
        U (r e.val.1, r e.val.2) (c e.val.1, c e.val.2)
      else 0
  let connectedBlock (n : ℕ) (block : List (Edge n)) : Prop :=
    ∀ a b : Fin n,
      Relation.ReflTransGen (fun i j : Fin n =>
        ∃ e ∈ block, (e.val.1 = i ∧ e.val.2 = j) ∨ (e.val.1 = j ∧ e.val.2 = i)) a b
  let pathEdges (n : ℕ) (e : Edge n) : Prop := (e.val.1 : ℕ) + 1 = (e.val.2 : ℕ)
  let Words (n : ℕ) (allowed : Edge n → Prop) (s : ℕ) :=
    Fin s → {e : Edge n // allowed e}
  let wordList (n : ℕ) (allowed : Edge n → Prop) (s : ℕ)
      (w : Words n allowed s) : List (Edge n) := List.ofFn (fun i => (w i).val)
  exact ∀ (q t : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ t → 0 < ε →
    ∀ (localHaar : MeasureTheory.Measure (LocalMatrix q))
      (globalHaar : (n : ℕ) → MeasureTheory.Measure (GlobalMatrix n q)),
      normalizedHaar (Fin q × Fin q) localHaar →
      (∀ n, normalizedHaar (Fin n → Fin q) (globalHaar n)) →
      let circuitLaw (n : ℕ) (w : List (Edge n)) :
          MeasureTheory.Measure (GlobalMatrix n q) :=
        w.foldl (fun μ e =>
          MeasureTheory.Measure.map
            (fun gates : GlobalMatrix n q × LocalMatrix q => embedGate n q e gates.2 * gates.1)
            (MeasureTheory.Measure.prod μ localHaar)) (MeasureTheory.Measure.dirac 1)
      let connectionCount (n : ℕ) (w : List (Edge n)) : ENNReal :=
        sSup {k : ENNReal | ∃ blocks : List (List (Edge n)),
          (∀ block ∈ blocks, connectedBlock n block) ∧
          circuitLaw n (blocks.foldr (fun block rest => block ++ rest) []) = circuitLaw n w ∧
          k = (blocks.length : ENNReal)}
      let meanConnections (n : ℕ) (allowed : Edge n → Prop) (s : ℕ) : ENNReal :=
        (Fintype.card (Words n allowed s) : ENNReal)⁻¹ *
          (Finset.univ.sum fun w : Words n allowed s => connectionCount n (wordList n allowed s w))
      let ChoiIndex (n : ℕ) := (Fin t → Fin n → Fin q) × (Fin t → Fin n → Fin q)
      let choi (n : ℕ) (μ : MeasureTheory.Measure (GlobalMatrix n q)) :
          Matrix (ChoiIndex n) (ChoiIndex n) ℂ :=
        fun r c => MeasureTheory.integral μ (fun U =>
          star (Finset.univ.prod fun i : Fin t => U (r.1 i) (r.2 i)) *
            (Finset.univ.prod fun i : Fin t => U (c.1 i) (c.2 i)))
      let graphChoi (n : ℕ) (allowed : Edge n → Prop) (s : ℕ) :
          Matrix (ChoiIndex n) (ChoiIndex n) ℂ :=
        fun r c => (Fintype.card (Words n allowed s) : ℂ)⁻¹ *
          (Finset.univ.sum fun w : Words n allowed s =>
            choi n (circuitLaw n (wordList n allowed s w)) r c)
      let positiveSemidefinite (n : ℕ) (M : Matrix (ChoiIndex n) (ChoiIndex n) ℂ) : Prop :=
        Matrix.conjTranspose M = M ∧ ∀ x : ChoiIndex n → ℂ,
          0 ≤ (Finset.univ.sum fun r : ChoiIndex n =>
            Finset.univ.sum fun c : ChoiIndex n => star (x r) * M r c * x c).re
      let isDesign (n : ℕ) (allowed : Edge n → Prop) (s : ℕ) : Prop :=
        let J := graphChoi n allowed s
        let H := choi n (globalHaar n)
        let upper : Matrix (ChoiIndex n) (ChoiIndex n) ℂ :=
          fun r c => (1 + Complex.ofReal ε) * H r c - J r c
        let lower : Matrix (ChoiIndex n) (ChoiIndex n) ℂ :=
          fun r c => J r c - (1 - Complex.ofReal ε) * H r c
        positiveSemidefinite n upper ∧ positiveSemidefinite n lower
      let leastSize (n : ℕ) (allowed : Edge n → Prop) (s : ℕ) : Prop :=
        isDesign n allowed s ∧ ∀ m < s, ¬ isDesign n allowed m
      (∀ n : ℕ, 3 ≤ n → ∃ p : ℕ,
        leastSize n (pathEdges n) p ∧ meanConnections n (pathEdges n) p < ⊤ ∧
        ∀ G : SimpleGraph (Fin n), G.Connected →
          let allowed := fun e : Edge n => G.Adj e.val.1 e.val.2
          ∃ s : ℕ, leastSize n allowed s ∧
            meanConnections n allowed s ≤ meanConnections n (pathEdges n) p) ∧
      ∃ (lower upper : ℝ) (N : ℕ), 0 < lower ∧ 0 < upper ∧ 3 ≤ N ∧
        ∀ n : ℕ, N ≤ n → ∀ p : ℕ, leastSize n (pathEdges n) p →
          ENNReal.ofReal (lower * Real.log (n : ℝ)) ≤ meanConnections n (pathEdges n) p ∧
          meanConnections n (pathEdges n) p ≤ ENNReal.ofReal (upper * Real.log (n : ℝ))
