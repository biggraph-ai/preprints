import PlanningGraphs.Lower

/-!
# Limit gates (Definition 12 and Proposition 13)
-/

namespace PlanningGraphs

variable {d : ℕ}

/-- Definition 12. `over v i θ` means that node `v` answers "over" for quantity `i` and limit `θ`;
otherwise it answers "under". The answers must be right after every sequence of actions. -/
def GateCorrect {V : Type*} (G : Graph (Cube d) V d) (root : V)
    (over : V → Fin d → ℝ → Prop) (κ : ℝ) (s₀ : Fin d → ℝ) (ε : ℝ) : Prop :=
  ∀ w v, G.Path root w v → ∀ i θ, 0 ≤ θ → θ ≤ 1 →
    (θ + ε < run (leaky κ) s₀ w i → over v i θ) ∧
    (run (leaky κ) s₀ w i < θ - ε → ¬ over v i θ)

/-- The same nodes and edges with other labels. -/
def relabel {A V : Type*} (G : Graph A V d) (q : V → Fin d → ℝ) : Graph A V d :=
  { G with label := q }

theorem relabel_path {A V : Type*} {G : Graph A V d} {q : V → Fin d → ℝ} {v u : V} {w : List A} :
    (relabel G q).Path v w u ↔ G.Path v w u := by
  constructor
  · intro h
    induction h with
    | nil v => exact .nil v
    | cons e _ ih => exact .cons e ih
  · intro h
    induction h with
    | nil v => exact .nil v
    | cons e _ ih => exact .cons e ih

theorem run_inCube {A : Type*} {f : A → (Fin d → ℝ) → (Fin d → ℝ)} {κ : ℝ} (hf : Contractive f κ)
    {s : Fin d → ℝ} (hs : InCube s) (w : List A) : InCube (run f s w) := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih (hf.maps a s hs)

/-- **Proposition 13.** The same nodes and edges carry correct gate answers if and only if they
carry `ε`-faithful labels. So the smallest limit gate and the smallest faithful planning graph have
the same number of nodes. The labels already on `G` play no role. -/
theorem gate_iff_faithful {V : Type*} (G : Graph (Cube d) V d) (root : V) {κ ε : ℝ} (h0 : 0 ≤ κ)
    (h1 : κ ≤ 1) (hε : 0 ≤ ε) {s₀ : Fin d → ℝ} (hs : InCube s₀) :
    (∃ over, GateCorrect G root over κ s₀ ε) ↔
      ∃ q, Faithful (relabel G q) root (leaky κ) s₀ ε := by
  classical
  constructor
  · rintro ⟨over, h⟩
    let U : V → Fin d → Set ℝ := fun v i => {θ | 0 ≤ θ ∧ θ ≤ 1 ∧ ¬ over v i θ}
    refine ⟨fun v i => if (U v i).Nonempty then sInf (U v i) else 1, fun w v hp i => ?_⟩
    have hw := h w v (relabel_path.mp hp) i
    have hx := run_inCube (leaky_contractive h0 h1) hs w i
    set x := run (leaky κ) s₀ w i
    show |(if (U v i).Nonempty then sInf (U v i) else 1) - x| ≤ ε
    have hbd : BddBelow (U v i) := ⟨0, fun θ hθ => hθ.1⟩
    rw [abs_le]
    split_ifs with hne
    · constructor
      · have : x - ε ≤ sInf (U v i) := le_csInf hne fun θ hθ => by
          by_contra hc
          push Not at hc
          exact hθ.2.2 ((hw θ hθ.1 hθ.2.1).1 (by linarith))
        linarith
      · by_contra hc
        push Not at hc
        by_cases hb : x + ε < 1
        · -- a limit strictly between `x + ε` and the infimum
          have hlt : x + ε < min (sInf (U v i)) 1 := lt_min (by linarith) hb
          obtain ⟨θ, hθ1, hθ2⟩ := exists_between hlt
          have hθ := lt_min_iff.mp hθ2
          have hm : θ ∈ U v i :=
            ⟨by linarith [hx.1], hθ.2.le, (hw θ (by linarith [hx.1]) hθ.2.le).2 (by linarith)⟩
          linarith [csInf_le hbd hm]
        · obtain ⟨θ, hθ⟩ := hne
          have := csInf_le hbd hθ
          linarith [hθ.2.1]
    · constructor
      · linarith [hx.2]
      · by_contra hc
        push Not at hc
        exact hne ⟨1, zero_le_one, le_refl _, (hw 1 zero_le_one le_rfl).2 (by linarith)⟩
  · rintro ⟨q, h⟩
    refine ⟨fun v i θ => θ < q v i, fun w v hp i θ _ _ => ?_⟩
    have := abs_le.mp (h w v (relabel_path.mpr hp) i)
    simp only [relabel] at this
    constructor
    · intro hθ; linarith [this.1]
    · intro hθ; push Not; linarith [this.2]

/-- Theorem 3 for limit gates. -/
theorem gate_lower_bound {V : Type*} [Fintype V] {κ ε : ℝ} (hd : 0 < d) (h0 : 0 < κ) (h1 : κ < 1)
    (hε : 0 < ε) (hdε : 2 * d * ε < 1) {s₀ : Fin d → ℝ} (hs : InCube s₀)
    (G : Graph (Cube d) V d) (root : V) (over : V → Fin d → ℝ → Prop)
    (h : GateCorrect G root over κ s₀ ε) :
    (κ * (1 - 2 * d * ε) / (2 * d * ε * (1 - κ))) ^ d ≤ Fintype.card V := by
  obtain ⟨q, hq⟩ := (gate_iff_faithful G root h0.le h1.le hε.le hs).mp ⟨over, h⟩
  exact lower_bound hd h0 h1 hε hdε hs _ root hq

end PlanningGraphs
