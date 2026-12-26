import PlanningGraphs.Lower

/-!
# Finitely many actions (Proposition 5 and Remark 9)
-/

namespace PlanningGraphs

variable {d : ℕ}

/-- The leaky-memory model restricted to the actions `act i`. -/
def restricted {ι : Type*} (κ : ℝ) (act : ι → Cube d) (i : ι) : (Fin d → ℝ) → (Fin d → ℝ) :=
  leaky κ (act i)

/-- Rounding every action to a nearby one moves the state by at most `(1 - κ^t) r`. -/
theorem rounding {ι : Type*} {κ r : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {act : ι → Cube d}
    (ρ : Cube d → ι) (hρ : ∀ a : Cube d, Within r (act (ρ a)).1 a.1) (w : List (Cube d))
    {x y : Fin d → ℝ} {e : ℝ} (hxy : Within e x y) :
    Within (κ ^ w.length * e + (1 - κ ^ w.length) * r)
      (run (restricted κ act) x (w.map ρ)) (run (leaky κ) y w) := by
  induction w generalizing x y e with
  | nil => simpa [run] using hxy
  | cons a w ih =>
    have h : Within (κ * e + (1 - κ) * r) (restricted κ act (ρ a) x) (leaky κ a y) := by
      intro i
      have e1 : restricted κ act (ρ a) x i - leaky κ a y i
          = κ * (x i - y i) + (1 - κ) * ((act (ρ a)).1 i - a.1 i) := by
        unfold restricted leaky; ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hxy i) h0)
        (mul_le_mul_of_nonneg_left (hρ a i) (sub_nonneg.mpr h1))
    intro i
    refine (ih h i).trans (le_of_eq ?_)
    rw [List.length_cons, pow_succ]; ring

/-- The graph for all actions, obtained by rounding. It has the same nodes. -/
def roundGraph {ι V : Type*} (G : Graph ι V d) (ρ : Cube d → ι) : Graph (Cube d) V d where
  label := G.label
  edge v a u := G.edge v (ρ a) u
  total v a := G.total v (ρ a)

theorem roundGraph_path {ι V : Type*} {G : Graph ι V d} {ρ : Cube d → ι} {v u : V}
    {w : List (Cube d)} (h : (roundGraph G ρ).Path v w u) : G.Path v (w.map ρ) u := by
  induction h with
  | nil v => exact .nil v
  | cons e _ ih => exact .cons e ih

/-- **Proposition 5.** An `ε`-faithful graph for a set of actions that comes within `r` of every
action gives an `(ε + r)`-faithful graph for all actions, with the same nodes. -/
theorem finite_actions {ι V : Type*} {κ r ε : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hr : 0 ≤ r)
    {act : ι → Cube d} (ρ : Cube d → ι) (hρ : ∀ a : Cube d, Within r (act (ρ a)).1 a.1)
    {s₀ : Fin d → ℝ} {G : Graph ι V d} {root : V} (hG : Faithful G root (restricted κ act) s₀ ε) :
    Faithful (roundGraph G ρ) root (leaky κ) s₀ (ε + r) := by
  intro w v hp i
  have a := hG _ v (roundGraph_path hp) i
  have b := rounding h0 h1 ρ hρ w (x := s₀) (y := s₀) (e := 0) (fun i => by simp) i
  have c : κ ^ w.length * 0 + (1 - κ ^ w.length) * r ≤ r := by
    nlinarith [mul_nonneg (pow_nonneg h0 w.length) hr]
  exact (abs_sub_le _ (run (restricted κ act) s₀ (w.map ρ) i) _).trans (add_le_add a (b.trans c))

/-- Theorem 3 for a restricted, for example finite, set of actions. -/
theorem lower_bound_restricted {ι V : Type*} [Fintype V] {κ r ε : ℝ} (hd : 0 < d) (h0 : 0 < κ)
    (h1 : κ < 1) (hr : 0 ≤ r) (hε : 0 < ε) (hdε : 2 * d * (ε + r) < 1) {act : ι → Cube d}
    (hact : ∀ a : Cube d, ∃ i, Within r (act i).1 a.1) {s₀ : Fin d → ℝ} (hs : InCube s₀)
    (G : Graph ι V d) (root : V) (hG : Faithful G root (restricted κ act) s₀ ε) :
    (κ * (1 - 2 * d * (ε + r)) / (2 * d * (ε + r) * (1 - κ))) ^ d ≤ Fintype.card V := by
  choose ρ hρ using hact
  exact lower_bound hd h0 h1 (by linarith) hdε hs _ root (finite_actions h0.le h1.le hr ρ hρ hG)

/-- **Remark 9.** Theorem 7(b) for a restricted set of actions, at tolerance `ε + (1 - κ^H) r`. -/
theorem replan_lower_bound_restricted {ι V : Type*} [Fintype V] {κ r ε : ℝ} {H : ℕ} (hd : 0 < d)
    (h0 : 0 < κ) (h1 : κ < 1) (hr : 0 ≤ r) (hε : 0 < ε)
    (hdε : 4 * d * (ε + (1 - κ ^ H) * r) < 1 - κ ^ H) {act : ι → Cube d}
    (hact : ∀ a : Cube d, ∃ i, Within r (act i).1 a.1)
    (G : Graph ι V d) (ℓ : Cube d → V) (hG : ReplanFaithful G ℓ (restricted κ act) H ε) :
    1 / 2 * (κ * (1 - κ ^ H - 4 * d * (ε + (1 - κ ^ H) * r))
      / (4 * d * (ε + (1 - κ ^ H) * r) * (1 - κ))) ^ d ≤ Fintype.card V := by
  choose ρ hρ using hact
  have hP : 0 ≤ 1 - κ ^ H := sub_nonneg.mpr (pow_le_one₀ h0.le h1.le)
  refine replan_lower_bound hd h0 h1 (by positivity) hdε (roundGraph G ρ) ℓ ?_
  intro x w v hl hp i
  have a := hG x _ v (by simpa using hl) (roundGraph_path hp) i
  have b := rounding h0.le h1.le ρ hρ w (x := x.1) (y := x.1) (e := 0) (fun i => by simp) i
  have c : κ ^ H ≤ κ ^ w.length := pow_le_pow_of_le_one h0.le h1.le hl
  have c' : κ ^ w.length * 0 + (1 - κ ^ w.length) * r ≤ (1 - κ ^ H) * r := by
    nlinarith [mul_le_mul_of_nonneg_right c hr]
  exact (abs_sub_le _ (run (restricted κ act) x.1 (w.map ρ) i) _).trans
    (add_le_add a (b.trans c'))

end PlanningGraphs
