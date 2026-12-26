import PlanningGraphs.Imports

/-!
# Planning graphs: definitions

Latent states are points of `ℝ^d`, written `Fin d → ℝ`. Distances are in the max-norm:
`Within r x y` says that every coordinate of `x` and `y` differs by at most `r`.
-/

namespace PlanningGraphs

/-- `x` and `y` are at distance at most `r` in the max-norm. -/
def Within {d : ℕ} (r : ℝ) (x y : Fin d → ℝ) : Prop := ∀ i, |x i - y i| ≤ r

/-- The latent space `[0,1]^d`. -/
def InCube {d : ℕ} (x : Fin d → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

/-- The latent space `[0,1]^d` as a type. It is also the action set of the leaky-memory model. -/
abbrev Cube (d : ℕ) := {x : Fin d → ℝ // InCube x}

/-- The state reached from `s` by a plan `w`, where `f a` is the effect of action `a`. -/
def run {A X : Type*} (f : A → X → X) : X → List A → X
  | s, [] => s
  | s, a :: w => run f (f a s) w

/-- The leaky-memory model: `x ↦ κ x + (1 - κ) a`, with actions `a ∈ [0,1]^d`. -/
def leaky {d : ℕ} (κ : ℝ) (a : Cube d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => κ * x i + (1 - κ) * a.1 i

/-- Nodes, labels and edges, without a root. Every node has an outgoing edge for every action.
Finiteness of the node set `V` is assumed where it is needed. -/
structure Graph (A : Type*) (V : Type*) (d : ℕ) where
  label : V → Fin d → ℝ
  edge : V → A → V → Prop
  total : ∀ v a, ∃ u, edge v a u

/-- `G.Path v w u`: some path marked with the plan `w` leads from `v` to `u`. -/
inductive Graph.Path {A V : Type*} {d : ℕ} (G : Graph A V d) : V → List A → V → Prop
  | nil (v) : G.Path v [] v
  | cons {v u t a w} : G.edge v a u → G.Path u w t → G.Path v (a :: w) t

/-- Definition 1. Every path from the root ends at a node labelled within `ε` of the true state. -/
def Faithful {A V : Type*} {d : ℕ} (G : Graph A V d) (root : V)
    (f : A → (Fin d → ℝ) → (Fin d → ℝ)) (s₀ : Fin d → ℝ) (ε : ℝ) : Prop :=
  ∀ w v, G.Path root w v → Within ε (G.label v) (run f s₀ w)

/-- Definition 6. `ℓ` assigns a node to every observed state, and every path of length at most `H`
from there ends at a node labelled within `ε` of the true state. -/
def ReplanFaithful {A V : Type*} {d : ℕ} (G : Graph A V d) (ℓ : Cube d → V)
    (f : A → (Fin d → ℝ) → (Fin d → ℝ)) (H : ℕ) (ε : ℝ) : Prop :=
  ∀ (x : Cube d) w v, w.length ≤ H → G.Path (ℓ x) w v → Within ε (G.label v) (run f x.1 w)

/-- A model on `[0,1]^d` whose actions change distances by a factor of at most `κ`. -/
structure Contractive {A : Type*} {d : ℕ} (f : A → (Fin d → ℝ) → (Fin d → ℝ)) (κ : ℝ) : Prop where
  maps : ∀ a x, InCube x → InCube (f a x)
  contracts : ∀ a x y r, InCube x → InCube y → Within r x y → Within (κ * r) (f a x) (f a y)

theorem run_append {A X : Type*} (f : A → X → X) (s : X) (w : List A) (a : A) :
    run f s (w ++ [a]) = f a (run f s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ih (f b s)

theorem Graph.Path.snoc {A V : Type*} {d : ℕ} {G : Graph A V d} {v u t : V} {w : List A} {a : A}
    (h : G.Path v w u) (e : G.edge u a t) : G.Path v (w ++ [a]) t := by
  induction h with
  | nil v => exact .cons e (.nil _)
  | cons e' _ ih => exact .cons e' (ih e)

theorem Graph.exists_path {A V : Type*} {d : ℕ} (G : Graph A V d) (v : V) (w : List A) :
    ∃ u, G.Path v w u := by
  induction w generalizing v with
  | nil => exact ⟨v, .nil v⟩
  | cons a w ih =>
    obtain ⟨u, hu⟩ := G.total v a
    obtain ⟨t, ht⟩ := ih u
    exact ⟨t, .cons hu ht⟩

/-- The leaky-memory model maps the cube to itself and contracts by `κ`. -/
theorem leaky_contractive {d : ℕ} {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    Contractive (leaky (d := d) κ) κ where
  maps a x hx i := by
    have ha := a.2 i
    have hx := hx i
    unfold leaky
    constructor <;> nlinarith
  contracts a x y r _ _ h i := by
    have : leaky κ a x i - leaky κ a y i = κ * (x i - y i) := by unfold leaky; ring
    rw [this, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (h i) h0

end PlanningGraphs
