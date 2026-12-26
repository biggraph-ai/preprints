import PlanningGraphs.Basic

/-!
# The grid graph (Theorems 2 and 7(a))
-/

namespace PlanningGraphs
open Finset

variable {d : ℕ}

theorem geom_identity (κ : ℝ) (n : ℕ) : (1 - κ) * ∑ j ∈ range n, κ ^ j = 1 - κ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

/-- The centre of cell `j` when `[0,1]` is cut into `N` equal cells. -/
noncomputable def centre {N : ℕ} (j : Fin N) : ℝ := (2 * (j : ℕ) + 1) / (2 * N)

theorem centre_mem {N : ℕ} (j : Fin N) : 0 ≤ centre j ∧ centre j ≤ 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt j.2
  have : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast j.2
  unfold centre
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith

/-- Every point of `[0,1]` is within `1/(2N)` of a centre. -/
theorem exists_centre {N : ℕ} (hN : 0 < N) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ∃ j : Fin N, |centre j - y| ≤ 1 / (2 * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ j : Fin N, ((j : ℕ) : ℝ) ≤ y * N → y * N ≤ (j : ℕ) + 1 →
      |centre j - y| ≤ 1 / (2 * N) := by
    intro j a b
    have : centre j - y = (2 * (j : ℕ) + 1 - 2 * (y * N)) / (2 * N) := by
      unfold centre; field_simp
    rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
    gcongr
    rw [abs_le]; constructor <;> linarith
  by_cases h : ⌊y * N⌋₊ < N
  · exact ⟨⟨_, h⟩, key _ (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _).le⟩
  · refine ⟨⟨N - 1, by omega⟩, key _ ?_ ?_⟩
    · have h2 : (N : ℝ) ≤ y * N := (Nat.le_floor_iff (by positivity)).mp (not_lt.mp h)
      have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
      simp only; linarith
    · have : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
      simp only; rw [this]; nlinarith

theorem exists_node {N : ℕ} (hN : 0 < N) {x : Fin d → ℝ} (hx : InCube x) :
    ∃ v : Fin d → Fin N, Within (1 / (2 * N)) (fun i => centre (v i)) x := by
  choose v hv using fun i => exists_centre hN (hx i).1 (hx i).2
  exact ⟨v, hv⟩

/-- The grid graph: every action leads to a centre nearest to the image of the current centre. -/
noncomputable def grid {A : Type*} {f : A → (Fin d → ℝ) → (Fin d → ℝ)} {κ : ℝ}
    (hf : Contractive f κ) {N : ℕ} (hN : 0 < N) : Graph A (Fin d → Fin N) d where
  label v i := centre (v i)
  edge v a u := Within (1 / (2 * N)) (fun i => centre (u i)) (f a fun i => centre (v i))
  total v a := exists_node hN (hf.maps a _ fun i => centre_mem (v i))

/-- The error after a path of length `n` that starts with error `e`. -/
theorem grid_error {A : Type*} {f : A → (Fin d → ℝ) → (Fin d → ℝ)} {κ : ℝ}
    (hf : Contractive f κ) {N : ℕ} (hN : 0 < N) {v u : Fin d → Fin N} {w : List A}
    (hp : (grid hf hN).Path v w u) {s : Fin d → ℝ} (hs : InCube s) {e : ℝ}
    (he : Within e ((grid hf hN).label v) s) :
    Within (κ ^ w.length * e + 1 / (2 * N) * ∑ j ∈ range w.length, κ ^ j)
      ((grid hf hN).label u) (run f s w) := by
  induction hp generalizing s e with
  | nil v => simpa [run] using he
  | @cons v u t a w hvu _ ih =>
    have h1 : Within (κ * e + 1 / (2 * N)) ((grid hf hN).label u) (f a s) := by
      intro i
      have a1 := hvu i
      have a2 := hf.contracts a _ s e (fun i => centre_mem (v i)) hs he i
      calc _ ≤ _ := abs_sub_le _ (f a (fun i => centre (v i)) i) _
        _ ≤ 1 / (2 * N) + κ * e := add_le_add a1 a2
        _ = _ := add_comm _ _
    have h2 := ih (hf.maps a s hs) h1
    intro i
    refine (h2 i).trans (le_of_eq ?_)
    rw [List.length_cons, sum_range_succ, pow_succ]
    ring

/-- Both upper bounds at once: if `∑_{j ≤ n} κ^j ≤ K` for all plan lengths `n` in question, then
`⌈K/(2ε)⌉^d` nodes are enough. -/
theorem grid_ok {K ε : ℝ} (hε : 0 < ε) (hK : 0 < K) :
    0 < ⌈K / (2 * ε)⌉₊ ∧ 1 / (2 * (⌈K / (2 * ε)⌉₊ : ℝ)) * K ≤ ε := by
  have h : 0 < ⌈K / (2 * ε)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h' : (0 : ℝ) < ⌈K / (2 * ε)⌉₊ := by exact_mod_cast h
  refine ⟨h, ?_⟩
  have := Nat.le_ceil (K / (2 * ε))
  rw [div_le_iff₀ (by positivity)] at this
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **Theorem 2.** Every `κ`-contractive world model on `[0,1]^d` has an `ε`-faithful planning
graph with `⌈1/(2ε(1-κ))⌉^d` nodes. -/
theorem upper_bound {A : Type*} {f : A → (Fin d → ℝ) → (Fin d → ℝ)} {κ ε : ℝ} (h0 : 0 ≤ κ)
    (h1 : κ < 1) (hε : 0 < ε) (hf : Contractive f κ) {s₀ : Fin d → ℝ} (hs : InCube s₀) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph A V d) (root : V),
      Faithful G root f s₀ ε ∧ Fintype.card V = ⌈1 / (2 * ε * (1 - κ))⌉₊ ^ d := by
  have hκ : 0 < 1 - κ := by linarith
  obtain ⟨hN, hb⟩ := grid_ok hε (inv_pos.mpr hκ)
  have e : (1 - κ)⁻¹ / (2 * ε) = 1 / (2 * ε * (1 - κ)) := by field_simp
  rw [e] at hN hb
  obtain ⟨r, hr⟩ := exists_node hN hs
  refine ⟨_, inferInstance, grid hf hN, r, fun w v hp i => ?_, by simp⟩
  refine (grid_error hf hN hp hs hr i).trans (le_trans ?_ hb)
  have hg : ∑ j ∈ range (w.length + 1), κ ^ j ≤ (1 - κ)⁻¹ := by
    have := geom_identity κ (w.length + 1)
    rw [← one_div, le_div_iff₀ hκ, mul_comm, this]
    linarith [pow_nonneg h0 (w.length + 1)]
  rw [sum_range_succ] at hg
  have hp : (0 : ℝ) ≤ 1 / (2 * (⌈1 / (2 * ε * (1 - κ))⌉₊ : ℝ)) := by positivity
  linarith [mul_le_mul_of_nonneg_left hg hp]

/-- **Theorem 7(a).** With an observation every `H` steps, `⌈(1/(2ε)) ∑_{j ≤ H} κ^j⌉^d` nodes are
enough. This holds for `κ ≤ 1`. -/
theorem replan_upper_bound {A : Type*} {f : A → (Fin d → ℝ) → (Fin d → ℝ)} {κ ε : ℝ} (h0 : 0 ≤ κ)
    (hε : 0 < ε) (hf : Contractive f κ) (H : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph A V d) (ℓ : Cube d → V),
      ReplanFaithful G ℓ f H ε ∧
      Fintype.card V = ⌈(∑ j ∈ range (H + 1), κ ^ j) / (2 * ε)⌉₊ ^ d := by
  have hK : 0 < ∑ j ∈ range (H + 1), κ ^ j := by
    rw [sum_range_succ']
    have : 0 ≤ ∑ j ∈ range H, κ ^ (j + 1) := sum_nonneg fun _ _ => pow_nonneg h0 _
    simpa using by linarith
  obtain ⟨hN, hb⟩ := grid_ok hε hK
  choose ℓ hℓ using fun x : Cube d => exists_node hN x.2
  refine ⟨_, inferInstance, grid hf hN, ℓ, fun x w v hl hp i => ?_, by simp⟩
  refine (grid_error hf hN hp x.2 (hℓ x) i).trans (le_trans ?_ hb)
  have hg : ∑ j ∈ range (w.length + 1), κ ^ j ≤ ∑ j ∈ range (H + 1), κ ^ j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => pow_nonneg h0 _
  rw [sum_range_succ] at hg
  have hp : (0 : ℝ) ≤ 1 / (2 * (⌈(∑ j ∈ range (H + 1), κ ^ j) / (2 * ε)⌉₊ : ℝ)) := by positivity
  linarith [mul_le_mul_of_nonneg_left hg hp]

/-- The sum in Theorem 7(a) in closed form, for `κ < 1` and for `κ = 1`. -/
theorem replan_sum {κ : ℝ} (h1 : κ < 1) (H : ℕ) :
    ∑ j ∈ range (H + 1), κ ^ j = (1 - κ ^ (H + 1)) / (1 - κ) := by
  rw [eq_div_iff (by linarith), mul_comm]
  exact geom_identity κ (H + 1)

theorem replan_sum_one (H : ℕ) : ∑ j ∈ range (H + 1), (1 : ℝ) ^ j = H + 1 := by simp

end PlanningGraphs
