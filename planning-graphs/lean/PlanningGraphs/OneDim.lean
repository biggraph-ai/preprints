import PlanningGraphs.Upper
import PlanningGraphs.Lower

/-!
# One dimension (Proposition 4) and slow models (Remark 10, first part)
-/

namespace PlanningGraphs
open Finset

theorem run_diff {d : ℕ} (κ : ℝ) (x y : Fin d → ℝ) (w : List (Cube d)) (i : Fin d) :
    run (leaky κ) x w i - run (leaky κ) y w i = κ ^ w.length * (x i - y i) := by
  induction w generalizing x y with
  | nil => simp [run]
  | cons a w ih =>
    rw [run, run, ih, List.length_cons, pow_succ]
    unfold leaky; ring

theorem run_append_list {A X : Type*} (f : A → X → X) (s : X) (w u : List A) :
    run f s (w ++ u) = run f (run f s w) u := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ih (f b s)

theorem Graph.Path.append {A V : Type*} {d : ℕ} {G : Graph A V d} {v u t : V} {w w' : List A}
    (h : G.Path v w u) (h' : G.Path u w' t) : G.Path v (w ++ w') t := by
  induction h with
  | nil v => exact h'
  | cons e _ ih => exact .cons e (ih h')

/-- **Proposition 4.** In one dimension, from `s₀ = 0`, every `ε`-faithful planning graph of the
leaky-memory model has at least `⌊(1-c)/((1-κ)c)⌋ + 2` nodes, for every `c` with `2ε < c ≤ 1`. -/
theorem one_dim_lower_bound {V : Type*} [Fintype V] {κ ε c : ℝ} (h0 : 0 < κ) (h1 : κ < 1)
    (hε : 0 ≤ ε) (hc : 2 * ε < c) (hc1 : c ≤ 1) (G : Graph (Cube 1) V 1) (root : V)
    (hG : Faithful G root (leaky κ) (fun _ => 0) ε) :
    ⌊(1 - c) / ((1 - κ) * c)⌋₊ + 2 ≤ Fintype.card V := by
  classical
  have hc0 : 0 < c := by linarith
  have hκ : 0 < 1 - κ := by linarith
  set T := ⌊(1 - c) / ((1 - κ) * c)⌋₊ with hT
  let x : ℕ → ℝ := fun t => t * ((1 - κ) * c)
  have hx : ∀ t ≤ T, x t + c ≤ 1 := by
    intro t ht
    have : (t : ℝ) ≤ (1 - c) / ((1 - κ) * c) :=
      (Nat.le_floor_iff (div_nonneg (by linarith) (by positivity))).mp ht
    rw [le_div_iff₀ (by positivity)] at this
    show (t : ℝ) * ((1 - κ) * c) + c ≤ 1
    linarith
  have hx0 : ∀ t, 0 ≤ x t := fun t => by positivity
  -- the climb: the action at time `t` is `x t + c`
  let act : ℕ → Cube 1 := fun t =>
    if h : x t + c ≤ 1 then ⟨fun _ => x t + c, fun _ => ⟨by linarith [hx0 t], h⟩⟩
    else ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  have climb : ∀ s n, s + n ≤ T + 1 →
      run (leaky κ) (fun _ => x s) ((List.range' s n).map act) = fun _ => x (s + n) := by
    intro s n
    induction n generalizing s with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      have e : leaky κ (act s) (fun _ => x s) = fun _ => x (s + 1) := by
        funext i
        have : act s = ⟨fun _ => x s + c, fun _ => ⟨by linarith [hx0 s], hx s (by omega)⟩⟩ :=
          dite_eq_left (hx s (by omega))
        rw [this]
        simp only [leaky, x]
        push_cast; ring
      rw [List.range'_succ, List.map_cons, run, e, ih (s + 1) (by omega)]
      funext; congr 1; omega
  choose step hstep using G.total
  let node : ℕ → V := fun t => Nat.rec root (fun s v => step v (act s)) t
  have path : ∀ s n, G.Path (node s) ((List.range' s n).map act) (node (s + n)) := by
    intro s n
    induction n generalizing s with
    | zero => exact .nil _
    | succ n ih =>
      rw [List.range'_succ, List.map_cons]
      have := ih (s + 1)
      rw [show s + 1 + n = s + (n + 1) by omega] at this
      exact .cons (hstep _ _) this
  -- two different times cannot share a node
  have main : ∀ s n, 0 < n → s + n ≤ T + 1 → node s ≠ node (s + n) := by
    intro s n hn hsn heq
    let u := (List.range' s n).map act
    have hu : u.length = n := by simp [u]
    have hloop : G.Path (node s) u (node s) := by
      have := path s n
      rwa [← heq] at this
    let F : ℝ → ℝ := fun y => run (leaky κ) (fun _ => y) u 0
    have hfun : ∀ z : Fin 1 → ℝ, z = fun _ => z 0 := fun z => by
      funext i; rw [Subsingleton.elim i 0]
    have hF : ∀ a b, F a - F b = κ ^ n * (a - b) := fun a b => by
      have := run_diff κ (fun _ => a) (fun _ => b) u 0
      rwa [hu] at this
    have hFx : F (x s) = x (s + n) := congrFun (climb s n hsn) 0
    -- after `k` rounds of the loop the graph is still at `node s`
    have rounds : ∀ k, ∃ w, G.Path root w (node s) ∧
        run (leaky κ) (fun _ => 0) w = fun _ => F^[k] (x s) := by
      intro k
      induction k with
      | zero =>
        refine ⟨(List.range' 0 s).map act, ?_, ?_⟩
        · have := path 0 s
          rwa [Nat.zero_add] at this
        · have := climb 0 s (by omega)
          simpa [x] using this
      | succ k ih =>
        obtain ⟨w, hw, hr⟩ := ih
        refine ⟨w ++ u, hw.append hloop, ?_⟩
        rw [run_append_list, hr, Function.iterate_succ_apply']
        exact hfun _
    have close : ∀ k, |F^[k] (x s) - x s| ≤ 2 * ε := by
      intro k
      obtain ⟨w, hw, hr⟩ := rounds k
      obtain ⟨w', hw', hr'⟩ := rounds 0
      have a := abs_le.mp (hG w _ hw 0)
      have b := abs_le.mp (hG w' _ hw' 0)
      rw [hr] at a
      rw [hr'] at b
      simp only [Function.iterate_zero, id] at a b
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    have hpn : κ ^ n < 1 := pow_lt_one₀ h0.le h1 (by omega)
    have hp0 : 0 < κ ^ n := pow_pos h0 n
    have hne : 1 - κ ^ n ≠ 0 := by linarith
    have iter : ∀ k, F^[k] (x s) - x s
        = (1 - (κ ^ n) ^ k) * ((x (s + n) - x s) / (1 - κ ^ n)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have : F (F^[k] (x s)) - x s
            = κ ^ n * (F^[k] (x s) - x s) + (x (s + n) - x s) := by
          linarith [hF (F^[k] (x s)) (x s)]
        rw [this, ih, pow_succ]
        field_simp
        ring
    -- Bernoulli's inequality: the loop would drift by at least `c > 2ε`
    have bern : 1 - κ ^ n ≤ n * (1 - κ) := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 - κ) by linarith) n
      rw [show 1 + -(1 - κ) = κ by ring] at this
      linarith
    have hD : c ≤ (x (s + n) - x s) / (1 - κ ^ n) := by
      rw [le_div_iff₀ (by linarith)]
      have : x (s + n) - x s = n * (1 - κ) * c := by simp only [x]; push_cast; ring
      rw [this]
      nlinarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
      (show 0 < 1 - 2 * ε / c by rw [sub_pos, div_lt_one hc0]; exact hc) hpn
    have hk1 : (κ ^ n) ^ k ≤ 1 := pow_le_one₀ hp0.le hpn.le
    have h2 := (abs_le.mp (close k)).2
    rw [iter k] at h2
    have h3 : (1 - (κ ^ n) ^ k) * c ≤ 2 * ε :=
      (mul_le_mul_of_nonneg_left hD (by linarith)).trans h2
    have h4 : 2 * ε / c < 1 - (κ ^ n) ^ k := by linarith
    rw [div_lt_iff₀ hc0] at h4
    linarith
  have hinj : Function.Injective fun t : Fin (T + 2) => node t := by
    intro s t hst
    simp only at hst
    rcases lt_trichotomy (s : ℕ) t with h | h | h
    · have := main s (t - s) (by omega) (by omega)
      rw [show (s : ℕ) + (t - s) = t by omega] at this
      exact absurd hst this
    · exact Fin.ext h
    · have := main t (s - t) (by omega) (by omega)
      rw [show (t : ℕ) + (s - t) = s by omega] at this
      exact absurd hst.symm this
  simpa using Fintype.card_le_of_injective _ hinj

/-- **Remark 10, first part.** If `1 - κ^H ≤ ε/2`, a coarse grid on which every action is a
self-loop is `(H, ε)`-faithful. Its size does not depend on `H`. -/
theorem slow_model {d : ℕ} {κ ε : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hε : 0 < ε) {H : ℕ}
    (hH : 1 - κ ^ H ≤ ε / 2) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph (Cube d) V d) (ℓ : Cube d → V),
      ReplanFaithful G ℓ (leaky κ) H ε ∧ Fintype.card V = ⌈1 / ε⌉₊ ^ d := by
  have hN : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hN' : (0 : ℝ) < ⌈1 / ε⌉₊ := by exact_mod_cast hN
  have hr : 1 / (2 * (⌈1 / ε⌉₊ : ℝ)) ≤ ε / 2 := by
    have := Nat.le_ceil (1 / ε)
    rw [div_le_iff₀ hε] at this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  choose ℓ hℓ using fun x : Cube d => exists_node hN x.2
  let G : Graph (Cube d) (Fin d → Fin ⌈1 / ε⌉₊) d :=
    { label := fun v i => centre (v i), edge := fun v _ u => u = v, total := fun v _ => ⟨v, rfl⟩ }
  have stay : ∀ {v u w}, G.Path v w u → u = v := by
    intro v u w h
    induction h with
    | nil v => rfl
    | cons e _ ih => exact ih.trans e
  -- the state moves by at most `1 - κ^t` in `t` steps
  have move : ∀ (w : List (Cube d)) (x : Fin d → ℝ), InCube x →
      Within (1 - κ ^ w.length) (run (leaky κ) x w) x := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro x _ i; simp [run]
    | append_singleton w a ih =>
      intro x hx i
      have e := abs_le.mp (ih x hx i)
      have ha := a.2 i
      have hxi := hx i
      rw [run_append, List.length_append, List.length_singleton, pow_succ]
      have hp : 0 ≤ κ ^ w.length := pow_nonneg h0 _
      show |κ * run (leaky κ) x w i + (1 - κ) * a.1 i - x i| ≤ 1 - κ ^ w.length * κ
      have q1 := mul_nonneg (sub_nonneg.mpr h1) ha.1
      have q2 := mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr h1)
      have q3 := mul_nonneg (sub_nonneg.mpr h1) hxi.1
      have q4 := mul_le_mul_of_nonneg_left hxi.2 (sub_nonneg.mpr h1)
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left e.1 h0, mul_le_mul_of_nonneg_left e.2 h0]
  refine ⟨_, inferInstance, G, ℓ, fun x w v hl hp i => ?_, by simp⟩
  rw [stay hp]
  have a := abs_le.mp (hℓ x i)
  have b := abs_le.mp (move w x.1 x.2 i)
  have c : κ ^ H ≤ κ ^ w.length := pow_le_pow_of_le_one h0 h1 hl
  show |centre (ℓ x i) - _| ≤ ε
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

end PlanningGraphs
