import PlanningGraphs.OneDim

/-!
# Few actions: recent history as the node (Proposition 16)
-/

namespace PlanningGraphs
open Finset

universe u
variable {A : Type u}

/-- The last `n` entries of a list. -/
def lastN (n : ℕ) (w : List A) : List A := w.drop (w.length - n)

theorem lastN_length (n : ℕ) (w : List A) : (lastN n w).length = min n w.length := by
  simp [lastN]; omega

theorem lastN_step (n : ℕ) (w : List A) (a : A) :
    lastN n (lastN n w ++ [a]) = lastN n (w ++ [a]) := by
  rcases Nat.lt_or_ge w.length n with h | h
  · have : lastN n w = w := by simp [lastN, Nat.sub_eq_zero_of_le h.le]
    rw [this]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lastN]
    · unfold lastN
      have e1 : (w.drop (w.length - n) ++ [a]).length - n = 1 := by simp; omega
      have e2 : (w ++ [a]).length - n = w.length - n + 1 := by simp; omega
      rw [e1, e2, List.drop_append_of_le_length (by simp; omega), List.drop_drop,
        List.drop_append_of_le_length (by omega)]

/-- **Proposition 16(a).** With `k` actions and `κ^n ≤ ε`, the plans of length at most `n` serve as
nodes of an `ε`-faithful planning graph. It has `1 + k + ⋯ + k^n` nodes, whatever the dimension. -/
theorem history_graph {d : ℕ} [Fintype A] {f : A → (Fin d → ℝ) → (Fin d → ℝ)} {κ ε : ℝ}
    (hf : Contractive f κ) (hε : 0 ≤ ε) {s₀ : Fin d → ℝ} (hs : InCube s₀) {n : ℕ}
    (hn : κ ^ n ≤ ε) :
    ∃ (V : Type u) (_ : Fintype V) (G : Graph A V d) (root : V),
      Faithful G root f s₀ ε ∧
      Fintype.card V = ∑ j ∈ range (n + 1), Fintype.card A ^ j := by
  classical
  let V := Σ m : Fin (n + 1), List.Vector A m
  let mk : (w : List A) → V := fun w =>
    ⟨⟨(lastN n w).length, by rw [lastN_length]; omega⟩, ⟨lastN n w, rfl⟩⟩
  have hmk : ∀ w, (mk w).2.1 = lastN n w := fun _ => rfl
  let G : Graph A V d :=
    { label := fun v => run f s₀ v.2.1
      edge := fun v a u => u = mk (v.2.1 ++ [a])
      total := fun v a => ⟨_, rfl⟩ }
  have inv : ∀ w (u v : V), G.Path u w v → ∀ w₀, u.2.1 = lastN n w₀ → v.2.1 = lastN n (w₀ ++ w) := by
    intro w u v h
    induction h with
    | nil v => intro w₀ h; simpa using h
    | @cons v u t a w e _ ih =>
      intro w₀ h
      have hu : u.2.1 = lastN n (w₀ ++ [a]) := by
        have : u = mk (v.2.1 ++ [a]) := e
        rw [this, hmk, h, lastN_step]
      have := ih (w₀ ++ [a]) hu
      simpa using this
  have contr : ∀ (w : List A) (x y : Fin d → ℝ), InCube x → InCube y → ∀ r, Within r x y →
      Within (κ ^ w.length * r) (run f x w) (run f y w) := by
    intro w
    induction w with
    | nil => intro x y _ _ r h; simpa [run] using h
    | cons a w ih =>
      intro x y hx hy r h
      have := ih _ _ (hf.maps a x hx) (hf.maps a y hy) _ (hf.contracts a x y r hx hy h)
      rw [List.length_cons, pow_succ, mul_assoc]
      exact this
  have cube : ∀ (w : List A) (x : Fin d → ℝ), InCube x → InCube (run f x w) := by
    intro w
    induction w with
    | nil => intro x h; exact h
    | cons a w ih => intro x h; exact ih _ (hf.maps a x h)
  refine ⟨V, inferInstance, G, mk [], ?_, ?_⟩
  · intro w v hp
    have hv := inv w _ v hp [] (hmk [])
    rw [List.nil_append] at hv
    show Within ε (run f s₀ v.2.1) (run f s₀ w)
    rw [hv]
    rcases Nat.lt_or_ge w.length n with h | h
    · have : lastN n w = w := by simp [lastN, Nat.sub_eq_zero_of_le h.le]
      rw [this]; intro i; simpa using hε
    · have hsplit : w = w.take (w.length - n) ++ lastN n w := (List.take_append_drop _ _).symm
      have e : run f s₀ w = run f (run f s₀ (w.take (w.length - n))) (lastN n w) := by
        rw [← run_append_list, ← hsplit]
      rw [e]
      have hy := cube (w.take (w.length - n)) s₀ hs
      have := contr (lastN n w) _ _ hs hy 1 (fun i => by
        rw [abs_le]; constructor <;> linarith [(hs i).1, (hs i).2, (hy i).1, (hy i).2])
      rw [lastN_length, min_eq_left h, mul_one] at this
      exact fun i => (this i).trans hn
  · rw [Fintype.card_sigma]
    simp only [card_vector]
    exact Fin.sum_univ_eq_sum_range (fun j => Fintype.card A ^ j) (n + 1)

/-- The two actions of Proposition 16(b): `x ↦ κx` and `x ↦ κx + (1 - κ)`. -/
def twoActions (κ : ℝ) (b : Bool) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun i => κ * x i + (1 - κ) * (if b then 1 else 0)

theorem two_snoc (κ : ℝ) (w : List Bool) (a : Bool) :
    run (twoActions κ) (fun _ => 0) (w ++ [a]) 0
      = κ * run (twoActions κ) (fun _ => 0) w 0 + (1 - κ) * (if a then 1 else 0) := by
  rw [run_append]; rfl

/-- End states of different plans of length `n` are at least `κ^(n-1) (1 - κ)` apart. -/
theorem two_actions_apart {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 2) (n : ℕ) :
    ∀ w w' : List Bool, w.length = n + 1 → w'.length = n + 1 → w ≠ w' →
      κ ^ n * (1 - κ) ≤ |run (twoActions κ) (fun _ => 0) w 0 - run (twoActions κ) (fun _ => 0) w' 0| := by
  have range : ∀ w : List Bool, 0 ≤ run (twoActions κ) (fun _ => 0) w 0 ∧
      run (twoActions κ) (fun _ => 0) w 0 ≤ 1 - κ ^ w.length := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simp [run]
    | append_singleton w a ih =>
      rw [two_snoc, List.length_append, List.length_singleton, pow_succ]
      have hk : 0 ≤ 1 - κ := by linarith
      generalize run (twoActions κ) (fun _ => 0) w 0 = p at ih ⊢
      have := mul_le_mul_of_nonneg_left ih.2 h0.le
      have := mul_nonneg h0.le ih.1
      cases a <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> constructor <;> nlinarith
  induction n with
  | zero =>
    intro w w' hw hw' hne
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hw
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hw'
    have hk : |1 - κ| = 1 - κ := abs_of_pos (by linarith)
    cases a <;> cases b <;> simp only [ne_eq, not_true_eq_false] at hne <;>
      simp only [run, twoActions, ite_true, Bool.false_eq_true, ite_false, pow_zero, one_mul, mul_zero,
        mul_one, zero_add, zero_sub, sub_zero, abs_neg] <;> exact hk.ge
  | succ n ih =>
    intro w w' hw hw' hne
    obtain ⟨u, a, rfl⟩ := List.eq_nil_or_concat' w |>.resolve_left (by rintro rfl; simp at hw)
    obtain ⟨u', b, rfl⟩ := List.eq_nil_or_concat' w' |>.resolve_left (by rintro rfl; simp at hw')
    have hu : u.length = n + 1 := by simpa using hw
    have hu' : u'.length = n + 1 := by simpa using hw'
    rw [two_snoc, two_snoc]
    set p := run (twoActions κ) (fun _ => 0) u 0 with hp
    set q := run (twoActions κ) (fun _ => 0) u' 0 with hq
    by_cases hab : a = b
    · subst hab
      have hne' : u ≠ u' := fun h => hne (by rw [h])
      have := ih u u' hu hu' hne'
      rw [show κ * p + (1 - κ) * (if a then 1 else 0) - (κ * q + (1 - κ) * (if a then 1 else 0))
          = κ * (p - q) by ring, abs_mul, abs_of_pos h0, pow_succ]
      nlinarith
    · have r1 := range u
      have r2 := range u'
      rw [← hp, hu] at r1
      rw [← hq, hu'] at r2
      have hpow : κ ^ (n + 1) ≤ 1 := pow_le_one₀ h0.le (by linarith)
      have key : κ ^ (n + 1) * (1 - κ) ≤ (1 - κ) - κ * (1 - κ ^ (n + 1)) := by
        nlinarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ 1 - 2 * κ by linarith)]
      have m1 := mul_le_mul_of_nonneg_left r1.2 h0.le
      have m2 := mul_le_mul_of_nonneg_left r2.2 h0.le
      have m3 := mul_nonneg h0.le r1.1
      have m4 := mul_nonneg h0.le r2.1
      rw [le_abs]
      cases a <;> cases b <;> simp at hab
      · right; simp only [ite_true, Bool.false_eq_true, ite_false]; linarith
      · left; simp only [ite_true, Bool.false_eq_true, ite_false]; linarith

/-- **Proposition 16(b).** For `κ ≤ 1/2` and these two actions, every `ε`-faithful planning graph
has at least `2^n` nodes, for every `n ≥ 1` with `κ^(n-1) (1 - κ) > 2ε`. -/
theorem two_actions_lower_bound {V : Type*} [Fintype V] {κ ε : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 2)
    (n : ℕ) (hn : 2 * ε < κ ^ n * (1 - κ)) (G : Graph Bool V 1) (root : V)
    (hG : Faithful G root (twoActions κ) (fun _ => 0) ε) : 2 ^ (n + 1) ≤ Fintype.card V := by
  choose g hg using fun w : List.Vector Bool (n + 1) => G.exists_path root w.1
  have hinj : Function.Injective g := by
    intro w w' h
    by_contra hne
    have h1' := two_actions_apart h0 h1 n w.1 w'.1 w.2 w'.2 fun e => hne (Subtype.ext e)
    have a := abs_le.mp (hG w.1 _ (hg w) 0)
    have b := abs_le.mp (hG w'.1 _ (hg w') 0)
    rw [h] at a
    have : |run (twoActions κ) (fun _ => 0) w.1 0 - run (twoActions κ) (fun _ => 0) w'.1 0|
        ≤ 2 * ε := by
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    linarith
  simpa using Fintype.card_le_of_injective g hinj

end PlanningGraphs
