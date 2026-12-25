import PlanningGraphs.OneDim

/-!
# The connection to approximate counting (Proposition 11)

Wang's lower bound (arXiv:2406.12149, Corollary 4.7) is not proved here. It appears as the
hypothesis `WangBound`, and the proposition shows what follows from it.
-/

namespace PlanningGraphs
open Finset

universe u

/-- A machine that may change its rule `τ t` with the time `t` reads symbols one at a time. -/
def read {V : Type*} {k : ℕ} (τ : ℕ → V → Fin k → V) : ℕ → V → List (Fin k) → V
  | _, v, [] => v
  | t, v, a :: z => read τ (t + 1) (τ t v a) z

/-- Wang's bound for `k` counters and `n` symbols: a machine that reports every count within
`n / (3(k-1))` after reading any `n` symbols has at least `n^(k-1) / (k! 3^k)` states. (Wang bounds
the number of states in use at one time, which is at most the number of all states.) -/
def WangBound (k n : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (start : V) (τ : ℕ → V → Fin k → V) (est : V → Fin k → ℝ),
    (∀ z : List (Fin k), z.length = n → ∀ i,
      |est (read τ 0 start z) i - (z.count i : ℝ)| ≤ n / (3 * ((k : ℝ) - 1))) →
    (n : ℝ) ^ (k - 1) / (k.factorial * 3 ^ k) ≤ Fintype.card V

theorem pow_ge_quarter {κ : ℝ} (h : 1 / 2 ≤ κ) (h1 : κ < 1) {n : ℕ} (hn : n * (1 - κ) ≤ 1) :
    1 / 4 ≤ κ ^ n := by
  have bern : ∀ m : ℕ, 1 - m * (1 - κ) ≤ κ ^ m := fun m => by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 - κ) by linarith) m
    rw [show 1 + -(1 - κ) = κ by ring] at this
    linarith
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · have b := bern m
    push_cast at hn
    have : 1 / 2 ≤ κ ^ m := by linarith
    rw [two_mul, pow_add]; nlinarith
  · have b := bern m
    push_cast at hn
    have : 1 - κ / 2 ≤ κ ^ m := by linarith
    have hsq : (1 - κ / 2) * (1 - κ / 2) ≤ κ ^ m * κ ^ m :=
      mul_self_le_mul_self (by linarith) this
    rw [pow_succ, two_mul, pow_add]
    have := mul_le_mul_of_nonneg_right hsq (show 0 ≤ κ by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1.le),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1.le)) (show 0 ≤ κ by linarith)]

theorem sum_count {k : ℕ} (z : List (Fin k)) : ∑ i, z.count i = z.length := by
  induction z with
  | nil => simp
  | cons a z ih => simp [List.count_cons, sum_add_distrib, ih]

variable {d : ℕ}

/-- The reduction. Suppose that from every point `b` of `(0,1/2]^d` the graph has a node from which
it follows all plans of length at most `n`. -/
theorem counting_core {V : Type u} [Fintype V] {κ ε : ℝ} {n : ℕ} (hd : 0 < d) (hκ : 1 / 2 ≤ κ)
    (h1 : κ < 1) (hε : 0 < ε) (hn0 : 0 < n) (hn : n * (1 - κ) ≤ 1)
    (hsmall : 28 * d ^ 2 * ε ≤ (1 - κ) * n) (G : Graph (Cube d) V d)
    (start : ∀ b : Fin d → ℝ, (∀ i, 0 < b i ∧ b i ≤ 1 / 2) → ∃ v₀, ∀ w v, w.length ≤ n →
      G.Path v₀ w v → Within ε (G.label v) (run (leaky κ) b w))
    (wang : WangBound.{u} (d + 1) n) :
    (n / ε) ^ d / ((28 * d ^ 2) ^ d * ((d + 1).factorial * 3 ^ (d + 1))) ≤ Fintype.card V := by
  classical
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have h0 : 0 < κ := by linarith
  have hκ' : 0 < 1 - κ := by linarith
  set U : ℝ := 12 * d ^ 2 * ε / ((1 - κ) * n) with hU
  have hU0 : 0 < U := by positivity
  have hU1 : U ≤ 1 / 2 := by
    rw [hU, div_le_iff₀ (by positivity)]; nlinarith [mul_pos (pow_pos (show (0:ℝ) < d by linarith) 2) hε]
  have hW : (1 - κ) * n * U = 12 * d ^ 2 * ε := by rw [hU]; field_simp
  set sp : ℝ := 14 * d ^ 2 * ε with hsp
  have hsp0 : 0 < sp := by positivity
  set M := ⌈1 / (2 * sp)⌉₊ with hM
  -- the base points
  let B : (Fin d → Fin M) → Fin d → ℝ := fun j i => 1 / 2 - (j i : ℕ) * sp
  have hB : ∀ j i, 0 < B j i ∧ B j i ≤ 1 / 2 := by
    intro j i
    have h : ((j i : ℕ) : ℝ) < 1 / (2 * sp) := Nat.lt_ceil.mp (hM ▸ (j i).2)
    rw [lt_div_iff₀ (by positivity)] at h
    have : (0 : ℝ) ≤ (j i : ℕ) * sp := by positivity
    constructor <;> simp only [B] <;> linarith
  choose st hst using fun j => start (B j) (hB j)
  choose step hstep using G.total
  -- the action for symbol `a` at time `t`: raise coordinate `a` by `κ^(t+1) U`
  let act : (Fin d → Fin M) → ℕ → Fin (d + 1) → Cube d := fun j t a =>
    ⟨fun i => B j i + if a = i.castSucc then κ ^ (t + 1) * U else 0, fun i => by
      have hb := hB j i
      have hp : κ ^ (t + 1) ≤ 1 := pow_le_one₀ h0.le h1.le
      have hp' : 0 ≤ κ ^ (t + 1) := pow_nonneg h0.le _
      show 0 ≤ B j i + (if a = i.castSucc then κ ^ (t + 1) * U else 0) ∧
        B j i + (if a = i.castSucc then κ ^ (t + 1) * U else 0) ≤ 1
      split_ifs
      · constructor <;> nlinarith
      · constructor <;> linarith⟩
  let τ : (Fin d → Fin M) → ℕ → V → Fin (d + 1) → V := fun j t v a => step v (act j t a)
  let word : (Fin d → Fin M) → ℕ → List (Fin (d + 1)) → List (Cube d) := fun j =>
    fun t z => List.rec (motive := fun _ => ℕ → List (Cube d)) (fun _ => [])
      (fun a _ ih t => act j t a :: ih (t + 1)) z t
  have word_len : ∀ j z t, (word j t z).length = z.length := by
    intro j z
    induction z with
    | nil => intro t; rfl
    | cons a z ih => intro t; exact congrArg Nat.succ (ih (t + 1))
  have word_path : ∀ j z t v, G.Path v (word j t z) (read (τ j) t v z) := by
    intro j z
    induction z with
    | nil => intro t v; exact .nil v
    | cons a z ih => intro t v; exact .cons (hstep _ _) (ih (t + 1) _)
  -- the growing weights cancel the forgetting: the state is an exact counter
  have word_run : ∀ j z t (c : Fin d → ℝ),
      run (leaky κ) (fun i => B j i + (1 - κ) * κ ^ t * U * c i) (word j t z)
        = fun i => B j i + (1 - κ) * κ ^ (t + z.length) * U * (c i + z.count i.castSucc) := by
    intro j z
    induction z with
    | nil => intro t c; funext i; simp [word, run]
    | cons a z ih =>
      intro t c
      have e : leaky κ (act j t a) (fun i => B j i + (1 - κ) * κ ^ t * U * c i)
          = fun i => B j i + (1 - κ) * κ ^ (t + 1) * U * (c i + if a = i.castSucc then 1 else 0) := by
        funext i
        simp only [leaky, act]
        split_ifs <;> rw [pow_succ] <;> ring
      show run (leaky κ) (leaky κ (act j t a) _) (word j (t + 1) z) = _
      rw [e, ih]
      funext i
      rw [List.length_cons, List.count_cons, show t + 1 + z.length = t + (z.length + 1) by omega]
      push_cast
      simp only [beq_iff_eq]
      ring
  have state : ∀ j (z : List (Fin (d + 1))), z.length ≤ n → ∀ i,
      |G.label (read (τ j) 0 (st j) z) i
        - (B j i + (1 - κ) * κ ^ z.length * U * z.count i.castSucc)| ≤ ε := by
    intro j z hz i
    have := hst j _ _ (by rw [word_len]; exact hz) (word_path j z 0 (st j)) i
    have e := word_run j z 0 (fun _ => 0)
    simp only [mul_zero, add_zero, zero_add] at e
    rw [e] at this
    exact this
  -- the nodes used from base point `j`
  let S : (Fin d → Fin M) → Set V := fun j => {v | ∃ z, z.length ≤ n ∧ read (τ j) 0 (st j) z = v}
  have read_append : ∀ j (y z : List (Fin (d + 1))) t v,
      read (τ j) t v (y ++ z) = read (τ j) (t + y.length) (read (τ j) t v y) z := by
    intro j y
    induction y with
    | nil => intro z t v; rfl
    | cons a y ih =>
      intro z t v
      show read (τ j) (t + 1) _ (y ++ z) = _
      rw [ih, List.length_cons, show t + 1 + y.length = t + (y.length + 1) by omega]
      rfl
  -- each set is a machine for approximate counting
  have hcount : ∀ j, (n : ℝ) ^ d / ((d + 1).factorial * 3 ^ (d + 1)) ≤ Fintype.card (S j) := by
    intro j
    have s0 : st j ∈ S j := ⟨[], Nat.zero_le _, rfl⟩
    let τ' : ℕ → S j → Fin (d + 1) → S j := fun t v a =>
      if h : τ j t v.1 a ∈ S j then ⟨_, h⟩ else ⟨st j, s0⟩
    have agree : ∀ (z y : List (Fin (d + 1))) (v : S j), (y ++ z).length ≤ n →
        v.1 = read (τ j) 0 (st j) y →
        (read τ' y.length v z).1 = read (τ j) 0 (st j) (y ++ z) := by
      intro z
      induction z with
      | nil => intro y v _ hv; simpa [read] using hv
      | cons a z ih =>
        intro y v hl hv
        have e : τ j y.length v.1 a = read (τ j) 0 (st j) (y ++ [a]) := by
          rw [read_append, Nat.zero_add, ← hv]; rfl
        have hm : τ j y.length v.1 a ∈ S j :=
          ⟨y ++ [a], by simp at hl ⊢; omega, e.symm⟩
        have e' : τ' y.length v a = ⟨_, hm⟩ := dite_eq_left hm
        have := ih (y ++ [a]) ⟨_, hm⟩ (by simpa using hl) e
        rw [List.append_assoc, List.length_append] at this
        show (read τ' (y.length + 1) (τ' y.length v a) z).1 = _
        rw [e']
        exact this
    let D : ℝ := (1 - κ) * κ ^ n * U
    have hD : 0 < D := by positivity
    have hDq : ε ≤ n / (3 * d ^ 2) * D := by
      have q := pow_ge_quarter hκ h1 hn
      have : n / (3 * (d : ℝ) ^ 2) * D = 4 * ε * κ ^ n := by
        have : n / (3 * (d : ℝ) ^ 2) * D = ((1 - κ) * n * U) * κ ^ n / (3 * d ^ 2) := by
          simp only [D]; ring
        rw [this, hW]; field_simp; ring
      rw [this]; nlinarith
    let e₀ : V → Fin d → ℝ := fun v i => (G.label v i - B j i) / D
    let est : S j → Fin (d + 1) → ℝ := fun v => Fin.lastCases (n - ∑ i, e₀ v.1 i) (e₀ v.1)
    have := wang (S j) ⟨st j, s0⟩ τ' est (by
      intro z hz
      have hr : (read τ' 0 ⟨st j, s0⟩ z).1 = read (τ j) 0 (st j) z :=
        agree z [] ⟨st j, s0⟩ (by simp [hz]) rfl
      have hfirst : ∀ i : Fin d, |e₀ (read τ' 0 ⟨st j, s0⟩ z).1 i - z.count i.castSucc|
          ≤ n / (3 * d ^ 2) := by
        intro i
        have hs := state j z hz.le i
        rw [hz] at hs
        rw [hr]
        have : e₀ (read (τ j) 0 (st j) z) i - z.count i.castSucc
            = (G.label (read (τ j) 0 (st j) z) i - (B j i + D * z.count i.castSucc)) / D := by
          simp only [e₀]; field_simp; ring
        rw [this, abs_div, abs_of_pos hD, div_le_iff₀ hD]
        exact hs.trans hDq
      have hk : (((d + 1 : ℕ) : ℝ) - 1) = d := by push_cast; ring
      rw [hk]
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [est, Fin.lastCases_last]
        have hc : (z.count (Fin.last d) : ℝ) = n - ∑ i : Fin d, (z.count i.castSucc : ℝ) := by
          have := sum_count z
          rw [Fin.sum_univ_castSucc, hz] at this
          have : (∑ i : Fin d, (z.count i.castSucc : ℝ)) + z.count (Fin.last d) = n := by
            exact_mod_cast this
          linarith
        rw [hc, show (n - ∑ i, e₀ (read τ' 0 ⟨st j, s0⟩ z).1 i)
            - (n - ∑ i : Fin d, (z.count i.castSucc : ℝ))
            = -∑ i, (e₀ (read τ' 0 ⟨st j, s0⟩ z).1 i - z.count i.castSucc) by
          rw [sum_sub_distrib]; ring, abs_neg]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hfirst i).trans ?_)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        apply le_of_eq; field_simp
      · simp only [est, Fin.lastCases_castSucc]
        refine (hfirst i).trans ?_
        apply div_le_div_of_nonneg_left hnR.le (by positivity)
        nlinarith)
    simpa using this
  -- different base points use different nodes
  have hdisj : ∀ j j' v, v ∈ S j → v ∈ S j' → j = j' := by
    have dev : ∀ (z : List (Fin (d + 1))) (i : Fin d), z.length ≤ n →
        0 ≤ (1 - κ) * κ ^ z.length * U * z.count i.castSucc ∧
        (1 - κ) * κ ^ z.length * U * z.count i.castSucc < 12 * d ^ 2 * ε := by
      intro z i hz
      refine ⟨by positivity, ?_⟩
      rw [← hW]
      have c3 : κ ^ z.length * z.count i.castSucc < n := by
        rcases Nat.eq_zero_or_pos z.length with h | h
        · rw [List.length_eq_zero_iff.mp h]; simpa using hn0
        · have c1 : (z.count i.castSucc : ℝ) ≤ n := by
            exact_mod_cast (List.count_le_length).trans hz
          have c2 : κ ^ z.length < 1 := pow_lt_one₀ h0.le h1 (by omega)
          have c5 : 0 < κ ^ z.length := pow_pos h0 _
          nlinarith
      have c4 : 0 < (1 - κ) * U := by positivity
      nlinarith [mul_lt_mul_of_pos_left c3 c4]
    rintro j j' v ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    funext i
    have a := abs_le.mp (state j z hz i)
    have b := abs_le.mp (state j' z' hz' i)
    rw [he] at b
    have da := dev z i hz
    have db := dev z' i hz'
    -- the windows are `[B, B + 12d²ε)` and the spacing is `14d²ε`
    have close : |B j i - B j' i| < sp := by
      have : 12 * d ^ 2 * ε + 2 * ε ≤ sp := by rw [hsp]; nlinarith
      rw [abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2, da.1, da.2, db.1, db.2]
    have e : B j i - B j' i = (((j' i : ℕ) : ℝ) - (j i : ℕ)) * sp := by simp only [B]; ring
    rw [e, abs_mul, abs_of_pos hsp0] at close
    have hlt : |((j' i : ℕ) : ℝ) - (j i : ℕ)| < 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    rw [abs_lt] at hlt
    have l1 : (j' i : ℕ) < (j i : ℕ) + 1 := by
      have : ((j' i : ℕ) : ℝ) < (j i : ℕ) + 1 := by linarith [hlt.2]
      exact_mod_cast this
    have l2 : (j i : ℕ) < (j' i : ℕ) + 1 := by
      have : ((j i : ℕ) : ℝ) < (j' i : ℕ) + 1 := by linarith [hlt.1]
      exact_mod_cast this
    exact Fin.ext (by omega)
  have hsum : ∑ j, Fintype.card (S j) ≤ Fintype.card V := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun x : Σ j, S j => x.2.1) ?_
    rintro ⟨j, v, hv⟩ ⟨j', v', hv'⟩ h
    simp only at h
    subst h
    obtain rfl := hdisj j j' v hv hv'
    rfl
  set Q : ℝ := (n : ℝ) ^ d / ((d + 1).factorial * 3 ^ (d + 1)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hMd : (1 / (28 * d ^ 2 * ε)) ^ d ≤ (M : ℝ) ^ d := by
    refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) (Nat.le_ceil _)) d
    rw [hsp]; congr 1; ring
  calc (n / ε) ^ d / ((28 * d ^ 2) ^ d * ((d + 1).factorial * 3 ^ (d + 1)))
      = (1 / (28 * d ^ 2 * ε)) ^ d * Q := by
        rw [hQ]; simp only [div_pow, mul_pow, one_pow]; field_simp
    _ ≤ (M : ℝ) ^ d * Q := mul_le_mul_of_nonneg_right hMd hQ0
    _ = ∑ _j : Fin d → Fin M, Q := by simp
    _ ≤ ∑ j, (Fintype.card (S j) : ℝ) := sum_le_sum fun j _ => hcount j
    _ ≤ Fintype.card V := by exact_mod_cast hsum

/-- **Proposition 11, planning graphs.** Take `n = ⌊1/(1-κ)⌋`. Wang's bound applies when
`n ≥ 3(d+1)`. -/
theorem counting_planning {V : Type u} [Fintype V] {κ ε : ℝ} {n : ℕ} (hd : 0 < d)
    (hκ : 1 / 2 ≤ κ) (h1 : κ < 1) (hε : 0 < ε) (hn0 : 0 < n) (hn : n * (1 - κ) ≤ 1)
    (hsmall : 28 * d ^ 2 * ε ≤ (1 - κ) * n) {s₀ : Fin d → ℝ} (hs : InCube s₀)
    (G : Graph (Cube d) V d) (root : V) (hG : Faithful G root (leaky κ) s₀ ε)
    (wang : WangBound.{u} (d + 1) n) :
    (n / ε) ^ d / ((28 * d ^ 2) ^ d * ((d + 1).factorial * 3 ^ (d + 1))) ≤ Fintype.card V := by
  refine counting_core hd hκ h1 hε hn0 hn hsmall G (fun b hb => ?_) wang
  obtain ⟨w₀, hw₀⟩ := reach (by linarith) h1 hs (x := b) fun i => ⟨(hb i).1, by linarith [(hb i).2]⟩
  obtain ⟨v₀, hv₀⟩ := G.exists_path root w₀
  refine ⟨v₀, fun w v _ hp => ?_⟩
  have := hG (w₀ ++ w) v (hv₀.append hp)
  rwa [run_append_list, hw₀] at this

/-- **Proposition 11, replanning graphs.** Take `n = min H ⌊1/(1-κ)⌋`. -/
theorem counting_replanning {V : Type u} [Fintype V] {κ ε : ℝ} {n H : ℕ} (hd : 0 < d)
    (hκ : 1 / 2 ≤ κ) (h1 : κ < 1) (hε : 0 < ε) (hn0 : 0 < n) (hnH : n ≤ H) (hn : n * (1 - κ) ≤ 1)
    (hsmall : 28 * d ^ 2 * ε ≤ (1 - κ) * n)
    (G : Graph (Cube d) V d) (ℓ : Cube d → V) (hG : ReplanFaithful G ℓ (leaky κ) H ε)
    (wang : WangBound.{u} (d + 1) n) :
    (n / ε) ^ d / ((28 * d ^ 2) ^ d * ((d + 1).factorial * 3 ^ (d + 1))) ≤ Fintype.card V := by
  refine counting_core hd hκ h1 hε hn0 hn hsmall G (fun b hb => ?_) wang
  exact ⟨ℓ ⟨b, fun i => ⟨(hb i).1.le, by linarith [(hb i).2]⟩⟩, fun w v hl hp =>
    hG _ w v (hl.trans hnH) hp⟩

end PlanningGraphs
