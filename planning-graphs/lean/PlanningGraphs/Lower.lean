import PlanningGraphs.Basic

/-!
# The lower bounds (Theorems 3 and 7(b))

Both proofs follow the paper. A box `[l v, b v]` encloses the true states behind node `v`.
The volume arguments of the paper are replaced by counting points of a lattice with spacing `η`,
which gives the same bounds.
-/

namespace PlanningGraphs
open Finset

variable {d : ℕ}

/-- The lattice point with index `j`, counted down from the corner `1 - δ`. -/
noncomputable def lat (δ η : ℝ) {N : ℕ} (j : Fin d → Fin N) : Fin d → ℝ :=
  fun i => 1 - δ - (j i : ℕ) * η

theorem lat_pos {δ η : ℝ} (hη : 0 < η) {N : ℕ} (hN : N = ⌈(1 - δ) / η⌉₊) (j : Fin d → Fin N)
    (i : Fin d) : 0 < lat δ η j i ∧ lat δ η j i ≤ 1 - δ := by
  have h : ((j i : ℕ) : ℝ) < (1 - δ) / η := Nat.lt_ceil.mp (hN ▸ (j i).2)
  rw [lt_div_iff₀ hη] at h
  have : (0 : ℝ) ≤ (j i : ℕ) * η := by positivity
  unfold lat
  constructor <;> linarith

/-- Two lattice points just above the same corner are equal. -/
theorem lat_inj {δ η : ℝ} (hη : 0 < η) {N : ℕ} {j k : Fin d → Fin N} {l : Fin d → ℝ}
    (hj : ∀ i, l i ≤ lat δ η j i ∧ lat δ η j i < l i + η)
    (hk : ∀ i, l i ≤ lat δ η k i ∧ lat δ η k i < l i + η) : j = k := by
  funext i
  have h1 := hj i
  have h2 := hk i
  unfold lat at h1 h2
  have a : ((j i : ℕ) : ℝ) < (k i : ℕ) + 1 := by
    by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_right h hη.le]
  have b : ((k i : ℕ) : ℝ) < (j i : ℕ) + 1 := by
    by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_right h hη.le]
  have a' : (j i : ℕ) < (k i : ℕ) + 1 := by exact_mod_cast a
  have b' : (k i : ℕ) < (j i : ℕ) + 1 := by exact_mod_cast b
  exact Fin.ext (by omega)

/-- The key step (inequality (3) of the paper). If `x` lies in the box `[l, b]` and is at least `η`
above the lower corner in some coordinate, one action leads to a box `[l', b']` that contains `x`
again and whose slack `∑ (b' - x)` is at least `κ` times the old slack plus `(1 - κ) δ`. -/
theorem key_step {κ δ η : ℝ} (h0 : 0 < κ) (h1 : κ < 1) (hδ : 0 < δ) (hη : κ * η = δ * (1 - κ))
    {x l b : Fin d → ℝ} (hx : ∀ i, 0 < x i ∧ x i ≤ 1 - δ)
    (hbox : ∀ i, l i ≤ x i ∧ x i ≤ b i) (hI : ∃ i, l i + η ≤ x i) :
    ∃ a : Cube d, ∀ l' b' : Fin d → ℝ,
      (∀ i, l' i ≤ κ * l i + (1 - κ) * a.1 i) → (∀ i, κ * b i + (1 - κ) * a.1 i ≤ b' i) →
      (∀ i, l' i ≤ x i ∧ x i ≤ b' i) ∧
      κ * ∑ i, (b i - x i) + (1 - κ) * δ ≤ ∑ i, (b' i - x i) := by
  classical
  let a : Fin d → ℝ := fun i => if l i + η ≤ x i then x i + δ else x i
  have ha : ∀ i, x i ≤ a i ∧ a i ≤ x i + δ := by
    intro i; simp only [a]; split_ifs <;> constructor <;> linarith
  refine ⟨⟨a, fun i => ⟨by linarith [(ha i).1, (hx i).1], by linarith [(ha i).2, (hx i).2]⟩⟩, ?_⟩
  intro l' b' hl hb
  refine ⟨fun i => ⟨(hl i).trans ?_, le_trans ?_ (hb i)⟩, ?_⟩
  · show κ * l i + (1 - κ) * a i ≤ x i
    simp only [a]
    split_ifs with h
    · nlinarith [mul_le_mul_of_nonneg_left h h0.le]
    · nlinarith [mul_le_mul_of_nonneg_left (hbox i).1 h0.le]
  · show x i ≤ κ * b i + (1 - κ) * a i
    nlinarith [mul_le_mul_of_nonneg_left (hbox i).2 h0.le,
      mul_le_mul_of_nonneg_left (ha i).1 (sub_pos.mpr h1).le]
  · obtain ⟨i₀, hi₀⟩ := hI
    have hs : δ ≤ ∑ i, (a i - x i) := by
      have : a i₀ - x i₀ = δ := by simp only [a, ite_eq_left hi₀]; ring
      rw [← this]
      exact single_le_sum (f := fun i => a i - x i) (fun i _ => by linarith [(ha i).1]) (mem_univ i₀)
    calc κ * ∑ i, (b i - x i) + (1 - κ) * δ
        ≤ κ * ∑ i, (b i - x i) + (1 - κ) * ∑ i, (a i - x i) := by
          have := mul_le_mul_of_nonneg_left hs (sub_pos.mpr h1).le
          linarith
      _ = ∑ i, (κ * b i + (1 - κ) * a i - x i) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, (b' i - x i) := sum_le_sum fun i _ => by have := hb i; simp only at this; linarith

/-- The box enclosing a set of states. -/
noncomputable def lo (S : Set (Fin d → ℝ)) (i : Fin d) : ℝ := sInf ((fun x => x i) '' S)
/-- The upper corner of the box enclosing a set of states. -/
noncomputable def hi (S : Set (Fin d → ℝ)) (i : Fin d) : ℝ := sSup ((fun x => x i) '' S)

section box
variable {S : Set (Fin d → ℝ)} {q : Fin d → ℝ} {ε : ℝ}

theorem bdd (h : ∀ x ∈ S, Within ε q x) (i : Fin d) :
    BddBelow ((fun x => x i) '' S) ∧ BddAbove ((fun x => x i) '' S) := by
  constructor
  · refine ⟨q i - ε, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (abs_le.mp (h x hx i)).2
    simp only; linarith
  · refine ⟨q i + ε, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (abs_le.mp (h x hx i)).1
    simp only; linarith

theorem mem_box (h : ∀ x ∈ S, Within ε q x) {x} (hx : x ∈ S) (i : Fin d) :
    lo S i ≤ x i ∧ x i ≤ hi S i :=
  ⟨csInf_le (bdd h i).1 ⟨x, hx, rfl⟩, le_csSup (bdd h i).2 ⟨x, hx, rfl⟩⟩

theorem box_side (h : ∀ x ∈ S, Within ε q x) (hS : S.Nonempty) (i : Fin d) :
    hi S i - lo S i ≤ 2 * ε := by
  have a : hi S i ≤ q i + ε := csSup_le (hS.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    have := (abs_le.mp (h x hx i)).1
    simp only; linarith)
  have b : q i - ε ≤ lo S i := le_csInf (hS.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    have := (abs_le.mp (h x hx i)).2
    simp only; linarith)
  linarith

/-- The box of the successor contains the image of the box (inclusion (2) of the paper). -/
theorem box_step {κ : ℝ} (h0 : 0 < κ) {S' : Set (Fin d → ℝ)} {q' : Fin d → ℝ}
    (h' : ∀ x ∈ S', Within ε q' x) (hS : S.Nonempty) (a : Cube d)
    (hsub : ∀ x ∈ S, leaky κ a x ∈ S') (i : Fin d) :
    lo S' i ≤ κ * lo S i + (1 - κ) * a.1 i ∧ κ * hi S i + (1 - κ) * a.1 i ≤ hi S' i := by
  constructor
  · have : (lo S' i - (1 - κ) * a.1 i) / κ ≤ lo S i := le_csInf (hS.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      have := (mem_box h' (hsub x hx) i).1
      unfold leaky at this
      simp only
      rw [div_le_iff₀ h0]; linarith)
    rw [div_le_iff₀ h0] at this; linarith
  · have : hi S i ≤ (hi S' i - (1 - κ) * a.1 i) / κ := csSup_le (hS.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      have := (mem_box h' (hsub x hx) i).2
      unfold leaky at this
      simp only
      rw [le_div_iff₀ h0]; linarith)
    rw [le_div_iff₀ h0] at this; linarith

end box

/-- Repeating one action for `n` steps. -/
theorem run_replicate (κ : ℝ) (a : Cube d) (n : ℕ) (s : Fin d → ℝ) (i : Fin d) :
    run (leaky κ) s (List.replicate n a) i = κ ^ n * s i + (1 - κ ^ n) * a.1 i := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ, run, ih]
    unfold leaky; ring

/-- Every interior state can be reached exactly, by holding one action for long enough. -/
theorem reach {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) {s₀ : Fin d → ℝ} (hs : InCube s₀)
    {x : Fin d → ℝ} (hx : ∀ i, 0 < x i ∧ x i < 1) : ∃ w, run (leaky κ) s₀ w = x := by
  have hn : ∀ i, ∃ n : ℕ, κ ^ n < min (x i) (1 - x i) := fun i =>
    exists_pow_lt_of_lt_one (lt_min (hx i).1 (by linarith [(hx i).2])) h1
  choose n hn using hn
  let N := 1 + ∑ i, n i
  have hN : ∀ i, κ ^ N < min (x i) (1 - x i) := fun i =>
    lt_of_le_of_lt (pow_le_pow_of_le_one h0.le h1.le
      (le_trans (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)) (Nat.le_add_left _ _)))
      (hn i)
  have hp : 0 < κ ^ N := pow_pos h0 N
  have hq : 0 < 1 - κ ^ N := by
    have : κ ^ N < 1 := pow_lt_one₀ h0.le h1 (by simp [N])
    linarith
  refine ⟨List.replicate N ⟨fun i => (x i - κ ^ N * s₀ i) / (1 - κ ^ N), fun i => ?_⟩, ?_⟩
  · have := lt_min_iff.mp (hN i)
    have hsi := hs i
    constructor
    · apply div_nonneg _ hq.le
      nlinarith
    · rw [div_le_one hq]
      nlinarith
  · funext i
    rw [run_replicate]
    field_simp
    ring

/-- **Theorem 3.** Every `ε`-faithful planning graph of the leaky-memory model has at least
`(κ (1 - 2dε) / (2dε (1 - κ)))^d` nodes. -/
theorem lower_bound {V : Type*} [Fintype V] {κ ε : ℝ} (hd : 0 < d) (h0 : 0 < κ) (h1 : κ < 1)
    (hε : 0 < ε) (hdε : 2 * d * ε < 1) {s₀ : Fin d → ℝ} (hs : InCube s₀)
    (G : Graph (Cube d) V d) (root : V) (hG : Faithful G root (leaky κ) s₀ ε) :
    (κ * (1 - 2 * d * ε) / (2 * d * ε * (1 - κ))) ^ d ≤ Fintype.card V := by
  classical
  set δ : ℝ := 2 * d * ε with hδdef
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ : 0 < δ := by positivity
  have hκ : 0 < 1 - κ := by linarith
  set η : ℝ := δ * (1 - κ) / κ with hηdef
  have hη : 0 < η := by positivity
  have hκη : κ * η = δ * (1 - κ) := by rw [hηdef]; field_simp
  let S : V → Set (Fin d → ℝ) := fun v => {x | ∃ w, G.Path root w v ∧ run (leaky κ) s₀ w = x}
  have hw : ∀ v, ∀ x ∈ S v, Within ε (G.label v) x := by
    rintro v _ ⟨w, hp, rfl⟩; exact hG w v hp
  -- every point of `(0, 1-δ]^d` lies just above the lower corner of some box
  have cover : ∀ x : Fin d → ℝ, (∀ i, 0 < x i ∧ x i ≤ 1 - δ) →
      ∃ v, ∀ i, lo (S v) i ≤ x i ∧ x i < lo (S v) i + η := by
    intro x hx
    let T : Finset V := univ.filter fun v =>
      (S v).Nonempty ∧ ∀ i, lo (S v) i ≤ x i ∧ x i ≤ hi (S v) i
    have hT : T.Nonempty := by
      obtain ⟨w, hwx⟩ := reach h0 h1 hs (x := x) fun i => ⟨(hx i).1, by linarith [(hx i).2]⟩
      obtain ⟨v, hv⟩ := G.exists_path root w
      have hxv : x ∈ S v := ⟨w, hv, hwx⟩
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, ⟨x, hxv⟩, mem_box (hw v) hxv⟩⟩
    obtain ⟨v, hvT, hmax⟩ := exists_max_image T (fun v => ∑ i, (hi (S v) i - x i)) hT
    obtain ⟨-, hne, hbox⟩ := mem_filter.mp hvT
    refine ⟨v, fun i => ⟨(hbox i).1, ?_⟩⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha⟩ := key_step h0 h1 hδ hκη hx hbox ⟨i, hcon⟩
    obtain ⟨u, hu⟩ := G.total v a
    have hsub : ∀ y ∈ S v, leaky κ a y ∈ S u := by
      rintro _ ⟨w, hp, rfl⟩; exact ⟨w ++ [a], hp.snoc hu, run_append _ _ _ _⟩
    have hst := box_step h0 (hw u) hne a hsub
    obtain ⟨hxu, hsum⟩ := ha _ _ (fun i => (hst i).1) (fun i => (hst i).2)
    have hune : (S u).Nonempty := by
      obtain ⟨y, hy⟩ := hne
      exact ⟨_, hsub y hy⟩
    have huT : u ∈ T := mem_filter.mpr ⟨mem_univ _, hune, hxu⟩
    have hle := hmax u huT
    -- the slack is below `δ`, because it is at most `2ε` in each coordinate and less in one
    have hlt : ∑ k, (hi (S v) k - x k) < δ := by
      have : ∑ k, (hi (S v) k - x k) < ∑ _k : Fin d, 2 * ε :=
        sum_lt_sum (fun k _ => by linarith [box_side (hw v) hne k, (hbox k).1])
          ⟨i, mem_univ i, by linarith [box_side (hw v) hne i]⟩
      simpa [hδdef, mul_comm, mul_left_comm, mul_assoc] using this
    nlinarith
  -- so distinct lattice points need distinct nodes
  set N := ⌈(1 - δ) / η⌉₊ with hN
  have : Nonempty V := ⟨root⟩
  choose! g hg using cover
  have hinj : Function.Injective fun j : Fin d → Fin N => g (lat δ η j) := by
    intro j k hjk
    have hj := hg _ (lat_pos hη hN j)
    have hk := hg _ (lat_pos hη hN k)
    simp only at hjk
    rw [← hjk] at hk
    exact lat_inj hη hj hk
  have hcard : N ^ d ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective _ hinj
  have hbase : κ * (1 - δ) / (δ * (1 - κ)) = (1 - δ) / η := by
    rw [hηdef]; field_simp
  have hnn : 0 ≤ (1 - δ) / η := div_nonneg (by linarith) hη.le
  calc (κ * (1 - δ) / (δ * (1 - κ))) ^ d = ((1 - δ) / η) ^ d := by rw [hbase]
    _ ≤ (N : ℝ) ^ d := pow_le_pow_left₀ hnn (Nat.le_ceil _) d
    _ ≤ Fintype.card V := by exact_mod_cast hcard

/-- The guaranteed slack at a lattice point after `t` steps. `C s` says that the point lies just
above the lower corner of some box at step `s`. -/
noncomputable def slack (κ δ : ℝ) (C : ℕ → Prop) [DecidablePred C] : ℕ → ℝ
  | 0 => 0
  | t + 1 => κ * slack κ δ C t + if C t then 0 else (1 - κ) * δ

/-- **Theorem 7(b).** With an observation every `H` steps, the leaky-memory model needs at least
`(1/2) (κ (1 - κ^H - 4dε) / (4dε (1 - κ)))^d` nodes. -/
theorem replan_lower_bound {V : Type*} [Fintype V] {κ ε : ℝ} {H : ℕ} (hd : 0 < d) (h0 : 0 < κ)
    (h1 : κ < 1) (hε : 0 < ε) (hdε : 4 * d * ε < 1 - κ ^ H)
    (G : Graph (Cube d) V d) (ℓ : Cube d → V) (hG : ReplanFaithful G ℓ (leaky κ) H ε) :
    1 / 2 * (κ * (1 - κ ^ H - 4 * d * ε) / (4 * d * ε * (1 - κ))) ^ d ≤ Fintype.card V := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ : 0 < 1 - κ := by linarith
  have h4 : 0 < 4 * d * ε := by positivity
  have hP : 0 < 1 - κ ^ H := h4.trans hdε
  set δ : ℝ := 4 * d * ε / (1 - κ ^ H) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [hδdef, div_lt_one hP]; exact hdε
  have hδP : (1 - κ ^ H) * δ = 4 * d * ε := by rw [hδdef]; field_simp
  set η : ℝ := δ * (1 - κ) / κ with hηdef
  have hη : 0 < η := by positivity
  have hκη : κ * η = δ * (1 - κ) := by rw [hηdef]; field_simp
  let S : ℕ → V → Set (Fin d → ℝ) := fun t v =>
    {y | ∃ (x : Cube d) (w : List (Cube d)), w.length = t ∧ G.Path (ℓ x) w v ∧
      run (leaky κ) x.1 w = y}
  have hw : ∀ t ≤ H, ∀ v, ∀ y ∈ S t v, Within ε (G.label v) y := by
    rintro t ht v _ ⟨x, w, hl, hp, rfl⟩
    exact hG x w v (hl ▸ ht) hp
  have hstep : ∀ t v a u, G.edge v a u → ∀ y ∈ S t v, leaky κ a y ∈ S (t + 1) u := by
    rintro t v a u hu _ ⟨x, w, hl, hp, rfl⟩
    exact ⟨x, w ++ [a], by simp [hl], hp.snoc hu, run_append _ _ _ _⟩
  let near : ℕ → (Fin d → ℝ) → Prop := fun t x =>
    ∃ v, ∀ i, lo (S t v) i ≤ x i ∧ x i < lo (S t v) i + η
  -- some box at step `t` contains `x` with at least the guaranteed slack
  have grow : ∀ x : Fin d → ℝ, (∀ i, 0 < x i ∧ x i ≤ 1 - δ) → ∀ t ≤ H,
      ∃ v, (S t v).Nonempty ∧ (∀ i, lo (S t v) i ≤ x i ∧ x i ≤ hi (S t v) i) ∧
        slack κ δ (fun s => near s x) t ≤ ∑ i, (hi (S t v) i - x i) := by
    intro x hx t
    have hxc : InCube x := fun i => ⟨(hx i).1.le, by linarith [(hx i).2]⟩
    induction t with
    | zero =>
      intro _
      have hm : x ∈ S 0 (ℓ ⟨x, hxc⟩) := ⟨⟨x, hxc⟩, [], rfl, .nil _, rfl⟩
      have hb := mem_box (hw 0 (Nat.zero_le _) _) hm
      exact ⟨_, ⟨x, hm⟩, hb, sum_nonneg fun i _ => by linarith [(hb i).2]⟩
    | succ t ih =>
      intro ht
      obtain ⟨v, hne, hbox, hsl⟩ := ih (by omega)
      by_cases hn : near t x
      · -- hold the state
        obtain ⟨u, hu⟩ := G.total v ⟨x, hxc⟩
        have hsub := hstep t v _ u hu
        have hst := box_step h0 (hw _ ht u) hne _ hsub
        simp only at hst
        refine ⟨u, ?_, fun i => ?_, ?_⟩
        · obtain ⟨y, hy⟩ := hne
          exact ⟨_, hsub y hy⟩
        · constructor
          · nlinarith [(hst i).1, mul_le_mul_of_nonneg_left (hbox i).1 h0.le]
          · nlinarith [(hst i).2, mul_le_mul_of_nonneg_left (hbox i).2 h0.le]
        · have e : slack κ δ (fun s => near s x) (t + 1) = κ * slack κ δ (fun s => near s x) t := by
            simp [slack, hn]
          rw [e]
          calc κ * slack κ δ (fun s => near s x) t ≤ κ * ∑ i, (hi (S t v) i - x i) :=
                mul_le_mul_of_nonneg_left hsl h0.le
            _ = ∑ i, κ * (hi (S t v) i - x i) := mul_sum _ _ _
            _ ≤ _ := sum_le_sum fun i _ => by linarith [(hst i).2]
      · -- push up in the coordinates that are not near the lower corner
        have hI : ∃ i, lo (S t v) i + η ≤ x i := by
          by_contra hc
          push Not at hc
          exact hn ⟨v, fun i => ⟨(hbox i).1, hc i⟩⟩
        obtain ⟨a, ha⟩ := key_step h0 h1 hδ hκη hx hbox hI
        obtain ⟨u, hu⟩ := G.total v a
        have hsub := hstep t v _ u hu
        have hst := box_step h0 (hw _ ht u) hne _ hsub
        obtain ⟨hxu, hsum⟩ := ha _ _ (fun i => (hst i).1) (fun i => (hst i).2)
        refine ⟨u, ?_, hxu, ?_⟩
        · obtain ⟨y, hy⟩ := hne
          exact ⟨_, hsub y hy⟩
        · have e : slack κ δ (fun s => near s x) (t + 1)
              = κ * slack κ δ (fun s => near s x) t + (1 - κ) * δ := by
            simp [slack, hn]
          rw [e]
          linarith [mul_le_mul_of_nonneg_left hsl h0.le]
  -- sum over the lattice
  set N := ⌈(1 - δ) / η⌉₊ with hN
  have : Nonempty V := ⟨ℓ ⟨fun _ => 0, fun _ => ⟨le_refl _, zero_le_one⟩⟩⟩
  let K : ℝ := Fintype.card (Fin d → Fin N)
  let m : ℝ := Fintype.card V
  have hnear : ∀ t, ((univ.filter fun j : Fin d → Fin N => near t (lat δ η j)).card : ℝ) ≤ m := by
    intro t
    have : (univ.filter fun j : Fin d → Fin N => near t (lat δ η j)).card
        ≤ (univ : Finset V).card := by
      have hch : ∀ j : Fin d → Fin N, ∃ v, near t (lat δ η j) →
          ∀ i, lo (S t v) i ≤ lat δ η j i ∧ lat δ η j i < lo (S t v) i + η := by
        intro j
        by_cases h : near t (lat δ η j)
        · obtain ⟨v, hv⟩ := h
          exact ⟨v, fun _ => hv⟩
        · exact ⟨Classical.arbitrary V, fun h' => absurd h' h⟩
      choose g hg using hch
      refine card_le_card_of_injOn g (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
      intro j hj k hk hjk
      have hj' := hg j (mem_filter.mp (mem_coe.mp hj)).2
      have hk' := hg k (mem_filter.mp (mem_coe.mp hk)).2
      rw [← hjk] at hk'
      exact lat_inj hη hj' hk'
    rw [card_univ] at this
    show _ ≤ (Fintype.card V : ℝ)
    exact_mod_cast this
  have total : ∀ t, (1 - κ ^ t) * δ * (K - m)
      ≤ ∑ j : Fin d → Fin N, slack κ δ (fun s => near s (lat δ η j)) t := by
    intro t
    induction t with
    | zero => simp [slack]
    | succ t ih =>
      have e : ∑ j : Fin d → Fin N, slack κ δ (fun s => near s (lat δ η j)) (t + 1)
          = κ * ∑ j : Fin d → Fin N, slack κ δ (fun s => near s (lat δ η j)) t
            + (1 - κ) * δ * (K - (univ.filter fun j : Fin d → Fin N => near t (lat δ η j)).card) := by
        simp only [slack]
        rw [sum_add_distrib, ← mul_sum]
        congr 1
        have : ∀ j : Fin d → Fin N, (if near t (lat δ η j) then (0 : ℝ) else (1 - κ) * δ)
            = (1 - κ) * δ - (1 - κ) * δ * (if near t (lat δ η j) then 1 else 0) := by
          intro j; split_ifs <;> ring
        simp only [this]
        rw [sum_sub_distrib, ← mul_sum (a := (1 - κ) * δ) (f := fun j : Fin d → Fin N =>
          if near t (lat δ η j) then (1 : ℝ) else 0), sum_boole, sum_const, nsmul_eq_mul, card_univ]
        ring
      rw [e]
      have p1 : 0 ≤ (1 - κ) * δ := by positivity
      have := mul_le_mul_of_nonneg_left ih h0.le
      have := mul_le_mul_of_nonneg_left (hnear t) p1
      rw [pow_succ]
      nlinarith
  have upper : ∑ j : Fin d → Fin N, slack κ δ (fun s => near s (lat δ η j)) H ≤ K * (2 * d * ε) := by
    have : ∀ j ∈ (univ : Finset (Fin d → Fin N)),
        slack κ δ (fun s => near s (lat δ η j)) H ≤ 2 * d * ε := by
      intro j _
      obtain ⟨v, hne, hbox, hsl⟩ := grow _ (lat_pos hη hN j) H le_rfl
      refine hsl.trans ?_
      calc ∑ i, (hi (S H v) i - lat δ η j i) ≤ ∑ _i : Fin d, 2 * ε :=
            sum_le_sum fun i _ => by linarith [box_side (hw H le_rfl v) hne i, (hbox i).1]
        _ = 2 * d * ε := by simp; ring
    calc _ ≤ ∑ _j : Fin d → Fin N, 2 * d * ε := sum_le_sum this
      _ = K * (2 * d * ε) := by simp [K]
  have hKm : K ≤ 2 * m := by
    have h := (total H).trans upper
    rw [hδP] at h
    have h' : (2 * d * ε) * (2 * (K - m)) ≤ (2 * d * ε) * K := by linarith
    have := le_of_mul_le_mul_left h' (by positivity)
    linarith
  have hbase : κ * (1 - κ ^ H - 4 * d * ε) / (4 * d * ε * (1 - κ)) = (1 - δ) / η := by
    rw [hηdef, hδdef]
    field_simp
  have hnn : 0 ≤ (1 - δ) / η := div_nonneg (by linarith) hη.le
  have hK : ((1 - δ) / η) ^ d ≤ K := by
    have : K = (N : ℝ) ^ d := by simp [K]
    rw [this]
    exact pow_le_pow_left₀ hnn (Nat.le_ceil _) d
  rw [hbase]
  show _ ≤ m
  linarith

end PlanningGraphs
