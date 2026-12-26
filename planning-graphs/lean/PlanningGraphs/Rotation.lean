import PlanningGraphs.Imports
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# When nothing is forgotten (Proposition 14)

The disc is a disc in `ℂ`, and the only action multiplies by `r` with `|r| = 1`. `Complex.normSq z`
is the square of the Euclidean length of `z`.
-/

namespace PlanningGraphs
open Finset Complex

/-- **Proposition 14.** Let the only action be a rotation `z ↦ r z` that is not of finite order,
that is, by an angle that is not a rational multiple of `π`. If the start `s` has length more than
`ε`, no finite graph (nodes `V`, edges `edge`, labels `q`) follows the state within `ε` forever. -/
theorem no_finite_graph {V : Type*} [Finite V] {r s : ℂ} {ε : ℝ} (hr : normSq r = 1)
    (hirr : ∀ p : ℕ, 0 < p → r ^ p ≠ 1) (hs : ε ^ 2 < normSq s)
    (edge : V → V → Prop) (total : ∀ v, ∃ u, edge v u) (root : V) (q : V → ℂ) :
    ¬ ∀ path : ℕ → V, path 0 = root → (∀ n, edge (path n) (path (n + 1))) →
      ∀ n, normSq (q (path n) - r ^ n * s) ≤ ε ^ 2 := by
  intro H
  choose step hstep using total
  let node : ℕ → V := fun n => Nat.rec root (fun _ v => step v) n
  have h := H node rfl fun n => hstep (node n)
  -- some node is visited at the times `a + j p` for all `j`
  obtain ⟨a, b, hab, hnode⟩ : ∃ a b, a < b ∧ node a = node b := by
    obtain ⟨a, b, hne, e⟩ := _root_.Finite.exists_ne_map_eq_of_infinite node
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, e⟩
    · exact ⟨b, a, h, e.symm⟩
  have shift : ∀ k, node (a + k) = node (b + k) := by
    intro k
    induction k with
    | zero => exact hnode
    | succ k ih => exact congrArg step ih
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have per : ∀ j, node (a + j * (p + 1)) = node a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := shift (j * (p + 1))
      rw [← ih, this, show a + (j + 1) * (p + 1) = a + p + 1 + j * (p + 1) by ring]
  set R := r ^ (p + 1) with hR
  have hR1 : R - 1 ≠ 0 := sub_ne_zero.mpr (hirr _ (Nat.succ_pos p))
  have hpow : ∀ n, normSq (r ^ n) = 1 := fun n => by rw [map_pow, hr, one_pow]
  have hRpow : ∀ n, normSq (R ^ n) = 1 := fun n => by rw [hR, ← pow_mul]; exact hpow _
  set z := r ^ a * s with hz
  set c := q (node a) with hc
  have hw : ∀ j, normSq (c - R ^ j * z) ≤ ε ^ 2 := by
    intro j
    have := h (a + j * (p + 1))
    rw [per j] at this
    have e : r ^ (a + j * (p + 1)) * s = R ^ j * z := by
      rw [hR, hz, ← pow_mul, pow_add, mul_comm (p + 1) j]; ring
    rwa [e] at this
  have hzs : normSq z = normSq s := by rw [hz, normSq_mul, hpow, one_mul]
  -- the partial sums of `R^j z` stay bounded
  let W : ℕ → ℂ := fun J => ∑ j ∈ range J, R ^ j * z
  have hW : ∀ J, (R - 1) * W J = (R ^ J - 1) * z := by
    intro J
    induction J with
    | zero => simp [W]
    | succ J ih =>
      have : W (J + 1) = W J + R ^ J * z := sum_range_succ _ _
      rw [this, mul_add, ih, pow_succ]; ring
  have hpos : 0 < normSq (R - 1) := normSq_pos.mpr hR1
  have hWb : ∀ J, normSq (W J) ≤ 4 * normSq s / normSq (R - 1) := by
    intro J
    rw [le_div_iff₀ hpos, mul_comm, ← normSq_mul, hW, normSq_mul, hzs]
    refine mul_le_mul_of_nonneg_right ?_ (normSq_nonneg s)
    have e1 := normSq_sub (R ^ J) 1
    have e2 := normSq_add (R ^ J) 1
    have e3 := normSq_nonneg (R ^ J + 1)
    rw [hRpow, normSq_one] at e1 e2
    linarith
  -- add up the squared distances
  have hsum : ∀ J : ℕ, J * (normSq s - ε ^ 2) ≤ normSq c + 4 * normSq s / normSq (R - 1) := by
    intro J
    have e : ∑ j ∈ range J, normSq (c - R ^ j * z)
        = J * (normSq c + normSq s) - 2 * (c * (starRingEnd ℂ) (W J)).re := by
      have : ∀ j, normSq (c - R ^ j * z)
          = (normSq c + normSq s) - 2 * (c * (starRingEnd ℂ) (R ^ j * z)).re := by
        intro j
        rw [normSq_sub, normSq_mul, hRpow, one_mul, hzs]
      simp only [this]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← re_sum, ← mul_sum,
        ← map_sum]
    have b1 : ∑ j ∈ range J, normSq (c - R ^ j * z) ≤ J * ε ^ 2 := by
      calc _ ≤ ∑ _j ∈ range J, ε ^ 2 := sum_le_sum fun j _ => hw j
        _ = _ := by simp
    have b2 : 2 * (c * (starRingEnd ℂ) (W J)).re ≤ normSq c + normSq (W J) := by
      have := normSq_nonneg (c - W J)
      rw [normSq_sub] at this
      linarith
    have b3 : 0 ≤ J * normSq c := mul_nonneg (Nat.cast_nonneg J) (normSq_nonneg c)
    have := hWb J
    rw [e] at b1
    nlinarith
  obtain ⟨J, hJ⟩ := exists_nat_gt
    ((normSq c + 4 * normSq s / normSq (R - 1)) / (normSq s - ε ^ 2))
  rw [div_lt_iff₀ (by linarith)] at hJ
  linarith [hsum J]

end PlanningGraphs
