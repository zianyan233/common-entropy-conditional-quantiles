module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
Finite core of the quantile-layer argument. The meshes are zero-based here:
index j corresponds to quantile exponent (j+1)/d. All weights are raw masses.
The probabilistic estimates on the quantiles and the covering number are
separate mathematical arguments.
-/

@[expose] public section

namespace CommonEntropyLayers

open Finset Real

/-- A cell may receive any subset of the layers. Testing the entire
suffix at each selected layer suffices even if the masks are not nested. -/
theorem packing_dominated (d : ℕ) (b : ℕ → ℝ) (active : Finset ℕ)
    (p : ℝ) (hp : 0 ≤ p) (hb : ∀ k ∈ range d, 0 ≤ b k)
    (inside : active ⊆ range d)
    (test : ∀ j ∈ active, (∑ k ∈ (range d).filter (fun k => j ≤ k), b k) ≤ p) :
    ∑ j ∈ active, b j ≤ p := by
  rcases active.eq_empty_or_nonempty with he | hn
  · simpa [he] using hp
  · apply le_trans _ (test (active.min' hn) (active.min'_mem hn))
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_filter.mpr ⟨inside hk, active.min'_le k hk⟩
    · intro k hk _
      exact hb k (mem_filter.mp hk).1

/-- Each increment contributes to exactly k+1 suffixes. -/
theorem suffix_count (d : ℕ) (b : ℕ → ℝ) :
    (∑ j ∈ range d, ∑ k ∈ (range d).filter (fun k => j ≤ k), b k) =
    ∑ k ∈ range d, ((k : ℝ) + 1) * b k := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hf : (range d).filter (fun j => j ≤ k) = range (k + 1) := by
    ext j
    rw [mem_filter, mem_range, mem_range, Nat.lt_succ_iff]
    exact ⟨fun z => z.2, fun z => ⟨lt_of_le_of_lt z (mem_range.mp hk), z⟩⟩
  rw [← Finset.sum_filter, hf, Finset.sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

/-- The one-mesh-step penalty plus d times the mass of the lost masks
bounds the shortfall in the weighted entropy saving. -/
theorem packing_savings (d : ℕ) (b m : ℕ → ℝ) (loss : ℝ)
    (total : ∑ k ∈ range d, b k ≤ 1)
    (below : ∀ k ∈ range d, m k ≤ b k)
    (lost : ∑ k ∈ range d, (b k - m k) ≤ loss) :
    (∑ j ∈ range d, ∑ k ∈ (range d).filter (fun k => j ≤ k), b k) ≤
      (∑ k ∈ range d, (k : ℝ) * m k) + 1 + (d : ℝ) * loss := by
  have step (k : ℕ) (hk : k ∈ range d) :
      ((k : ℝ) + 1) * b k ≤ (k : ℝ) * m k + b k + (d : ℝ) * (b k - m k) := by
    have hkd : (k : ℝ) ≤ d := Nat.cast_le.mpr (mem_range.mp hk).le
    have h := mul_le_mul_of_nonneg_right hkd (sub_nonneg.mpr (below k hk))
    linarith
  rw [suffix_count]
  have h := Finset.sum_le_sum (s := range d) (fun k hk => step k hk)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  exact h.trans (add_le_add (add_le_add le_rfl total)
    (mul_le_mul_of_nonneg_left lost (Nat.cast_nonneg d)))

variable {I J W : Type*} [Fintype I] [Fintype J] [Fintype W]

/-- This identity passes from a product decomposition to the masses of
the columns and rows of its two factors. -/
theorem product_mass (L : I → W → ℝ) (B : W → J → ℝ) :
    (∑ i, ∑ j, ∑ w, L i w * B w j) = ∑ w, (∑ i, L i w) * (∑ j, B w j) := by
  calc
    (∑ i, ∑ j, ∑ w, L i w * B w j) = ∑ i, ∑ w, ∑ j, L i w * B w j := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro w _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

/-- Rounding both factors down preserves entrywise domination. -/
theorem rounded_entries (a b a' b' : W → ℝ)
    (ha : ∀ w, 0 ≤ a' w) (hb : ∀ w, 0 ≤ b' w)
    (fa : ∀ w, a' w ≤ a w) (fb : ∀ w, b' w ≤ b w) :
    (∑ w, a' w * b' w) ≤ ∑ w, a w * b w := by
  exact Finset.sum_le_sum fun w _ => mul_le_mul (fa w) (fb w) (hb w) ((ha w).trans (fa w))

/-- Here a,a' are the first-factor column masses before and after
rounding; b' are rounded second-factor row masses (initially one). -/
theorem downward_net_loss (a a' b' : W → ℝ) {e : ℝ} (he : 0 ≤ e)
    (total : ∑ w, a w ≤ 1) (ha : ∀ w, 0 ≤ a' w)
    (below : ∀ w, a' w ≤ a w) (leftLoss : ∑ w, (a w - a' w) ≤ e)
    (rightLoss : ∀ w, 1 - e ≤ b' w) :
    (∑ w, a w) - (∑ w, a' w * b' w) ≤ 2 * e := by
  have h' : ∑ w, a' w ≤ 1 :=
    (Finset.sum_le_sum (fun w _ => below w)).trans total
  have step (w : W) : a w - a' w * b' w ≤ (a w - a' w) + e * a' w := by
    have h := mul_le_mul_of_nonneg_right (rightLoss w) (ha w)
    linarith
  have h := Finset.sum_le_sum (s := univ) (fun w _ => step w)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have h2 := mul_le_mul_of_nonneg_left h' he
  linarith

/-- An oversized net point has many cells strictly exceeding the
quantile floor. h is the heavy-cell correction, e.g. p on heavy cells. -/
theorem violation_count (p q g h : I → ℝ) (cap : ℝ)
    (dom : ∀ i, q i ≤ p i) (hn : ∀ i, 0 ≤ h i) (gn : ∀ i, 0 ≤ g i)
    (clip : ∀ i, p i ≤ cap + h i) :
    (∑ i, q i) ≤ (∑ i, g i) +
      (((univ.filter (fun i => g i < q i)).card : ℝ) * cap) + ∑ i, h i := by
  have step (i : I) : q i ≤ g i + (if g i < q i then cap else 0) + h i := by
    by_cases ht : g i < q i
    · rw [if_pos ht]
      linarith [dom i, clip i, gn i]
    · rw [if_neg ht]
      linarith [hn i]
  have hs := Finset.sum_le_sum (s := univ) (fun i _ => step i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul] at hs
  exact hs

/-- At threshold exp(-t), the heavy terms occupy at most exp(t)
rank-one slots. No integrality or floor convention is hidden here. -/
theorem heavy_count (w : I → ℝ) (t : ℝ)
    (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    (((univ.filter (fun i => exp (-t) ≤ w i)).card : ℝ) * exp (-t)) ≤ 1 := by
  let S := univ.filter (fun i => exp (-t) ≤ w i)
  have h : (∑ _i ∈ S, exp (-t)) ≤ ∑ i ∈ S, w i :=
    Finset.sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
  have g : (∑ i ∈ S, w i) ≤ ∑ i, w i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => nn i)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  exact (h.trans g).trans total.le

/-- Number of mesh cutoffs at which a positive atom is light. -/
theorem light_count (d : ℕ) {p scale : ℝ} (hs : 0 ≤ scale)
    (hp : 0 < p) (hu : p ≤ 1) :
    ((((range d).filter (fun (j : ℕ) => p < exp (-(((j : ℝ) + 1) * scale)))).card : ℝ)
      * scale) ≤ -log p := by
  let S := (range d).filter (fun (j : ℕ) => p < exp (-(((j : ℝ) + 1) * scale)))
  change (S.card : ℝ) * scale ≤ -log p
  rcases S.eq_empty_or_nonempty with he | hn
  · simpa [he] using neg_nonneg.mpr (Real.log_nonpos hp.le hu)
  · let k := S.max' hn
    have hk : k ∈ S := S.max'_mem hn
    have ss : S ⊆ range (k + 1) := by
      intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (S.le_max' j hj))
    have c := card_le_card ss
    rw [card_range] at c
    have cr : (S.card : ℝ) ≤ ((k : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr c
    have t : p < exp (-(((k : ℝ) + 1) * scale)) := (mem_filter.mp hk).2
    have t' := (Real.log_lt_iff_lt_exp hp).mpr t
    exact (mul_le_mul_of_nonneg_right cr hs).trans (by linarith)

/-- A bound on the heavy mass at each mesh level forces a Shannon
entropy lower bound. Zero atoms can simply be omitted. -/
theorem entropy_mesh (d : ℕ) (w : I → ℝ) (u : ℕ → ℝ) {scale : ℝ}
    (hs : 0 ≤ scale) (hp : ∀ i, 0 < w i) (total : ∑ i, w i = 1)
    (heavy : ∀ j ∈ range d, (∑ i ∈ univ.filter
      (fun i => exp (-(((j : ℝ) + 1) * scale)) ≤ w i), w i) ≤ u j) :
    scale * (∑ j ∈ range d, (1 - u j)) ≤ ∑ i, -w i * log (w i) := by
  have wu (i : I) : w i ≤ 1 := by
    rw [← total]
    exact Finset.single_le_sum (fun j _ => (hp j).le) (mem_univ i)
  have light (j : ℕ) (hj : j ∈ range d) :
      1 - u j ≤ ∑ i ∈ univ.filter
        (fun i => w i < exp (-(((j : ℝ) + 1) * scale))), w i := by
    have h := Finset.sum_filter_add_sum_filter_not univ
      (fun i => exp (-(((j : ℝ) + 1) * scale)) ≤ w i) w
    simp only [not_le, total] at h
    linarith [heavy j hj]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum light) hs)
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_right (light_count d hs (hp i) (wu i)) (hp i).le
  linarith

#print axioms CommonEntropyLayers.packing_dominated
#print axioms CommonEntropyLayers.suffix_count
#print axioms CommonEntropyLayers.packing_savings
#print axioms CommonEntropyLayers.product_mass
#print axioms CommonEntropyLayers.rounded_entries
#print axioms CommonEntropyLayers.downward_net_loss
#print axioms CommonEntropyLayers.violation_count
#print axioms CommonEntropyLayers.heavy_count
#print axioms CommonEntropyLayers.light_count
#print axioms CommonEntropyLayers.entropy_mesh

end CommonEntropyLayers
