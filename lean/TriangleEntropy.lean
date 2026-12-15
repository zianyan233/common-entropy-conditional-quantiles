module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.NormNum.Basic

/-!
Finite analytic certificates for the triangle common-entropy counterexample.
Logs are natural. The independent simplex sampling and probabilistic
identities used to instantiate the cell bound are separate paper arguments.
-/

@[expose] public section

namespace TriangleEntropy

open Real

theorem laplace_majorant {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h : 0 ≤ 1 - x + x ^ 2 / 2 := by
    nlinarith [sq_nonneg (x - 1)]
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos x)]
  calc
    1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by
      nlinarith [sq_nonneg (x ^ 2)]
    _ ≤ (1 - x + x ^ 2 / 2) * exp x :=
      mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hx) h

/-- Take expectation of the preceding pointwise inequality using mean 1
and second moment at most 4. This lemma handles the exact resulting ratio. -/
theorem tilt_ratio {d L : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hm : L ≤ 1 - d / 4 + (d / 4) ^ 2 * 4 / 2) :
    L ≤ (1 - d ^ 2 / 8) * exp (-(d / 4) * (1 - d)) := by
  have h1 : 0 ≤ 1 - d ^ 2 / 8 := by nlinarith
  have h2 : 1 + (-(d / 4) * (1 - d)) ≤ exp (-(d / 4) * (1 - d)) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hz := mul_nonneg (sq_nonneg d) (mul_nonneg hd (sub_nonneg.mpr hd'))
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 h1)
  nlinarith

/-- Deterministic inclusion for the exponential Markov test. -/
theorem bad_event {κ : Type*} (s : Finset κ) (w : κ → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (bad : ∑ z ∈ s, w z ≤ (s.card : ℝ) * (1 - d)) :
    exp (-(d / 4) * (1 - d)) ^ s.card ≤ ∏ z ∈ s, exp (-(d / 4) * w z) := by
  rw [← Real.exp_nat_mul, ← Real.exp_sum, ← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonpos_left bad (by linarith : -(d / 4) ≤ 0)
  linarith

/-- If P is the probability of the bad event and L is the single-draw
Laplace transform, independence gives the inequality named markov. -/
theorem cell_bound {d L P : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (k : ℕ)
    (hL : 0 ≤ L) (hm : L ≤ 1 - d / 4 + (d / 4) ^ 2 * 4 / 2)
    (markov : P * exp (-(d / 4) * (1 - d)) ^ k ≤ L ^ k) :
    P ≤ (1 - d ^ 2 / 8) ^ k := by
  have h := markov.trans (pow_le_pow_left₀ hL (tilt_ratio hd hd' hm) k)
  rw [mul_pow] at h
  exact le_of_mul_le_mul_right h (pow_pos (Real.exp_pos _) k)

noncomputable def entTerm (x : ℝ) : ℝ := -x * log x

/-- Tangent to concave entropy, also valid at a zero-mass state. -/
theorem ent_tangent {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) :
    entTerm p ≤ -p * log a + a - p := by
  rcases hp.eq_or_lt with rfl | h
  · simpa [entTerm] using ha.le
  have t := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos ha h)) h.le
  simp only [Real.log_div ha.ne' h.ne', sub_mul, div_mul_cancel₀ _ h.ne'] at t
  unfold entTerm
  linarith

variable {ι : Type*} [Fintype ι]

noncomputable def entropy (x : ι → ℝ) : ℝ := ∑ i, entTerm (x i)

/-- Entropy cost of one large atom of mass 1-d and the row weights r. -/
theorem latent_cost (r : ι → ℝ) {d u : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hu : 0 < u) (hun : ∑ _i : ι, u = 1)
    (hr : ∀ i, 0 ≤ r i) (mass : ∑ i, r i = d) :
    entTerm (1 - d) + entropy r ≤ d - d * log (d * u) := by
  have s := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => ent_tangent (hr i) (mul_pos hd hu))
  have ha : (∑ _i : ι, d * u) = d := by
    rw [← Finset.mul_sum, hun, mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_neg_distrib, mass, ha] at s
  have h := ent_tangent (sub_nonneg.mpr hd'.le) (show (0 : ℝ) < 1 by norm_num)
  rw [Real.log_one] at h
  unfold entropy
  linarith

/-- If every probability is at least (1-d)u, where u is the uniform
probability, the entropy is bounded below by (1-d) log (1/u). -/
theorem large_marginal (p : ι → ℝ) {d u : ℝ} (hd : d < 1)
    (hu : 0 < u) (hun : ∑ _i : ι, u = 1)
    (mass : ∑ i, p i = 1) (floorP : ∀ i, (1 - d) * u ≤ p i) :
    -(1 - d) * log u ≤ entropy p := by
  have pos : ∀ i, 0 < p i := fun i => (mul_pos (sub_pos.mpr hd) hu).trans_le (floorP i)
  have upper (i : ι) : p i ≤ 1 := by
    rw [← mass]
    exact Finset.single_le_sum (fun j _ => (pos j).le) (Finset.mem_univ i)
  have aux (i : ι) :
      (1 - d) * (u - p i - u * log u) ≤ entTerm (p i) := by
    have t := mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (div_pos (pos i) hu)) hu.le
    simp only [Real.log_div (pos i).ne' hu.ne', sub_mul, div_mul_cancel₀ _ hu.ne'] at t
    have a := mul_le_mul_of_nonneg_left t (sub_pos.mpr hd).le
    have b := mul_le_mul_of_nonpos_right (floorP i) (Real.log_nonpos (pos i).le (upper i))
    unfold entTerm
    linarith
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, mass, hun] at s
  unfold entropy
  linarith

/-- Exact product-atom decomposition with no division by a possibly
zero row weight. An unnormalized atom at w has entry L(w,i) R(w,j).
The additional atom (1-d)u² is the independent uniform law. -/
theorem peel_product [DecidableEq ι] (p : ι → ι → ℝ) {d u : ℝ}
    (hun : ∑ _i : ι, u = 1) (total : ∑ i, ∑ j, p i j = 1)
    (floorP : ∀ i j, (1 - d) * u * u ≤ p i j) :
    ∃ (L R : ι → ι → ℝ),
      (∀ i j, 0 ≤ L i j) ∧ (∀ i j, 0 ≤ R i j) ∧
      (∀ w, ∑ i, L w i = 1) ∧ (∑ w, ∑ j, R w j = d) ∧
      ∀ i j, p i j = (1 - d) * u * u + ∑ w, L w i * R w j := by
  refine ⟨fun w i => if w = i then 1 else 0, fun w j => p w j - (1 - d) * u * u,
    ?_, fun i j => sub_nonneg.mpr (floorP i j), ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j <;> simp [h]
  · intro w
    simp
  · have hr : (∑ _j : ι, (1 - d) * u * u) = (1 - d) * u := by
      rw [← Finset.mul_sum, hun, mul_one]
    simp only [Finset.sum_sub_distrib, hr, total]
    rw [← Finset.mul_sum, hun]
    ring1
  · intro i j
    simp [ite_mul]

#print axioms TriangleEntropy.laplace_majorant
#print axioms TriangleEntropy.tilt_ratio
#print axioms TriangleEntropy.bad_event
#print axioms TriangleEntropy.cell_bound
#print axioms TriangleEntropy.ent_tangent
#print axioms TriangleEntropy.latent_cost
#print axioms TriangleEntropy.large_marginal
#print axioms TriangleEntropy.peel_product

end TriangleEntropy
