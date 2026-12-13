import T0EKR.Spec
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Orthogonal grades for the Huang–Zhang argument

Index the filtration by a *strict* upper bound on the size of a star centre.
Thus level zero is trivial, and grade zero is the constant subspace.  Using
all smaller stars in each level avoids a rank formula or a choice of basis
for the individual grades.
-/

noncomputable section

namespace T0EKR.Proofs

section Filtration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A symmetric operator acting by a scalar modulo the lower space acts
by that scalar on the orthogonal difference. Invariance of the lower
space follows from the very same triangular action. -/
theorem scalar_on_orthogonal_grade {L H : Submodule ℝ E} (hle : L ≤ H)
    {T : E →ₗ[ℝ] E} (hsym : T.IsSymmetric) {a : ℝ}
    (htri : ∀ y ∈ H, T y - a • y ∈ L)
    {x : E} (hx : x ∈ H ⊓ Lᗮ) : T x = a • x := by
  have ht : T x ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hty : T y ∈ L := by
      have h := L.add_mem (htri y (hle hy)) (L.smul_mem a hy)
      rwa [sub_add_cancel] at h
    rw [← hsym y x]
    exact Submodule.inner_right_of_mem_orthogonal hty hx.2
  have hz : T x - a • x ∈ L ⊓ Lᗮ :=
    ⟨htri x hx.1, (Lᗮ).sub_mem ht ((Lᗮ).smul_mem a hx.2)⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hz
  exact sub_eq_zero.mp hz

variable (U : ℕ → Submodule ℝ E)

/-- Grade i consists of the new directions added at step i. -/
def orthogonalGrade (i : ℕ) : Submodule ℝ E := U (i + 1) ⊓ (U i)ᗮ

theorem orthogonalGrade_inner_zero (hU : Monotone U) {i j : ℕ} (hij : i ≠ j)
    {x y : E} (hx : x ∈ orthogonalGrade U i) (hy : y ∈ orthogonalGrade U j) :
    inner ℝ x y = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Submodule.inner_right_of_mem_orthogonal (hU (Nat.succ_le_of_lt h) hx.1) hy.2
  · exact Submodule.inner_left_of_mem_orthogonal (hU (Nat.succ_le_of_lt h) hy.1) hx.2

variable [FiniteDimensional ℝ E]

/-- The component at grade i, defined independently of any operator. -/
def gradePart (x : E) (i : ℕ) : E :=
  (U (i + 1)).starProjection x - (U i).starProjection x

theorem gradePart_mem (hU : Monotone U) (x : E) (i : ℕ) :
    gradePart U x i ∈ orthogonalGrade U i := by
  have hle := hU (Nat.le_succ i)
  constructor
  · exact (U (i + 1)).sub_mem (Submodule.starProjection_apply_mem _ x)
      (hle (Submodule.starProjection_apply_mem _ x))
  · have h₁ : x - (U i).starProjection x ∈ (U i)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    have h₂ : x - (U (i + 1)).starProjection x ∈ (U i)ᗮ :=
      Submodule.orthogonal_le hle (Submodule.sub_starProjection_mem_orthogonal x)
    have h := ((U i)ᗮ).sub_mem h₁ h₂
    rw [sub_sub_sub_cancel_left] at h
    exact h

theorem gradePart_inner_zero (hU : Monotone U) (x : E) {i j : ℕ} (hij : i ≠ j) :
    inner ℝ (gradePart U x i) (gradePart U x j) = 0 :=
  orthogonalGrade_inner_zero U hU hij (gradePart_mem U hU x i) (gradePart_mem U hU x j)

theorem inner_gradePart (hU : Monotone U) (x : E) (i : ℕ) :
    inner ℝ x (gradePart U x i) = ‖gradePart U x i‖ ^ 2 := by
  have hp := gradePart_mem U hU x i
  have h₁ : inner ℝ (x - (U (i + 1)).starProjection x) (gradePart U x i) = 0 :=
    Submodule.starProjection_inner_eq_zero x _ hp.1
  have h₂ : inner ℝ ((U i).starProjection x) (gradePart U x i) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ x) hp.2
  rw [inner_sub_left, sub_eq_zero] at h₁
  calc
    _ = inner ℝ ((U (i + 1)).starProjection x - (U i).starProjection x)
        (gradePart U x i) := by rw [inner_sub_left, h₂, sub_zero, h₁]
    _ = _ := real_inner_self_eq_norm_sq (gradePart U x i)

theorem sum_gradePart {m : ℕ} (h₀ : U 0 = ⊥) (x : E) (hx : x ∈ U m) :
    ∑ i ∈ Finset.range m, gradePart U x i = x := by
  have hbot : (U 0).starProjection x = 0 := by
    have h := Submodule.starProjection_apply_mem (U 0) x
    simpa only [h₀, Submodule.mem_bot] using h
  have htop : (U m).starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
  unfold gradePart
  rw [Finset.sum_range_sub (fun j => (U j).starProjection x), htop, hbot, sub_zero]

def gradeWeight (x : E) (i : ℕ) : ℝ := ‖gradePart U x i‖ ^ 2

theorem gradeWeight_nonneg (x : E) (i : ℕ) : 0 ≤ gradeWeight U x i :=
  sq_nonneg _

theorem sum_gradeWeight {m : ℕ} (hU : Monotone U) (h₀ : U 0 = ⊥)
    (x : E) (hx : x ∈ U m) :
    ∑ i ∈ Finset.range m, gradeWeight U x i = ‖x‖ ^ 2 := by
  calc
    _ = ∑ i ∈ Finset.range m, inner ℝ x (gradePart U x i) :=
      Finset.sum_congr rfl fun i _ => (inner_gradePart U hU x i).symm
    _ = _ := by rw [← inner_sum, sum_gradePart U h₀ x hx, real_inner_self_eq_norm_sq]

/-- One set of weights works simultaneously for all symmetric maps
having triangular action on the filtration. -/
theorem quadratic_of_triangular {m : ℕ} (hU : Monotone U) (h₀ : U 0 = ⊥)
    (x : E) (hx : x ∈ U m) {T : E →ₗ[ℝ] E} (hsym : T.IsSymmetric)
    (c : ℕ → ℝ) (htri : ∀ i < m, ∀ y ∈ U (i + 1), T y - c i • y ∈ U i) :
    inner ℝ x (T x) = ∑ i ∈ Finset.range m, c i * gradeWeight U x i := by
  calc
    _ = inner ℝ x (T (∑ i ∈ Finset.range m, gradePart U x i)) := by
      rw [sum_gradePart U h₀ x hx]
    _ = _ := by
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have h := scalar_on_orthogonal_grade (hU (Nat.le_succ i)) hsym
        (htri i (Finset.mem_range.mp hi)) (gradePart_mem U hU x i)
      unfold gradeWeight
      rw [h, real_inner_smul_right, inner_gradePart U hU]

end Filtration

section Stars

/-- Coordinates indexed by exactly the k-sets in the specification. -/
abbrev EkrSlice (n k : ℕ) := ↥(uniformSubsets n k)
abbrev EkrSpace (n k : ℕ) := EuclideanSpace ℝ (EkrSlice n k)

variable {n k : ℕ}

theorem ekrSlice_card (A : EkrSlice n k) : A.val.card = k :=
  (Finset.mem_powersetCard.mp A.property).2

def starVector (k : ℕ) (S : Finset (Fin n)) : EkrSpace n k :=
  WithLp.toLp 2 fun A : EkrSlice n k => if S ⊆ A.val then (1 : ℝ) else 0

theorem starVector_apply (S : Finset (Fin n)) (A : EkrSlice n k) :
    starVector k S A = if S ⊆ A.val then 1 else 0 := rfl

def familyVector (k : ℕ) (F : Finset (Finset (Fin n))) : EkrSpace n k :=
  WithLp.toLp 2 fun A : EkrSlice n k => if A.val ∈ F then (1 : ℝ) else 0

theorem familyVector_apply (F : Finset (Finset (Fin n))) (A : EkrSlice n k) :
    familyVector k F A = if A.val ∈ F then 1 else 0 := rfl

def starLevel (n k i : ℕ) : Submodule ℝ (EkrSpace n k) :=
  Submodule.span ℝ {v | ∃ S : Finset (Fin n), S.card < i ∧ starVector k S = v}

theorem starVector_mem_level (k : ℕ) {S : Finset (Fin n)} {i : ℕ} (h : S.card < i) :
    starVector k S ∈ starLevel n k i :=
  Submodule.subset_span ⟨S, h, rfl⟩

theorem starLevel_mono (n k : ℕ) : Monotone (starLevel n k) := by
  intro i j hij
  apply Submodule.span_mono
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨S, lt_of_lt_of_le hS hij, rfl⟩

theorem starLevel_zero (n k : ℕ) : starLevel n k 0 = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hS, rfl⟩
  exact (Nat.not_lt_zero S.card hS).elim

theorem starLevel_one (n k : ℕ) :
    starLevel n k 1 = Submodule.span ℝ {starVector k (∅ : Finset (Fin n))} := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨S, hS, rfl⟩
    have h : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h]
    exact Set.mem_singleton _
  · apply Submodule.span_le.mpr
    exact Set.singleton_subset_iff.mpr (starVector_mem_level k (by simp))

/-- Each k-star is a coordinate vector, even when the slice is empty
(the assertion then has no indices). -/
theorem starVector_of_slice (A : EkrSlice n k) :
    starVector k A.val = EuclideanSpace.basisFun (EkrSlice n k) ℝ A := by
  apply PiLp.ext
  intro B
  have hiff : A.val ⊆ B.val ↔ B = A := by
    constructor
    · intro h
      exact Subtype.ext (Finset.eq_of_subset_of_card_le h
        (by rw [ekrSlice_card B, ekrSlice_card A])).symm
    · rintro rfl
      exact Finset.Subset.refl _
  rw [starVector_apply, EuclideanSpace.basisFun_apply]
  simp only [EuclideanSpace.single, PiLp.single_apply, hiff]

theorem mem_starLevel_last (x : EkrSpace n k) : x ∈ starLevel n k (k + 1) := by
  let b := EuclideanSpace.basisFun (EkrSlice n k) ℝ
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro A _
  apply Submodule.smul_mem
  change EuclideanSpace.basisFun (EkrSlice n k) ℝ A ∈ starLevel n k (k + 1)
  rw [← starVector_of_slice]
  exact starVector_mem_level k (by rw [ekrSlice_card]; exact Nat.lt_succ_self _)

theorem starLevel_last (n k : ℕ) : starLevel n k (k + 1) = ⊤ :=
  top_unique fun x _ => mem_starLevel_last x

theorem sum_star_gradePart (x : EkrSpace n k) :
    ∑ i ∈ Finset.range (k + 1), gradePart (starLevel n k) x i = x :=
  sum_gradePart _ (starLevel_zero n k) x (mem_starLevel_last x)

/-- Generator test. Only the coefficients on stars of their own size
have to be computed. Lower terms can be arbitrary smaller stars. -/
def StarTriangular (T : EkrSpace n k →ₗ[ℝ] EkrSpace n k) (c : ℕ → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k →
    T (starVector k S) - c S.card • starVector k S ∈ starLevel n k S.card

theorem StarTriangular.on_level {T : EkrSpace n k →ₗ[ℝ] EkrSpace n k} {c : ℕ → ℝ}
    (h : StarTriangular T c) {i : ℕ} (hi : i ≤ k) :
    ∀ y ∈ starLevel n k (i + 1), T y - c i • y ∈ starLevel n k i := by
  let R : EkrSpace n k →ₗ[ℝ] EkrSpace n k := T - c i • LinearMap.id
  have hm : starLevel n k (i + 1) ≤ (starLevel n k i).comap R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨S, hS, rfl⟩
    change T (starVector k S) - c i • starVector k S ∈ starLevel n k i
    have hle := Nat.le_of_lt_succ hS
    have ht := h S (hle.trans hi)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq]
      exact ht
    · have hv := starVector_mem_level k hlt
      have htv : T (starVector k S) ∈ starLevel n k i := by
        have ha := (starLevel n k i).add_mem (starLevel_mono n k hle ht)
          ((starLevel n k i).smul_mem (c S.card) hv)
        rwa [sub_add_cancel] at ha
      exact (starLevel n k i).sub_mem htv ((starLevel n k i).smul_mem _ hv)
  exact fun _ hy => hm hy

theorem scalar_on_star_grade {T : EkrSpace n k →ₗ[ℝ] EkrSpace n k} {c : ℕ → ℝ}
    (hsym : T.IsSymmetric) (h : StarTriangular T c) {i : ℕ} (hi : i ≤ k)
    {x : EkrSpace n k} (hx : x ∈ orthogonalGrade (starLevel n k) i) :
    T x = c i • x :=
  scalar_on_orthogonal_grade (starLevel_mono n k (Nat.le_succ i)) hsym (h.on_level hi) hx

theorem quadratic_of_star_triangular (x : EkrSpace n k)
    {T : EkrSpace n k →ₗ[ℝ] EkrSpace n k} {c : ℕ → ℝ}
    (hsym : T.IsSymmetric) (h : StarTriangular T c) :
    inner ℝ x (T x) =
      ∑ i ∈ Finset.range (k + 1), c i * gradeWeight (starLevel n k) x i :=
  quadratic_of_triangular _ (starLevel_mono n k) (starLevel_zero n k) x
    (mem_starLevel_last x) hsym c (fun _ hi => h.on_level (Nat.le_of_lt_succ hi))

end Stars

section Families

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

/-- Pairing with the family indicator sums any observable over the family. -/
theorem inner_familyVector (hu : IsUniformFamily k F) (f : Finset (Fin n) → ℝ) :
    inner ℝ (WithLp.toLp 2 (fun A : EkrSlice n k => f A.val)) (familyVector k F) =
      ∑ A ∈ F, f A := by
  have hsub : F ⊆ uniformSubsets n k := fun A hA =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hu A hA⟩
  rw [PiLp.inner_apply]
  calc
    _ = ∑ A ∈ uniformSubsets n k, if A ∈ F then f A else 0 := by
      rw [← Finset.sum_coe_sort (uniformSubsets n k)
        (fun A => if A ∈ F then f A else 0)]
      refine Finset.sum_congr rfl ?_
      intro A _
      rw [Real.inner_apply, PiLp.toLp_apply, familyVector_apply]
      by_cases ha : A.val ∈ F <;> simp [ha]
    _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_of_subset hsub]

theorem inner_star_familyVector (hu : IsUniformFamily k F) (S : Finset (Fin n)) :
    inner ℝ (starVector k S) (familyVector k F) = (subsetDegree F S : ℝ) := by
  exact (inner_familyVector hu (fun A => if S ⊆ A then 1 else 0)).trans
    (Finset.sum_boole (fun A => S ⊆ A) F)

theorem familyVector_norm_sq (hu : IsUniformFamily k F) :
    ‖familyVector k F‖ ^ 2 = (F.card : ℝ) := by
  rw [← real_inner_self_eq_norm_sq]
  calc
    _ = ∑ A ∈ F, if A ∈ F then (1 : ℝ) else 0 :=
      inner_familyVector hu (fun A => if A ∈ F then 1 else 0)
    _ = _ := by rw [Finset.sum_boole, Finset.filter_mem_eq_of_subset (Finset.Subset.refl F)]

theorem empty_star_norm_sq (n k : ℕ) :
    ‖starVector k (∅ : Finset (Fin n))‖ ^ 2 = (Nat.choose n k : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [starVector]
  simp [uniformSubsets]

/-- Projection onto the constants, including the degenerate case of an empty slice. -/
theorem gradeWeight_zero_of_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : ℕ → Submodule ℝ E)
    (hU : Monotone U) (h₀ : U 0 = ⊥) (v : E) (h₁ : U 1 = Submodule.span ℝ {v}) (x : E) :
    gradeWeight U x 0 = (inner ℝ v x) ^ 2 / ‖v‖ ^ 2 := by
  have hbot : (U 0).starProjection x = 0 :=
    by simpa only [h₀, Submodule.mem_bot] using Submodule.starProjection_apply_mem (U 0) x
  have hproj : (U 1).starProjection x = (inner ℝ v x / ‖v‖ ^ 2) • v := by
    calc
      _ = (Submodule.span ℝ {v}).starProjection x :=
        congrArg (fun L : Submodule ℝ E => L.starProjection x) h₁
      _ = _ := Submodule.starProjection_singleton ℝ x
  have hp : gradePart U x 0 = (inner ℝ v x / ‖v‖ ^ 2) • v := by
    change (U 1).starProjection x - (U 0).starProjection x = _
    rw [hbot, sub_zero, hproj]
  unfold gradeWeight
  rw [← inner_gradePart U hU, hp, real_inner_smul_right, real_inner_comm v x,
    div_mul_eq_mul_div, pow_two (inner ℝ v x)]

/-- The common weights in Lemmas 3.2 and 3.3. -/
def familyWeight (k : ℕ) (F : Finset (Finset (Fin n))) (i : ℕ) : ℝ :=
  gradeWeight (starLevel n k) (familyVector k F) i

theorem familyWeight_nonneg (k : ℕ) (F : Finset (Finset (Fin n))) (i : ℕ) :
    0 ≤ familyWeight k F i :=
  gradeWeight_nonneg _ _ _

theorem sum_familyWeight (hu : IsUniformFamily k F) :
    ∑ i ∈ Finset.range (k + 1), familyWeight k F i = (F.card : ℝ) :=
  (sum_gradeWeight _ (starLevel_mono n k) (starLevel_zero n k)
    (familyVector k F) (mem_starLevel_last _)).trans (familyVector_norm_sq hu)

theorem familyWeight_zero (hu : IsUniformFamily k F) :
    familyWeight k F 0 = (F.card : ℝ) ^ 2 / (Nat.choose n k : ℝ) := by
  unfold familyWeight
  rw [gradeWeight_zero_of_singleton _ (starLevel_mono n k) (starLevel_zero n k)
    _ (starLevel_one n k), inner_star_familyVector hu, empty_star_norm_sq]
  simp [subsetDegree]

theorem family_quadratic_of_star_triangular (F : Finset (Finset (Fin n)))
    {T : EkrSpace n k →ₗ[ℝ] EkrSpace n k} {c : ℕ → ℝ}
    (hsym : T.IsSymmetric) (h : StarTriangular T c) :
    inner ℝ (familyVector k F) (T (familyVector k F)) =
      ∑ i ∈ Finset.range (k + 1), c i * familyWeight k F i :=
  quadratic_of_star_triangular _ hsym h

end Families

section Disjointness

variable {n k : ℕ}

def avoidVector (k : ℕ) (S : Finset (Fin n)) : EkrSpace n k :=
  WithLp.toLp 2 fun A : EkrSlice n k => if Disjoint A.val S then (1 : ℝ) else 0

theorem avoidVector_apply (S : Finset (Fin n)) (A : EkrSlice n k) :
    avoidVector k S A = if Disjoint A.val S then 1 else 0 := rfl

theorem ekrSpace_sum_apply {ι : Type*} (s : Finset ι) (f : ι → EkrSpace n k)
    (A : EkrSlice n k) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  calc
    _ = inner ℝ (EuclideanSpace.basisFun (EkrSlice n k) ℝ A) (∑ i ∈ s, f i) :=
      (EuclideanSpace.basisFun_inner _ _ _ _).symm
    _ = _ := by rw [inner_sum]; simp only [EuclideanSpace.basisFun_inner]

/-- Inclusion-exclusion on the centre of a star. -/
theorem avoidVector_eq_sum (k : ℕ) (S : Finset (Fin n)) :
    avoidVector k S = ∑ R ∈ S.powerset, (-1 : ℝ) ^ R.card • starVector k R := by
  apply PiLp.ext
  intro A
  rw [avoidVector_apply, ekrSpace_sum_apply]
  have hf : S.powerset.filter (fun R => R ⊆ A.val) = (A.val ∩ S).powerset := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff, and_comm]
  have he : (∑ R ∈ (A.val ∩ S).powerset, (-1 : ℝ) ^ R.card) =
      (0 : ℝ) ^ (A.val ∩ S).card := by
    simpa only [one_pow, mul_one, neg_add_cancel] using
      Finset.sum_pow_mul_eq_add_pow (-1 : ℝ) 1 (A.val ∩ S)
  calc
    _ = (0 : ℝ) ^ (A.val ∩ S).card := by
      by_cases h : Disjoint A.val S
      · rw [ite_eq_left h, Finset.disjoint_iff_inter_eq_empty.mp h, Finset.card_empty, pow_zero]
      · rw [ite_eq_right h, zero_pow (Finset.card_pos.mpr
          (Finset.not_disjoint_iff_nonempty_inter.mp h)).ne']
    _ = ∑ R ∈ S.powerset, if R ⊆ A.val then (-1 : ℝ) ^ R.card else 0 := by
      rw [← Finset.sum_filter, hf, he]
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro R _
      by_cases h : R ⊆ A.val <;> simp [PiLp.smul_apply, starVector_apply, h]

theorem avoidVector_triangular (k : ℕ) (S : Finset (Fin n)) :
    avoidVector k S - (-1 : ℝ) ^ S.card • starVector k S ∈ starLevel n k S.card := by
  have hs : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  rw [avoidVector_eq_sum, ← Finset.sum_erase_eq_sub hs]
  apply Submodule.sum_mem
  intro R hr
  obtain ⟨hne, hR⟩ := Finset.mem_erase.mp hr
  exact Submodule.smul_mem _ _ (starVector_mem_level k (Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hR, hne⟩)))

theorem avoidVector_as_family (k : ℕ) (S : Finset (Fin n)) :
    avoidVector k S = familyVector k ((Finset.univ \ S).powersetCard k) := by
  apply PiLp.ext
  intro A
  simp [avoidVector_apply, familyVector_apply, Finset.mem_powersetCard, ekrSlice_card,
    Finset.subset_sdiff]

/-- The common counting identity for disjointness and inclusion maps. -/
theorem inner_star_avoid (S B : Finset (Fin n)) (hs : S.card ≤ k) :
    inner ℝ (starVector k S) (avoidVector k B) =
      if Disjoint S B then (Nat.choose (n - B.card - S.card) (k - S.card) : ℝ) else 0 := by
  have hu : IsUniformFamily k ((Finset.univ \ B).powersetCard k) :=
    fun _ h => (Finset.mem_powersetCard.mp h).2
  rw [avoidVector_as_family, inner_star_familyVector hu]
  unfold subsetDegree
  by_cases hd : Disjoint S B
  · have hs' : S ⊆ Finset.univ \ B := Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hd⟩
    rw [ite_eq_left hd, Finset.card_filter_powersetCard_subset S _ k hs' hs,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  · have hempty : ((Finset.univ \ B).powersetCard k).filter (fun C => S ⊆ C) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C hC
      obtain ⟨hc, hsc⟩ := Finset.mem_filter.mp hC
      exact hd (Finset.subset_sdiff.mp (hsc.trans (Finset.mem_powersetCard.mp hc).1)).2
    rw [ite_eq_right hd, hempty, Finset.card_empty, Nat.cast_zero]

/-- Kneser adjacency on the uniform slice. -/
def ekrKneser (n k : ℕ) : EkrSpace n k →ₗ[ℝ] EkrSpace n k where
  toFun x := WithLp.toLp 2 fun A : EkrSlice n k => inner ℝ (avoidVector k A.val) x
  map_add' x y := PiLp.ext fun A => inner_add_right (avoidVector k A.val) x y
  map_smul' a x := PiLp.ext fun A => real_inner_smul_right (avoidVector k A.val) x a

theorem ekrKneser_apply (x : EkrSpace n k) (A : EkrSlice n k) :
    ekrKneser n k x A = inner ℝ (avoidVector k A.val) x := rfl

theorem ekrKneser_symmetric (n k : ℕ) : (ekrKneser n k).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, Real.inner_apply, ekrKneser_apply, avoidVector_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro A _
  refine Finset.sum_congr rfl ?_
  intro B _
  simp only [disjoint_comm (a := A.val) (b := B.val)]
  by_cases h : Disjoint B.val A.val <;> simp [h]

theorem ekrKneser_star (S : Finset (Fin n)) (hs : S.card ≤ k) :
    ekrKneser n k (starVector k S) =
      (Nat.choose (n - k - S.card) (k - S.card) : ℝ) • avoidVector k S := by
  apply PiLp.ext
  intro A
  rw [ekrKneser_apply, real_inner_comm, inner_star_avoid _ _ hs, ekrSlice_card,
    PiLp.smul_apply, avoidVector_apply, smul_eq_mul]
  by_cases hd : Disjoint S A.val
  · rw [ite_eq_left hd, ite_eq_left hd.symm, mul_one]
  · have h : ¬Disjoint A.val S := fun ha => hd ha.symm
    rw [ite_eq_right hd, ite_eq_right h, mul_zero]

def ekrKneserCoeff (n k i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (Nat.choose (n - k - i) (k - i) : ℝ)

theorem ekrKneser_triangular (n k : ℕ) :
    StarTriangular (ekrKneser n k) (ekrKneserCoeff n k) := by
  intro S hs
  rw [ekrKneser_star S hs, ekrKneserCoeff, mul_comm, mul_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (avoidVector_triangular k S)

theorem intersecting_kneser_form_zero {F : Finset (Finset (Fin n))} (hi : IsIntersecting F)
    (k : ℕ) : inner ℝ (familyVector k F) (ekrKneser n k (familyVector k F)) = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro A _
  rw [Real.inner_apply, familyVector_apply, ekrKneser_apply]
  by_cases ha : A.val ∈ F
  · rw [ite_eq_left ha, one_mul, PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro B _
    rw [Real.inner_apply, avoidVector_apply, familyVector_apply]
    by_cases hb : B.val ∈ F
    · rw [ite_eq_right (Finset.not_disjoint_iff_nonempty_inter.mpr (hi _ hb _ ha)), zero_mul]
    · rw [ite_eq_right hb, mul_zero]
  · rw [ite_eq_right ha, zero_mul]

/-- The full, untruncated equality used at the start of Lemma 3.2. -/
theorem intersecting_kneser_weight_sum {F : Finset (Finset (Fin n))} (hi : IsIntersecting F)
    (k : ℕ) : ∑ i ∈ Finset.range (k + 1), ekrKneserCoeff n k i * familyWeight k F i = 0 :=
  (family_quadratic_of_star_triangular F (ekrKneser_symmetric n k)
    (ekrKneser_triangular n k)).symm.trans (intersecting_kneser_form_zero hi k)

end Disjointness

section Inclusion

variable {n k d : ℕ}

/-- Inclusion matrix from the k-slice to the d-slice. -/
def ekrDown (n k d : ℕ) : EkrSpace n k →ₗ[ℝ] EkrSpace n d where
  toFun x := WithLp.toLp 2 fun D : EkrSlice n d => inner ℝ (starVector k D.val) x
  map_add' x y := PiLp.ext fun D : EkrSlice n d =>
    inner_add_right (𝕜 := ℝ) (starVector k D.val) x y
  map_smul' a x := PiLp.ext fun D : EkrSlice n d =>
    real_inner_smul_right (starVector k D.val) x a

theorem ekrDown_apply (x : EkrSpace n k) (D : EkrSlice n d) :
    ekrDown n k d x D = inner ℝ (starVector k D.val) x := rfl

theorem ekrDown_familyVector {F : Finset (Finset (Fin n))} (hu : IsUniformFamily k F)
    (D : EkrSlice n d) :
    ekrDown n k d (familyVector k F) D = (subsetDegree F D.val : ℝ) :=
  inner_star_familyVector hu _

/-- Transpose inclusion matrix. -/
def ekrUp (n k d : ℕ) : EkrSpace n d →ₗ[ℝ] EkrSpace n k where
  toFun y := WithLp.toLp 2 fun A : EkrSlice n k =>
    inner ℝ (familyVector d (A.val.powersetCard d)) y
  map_add' x y := PiLp.ext fun A : EkrSlice n k =>
    inner_add_right (𝕜 := ℝ) (familyVector d (A.val.powersetCard d)) x y
  map_smul' a x := PiLp.ext fun A : EkrSlice n k =>
    real_inner_smul_right (familyVector d (A.val.powersetCard d)) x a

theorem ekrUp_apply (y : EkrSpace n d) (A : EkrSlice n k) :
    ekrUp n k d y A = inner ℝ (familyVector d (A.val.powersetCard d)) y := rfl

theorem ekrUp_entry (A : EkrSlice n k) (D : EkrSlice n d) :
    familyVector d (A.val.powersetCard d) D = starVector k D.val A := by
  simp [familyVector_apply, starVector_apply, Finset.mem_powersetCard, ekrSlice_card]

theorem inner_ekrUp (x : EkrSpace n k) (y : EkrSpace n d) :
    inner ℝ x (ekrUp n k d y) = inner ℝ (ekrDown n k d x) y := by
  simp only [PiLp.inner_apply, Real.inner_apply, ekrUp_apply, ekrDown_apply, ekrUp_entry,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro D _
  refine Finset.sum_congr rfl ?_
  intro A _
  rw [mul_left_comm, mul_assoc]

theorem ekrUp_star (k : ℕ) (S : Finset (Fin n)) (hs : S.card ≤ d) :
    ekrUp n k d (starVector d S) =
      (Nat.choose (k - S.card) (d - S.card) : ℝ) • starVector k S := by
  apply PiLp.ext
  intro A
  have hu : IsUniformFamily d (A.val.powersetCard d) :=
    fun _ h => (Finset.mem_powersetCard.mp h).2
  rw [ekrUp_apply, real_inner_comm, inner_star_familyVector hu, PiLp.smul_apply,
    starVector_apply, smul_eq_mul]
  unfold subsetDegree
  by_cases h : S ⊆ A.val
  · rw [Finset.card_filter_powersetCard_subset S A.val d h hs, ekrSlice_card, ite_eq_left h, mul_one]
  · have he : (A.val.powersetCard d).filter (fun R => S ⊆ R) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro R hr
      obtain ⟨hR, hSR⟩ := Finset.mem_filter.mp hr
      exact h (hSR.trans (Finset.mem_powersetCard.mp hR).1)
    rw [he, Finset.card_empty, Nat.cast_zero, ite_eq_right h, mul_zero]

theorem ekrUp_level (n k d i : ℕ) (hi : i ≤ d + 1) :
    starLevel n d i ≤ (starLevel n k i).comap (ekrUp n k d) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hs, rfl⟩
  change ekrUp n k d (starVector d S) ∈ starLevel n k i
  rw [ekrUp_star k S (by omega : S.card ≤ d)]
  exact Submodule.smul_mem _ _ (starVector_mem_level k hs)

/-- The down map is particularly simple in the avoidance generators. -/
theorem ekrDown_avoid (S : Finset (Fin n)) (hd : d ≤ k) :
    ekrDown n k d (avoidVector k S) =
      (Nat.choose (n - S.card - d) (k - d) : ℝ) • avoidVector d S := by
  apply PiLp.ext
  intro D
  have hD : D.val.card ≤ k := (ekrSlice_card D).le.trans hd
  rw [ekrDown_apply, inner_star_avoid _ _ hD, ekrSlice_card, PiLp.smul_apply,
    avoidVector_apply, smul_eq_mul]
  by_cases h : Disjoint D.val S <;> simp [h]

/-- Change from avoidance to star generators triangularly on both slices.
Only lower levels occur in the change-of-generators errors. -/
theorem ekrDown_star_mod_lower (hd : d ≤ k) (i : ℕ) :
    ∀ S : Finset (Fin n), S.card = i →
      ekrDown n k d (starVector k S) -
        (Nat.choose (n - i - d) (k - d) : ℝ) • starVector d S ∈ starLevel n d i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro S hS
    have hm : starLevel n k i ≤ (starLevel n d i).comap (ekrDown n k d) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨R, hr, rfl⟩
      change ekrDown n k d (starVector k R) ∈ starLevel n d i
      have he := starLevel_mono n d hr.le (ih R.card hr R rfl)
      have ha := (starLevel n d i).add_mem he
        ((starLevel n d i).smul_mem (Nat.choose (n - R.card - d) (k - d) : ℝ)
          (starVector_mem_level d hr))
      rwa [sub_add_cancel] at ha
    subst i
    have hmap : ekrDown n k d (avoidVector k S - (-1 : ℝ) ^ S.card • starVector k S) ∈
        starLevel n d S.card := hm (avoidVector_triangular k S)
    have he := (starLevel n d S.card).sub_mem
      ((starLevel n d S.card).smul_mem (Nat.choose (n - S.card - d) (k - d) : ℝ)
        (avoidVector_triangular d S)) hmap
    rw [map_sub, map_smul, ekrDown_avoid S hd, smul_sub, sub_sub_sub_cancel_left,
      smul_comm (Nat.choose (n - S.card - d) (k - d) : ℝ), ← smul_sub] at he
    exact ((starLevel n d S.card).smul_mem_iff
      (pow_ne_zero S.card (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0)))).mp he

end Inclusion

section DegreeForm

variable {n k d : ℕ}

theorem StarTriangular.maps_level {T : EkrSpace n k →ₗ[ℝ] EkrSpace n k} {c : ℕ → ℝ}
    (h : StarTriangular T c) {i : ℕ} (hi : i ≤ k) {x : EkrSpace n k}
    (hx : x ∈ starLevel n k i) : T x ∈ starLevel n k i := by
  have he := h.on_level hi x (starLevel_mono n k (Nat.le_succ i) hx)
  have ha := (starLevel n k i).add_mem he ((starLevel n k i).smul_mem (c i) hx)
  rwa [sub_add_cancel] at ha

/-- The operator Wᵀ M W in Lemma 3.3. -/
def ekrDegreeMap (n k d : ℕ) : EkrSpace n k →ₗ[ℝ] EkrSpace n k :=
  (ekrUp n k d).comp ((ekrKneser n d).comp (ekrDown n k d))

theorem inner_ekrDegreeMap (d : ℕ) (x y : EkrSpace n k) :
    inner ℝ x (ekrDegreeMap n k d y) =
      inner ℝ (ekrDown n k d x) (ekrKneser n d (ekrDown n k d y)) :=
  inner_ekrUp x (ekrKneser n d (ekrDown n k d y))

theorem ekrDegreeMap_symmetric (n k d : ℕ) : (ekrDegreeMap n k d).IsSymmetric := by
  intro x y
  rw [real_inner_comm y, inner_ekrDegreeMap, inner_ekrDegreeMap,
    real_inner_comm (ekrKneser n d (ekrDown n k d x)), ekrKneser_symmetric n d _ _]

def ekrDegreeCoeff (n k d i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (Nat.choose (k - i) (d - i) : ℝ) *
    (Nat.choose (n - d - i) (d - i) : ℝ) * (Nat.choose (n - d - i) (k - d) : ℝ)

/-- Multiply the three leading coefficients modulo lower stars.
This computes the coefficient directly without a binomial inversion. -/
theorem ekrDegreeMap_triangular (n : ℕ) (hd : d ≤ k) :
    StarTriangular (ekrDegreeMap n k d)
      (fun i => if i ≤ d then ekrDegreeCoeff n k d i else 0) := by
  intro S _
  by_cases hs : S.card ≤ d
  · simp only [ite_eq_left hs]
    let b : ℝ := Nat.choose (n - S.card - d) (k - d)
    let a := ekrKneserCoeff n d S.card
    let u : ℝ := Nat.choose (k - S.card) (d - S.card)
    have hup := ekrUp_level n k d S.card (by omega)
    have he₁ : ekrUp n k d (ekrKneser n d
        (ekrDown n k d (starVector k S) - b • starVector d S)) ∈ starLevel n k S.card :=
      hup ((ekrKneser_triangular n d).maps_level hs (ekrDown_star_mod_lower hd S.card S rfl))
    have he₂ : ekrUp n k d (ekrKneser n d (starVector d S) - a • starVector d S) ∈
        starLevel n k S.card := hup (ekrKneser_triangular n d S hs)
    rw [map_sub, map_smul, map_sub, map_smul] at he₁
    rw [map_sub, map_smul, ekrUp_star k S hs] at he₂
    have he := (starLevel n k S.card).add_mem he₁ ((starLevel n k S.card).smul_mem b he₂)
    rw [smul_sub, sub_add_sub_cancel] at he
    have hcoeff : b * (a * u) = ekrDegreeCoeff n k d S.card := by
      unfold b a u ekrKneserCoeff ekrDegreeCoeff
      rw [show n - S.card - d = n - d - S.card by omega]
      ac_rfl
    rw [← hcoeff, mul_smul, mul_smul]
    exact he
  · simp only [ite_eq_right hs, zero_smul, sub_zero]
    have hlt : d + 1 ≤ S.card := by omega
    exact starLevel_mono n k hlt (ekrUp_level n k d (d + 1) le_rfl
      (mem_starLevel_last (ekrKneser n d (ekrDown n k d (starVector k S)))))

def ekrDegreeVector (d : ℕ) (F : Finset (Finset (Fin n))) : EkrSpace n d :=
  WithLp.toLp 2 fun D : EkrSlice n d => (subsetDegree F D.val : ℝ)

theorem ekrDegreeVector_eq {F : Finset (Finset (Fin n))} (hu : IsUniformFamily k F) (d : ℕ) :
    ekrDegreeVector d F = ekrDown n k d (familyVector k F) :=
  PiLp.ext fun D : EkrSlice n d => (ekrDown_familyVector hu D).symm

/-- The quadratic part of Lemma 3.3 evaluated on the original family,
with exactly the same weights as in the Kneser identity. -/
theorem degree_form_weight_sum {F : Finset (Finset (Fin n))} (hu : IsUniformFamily k F)
    (hd : d ≤ k) :
    inner ℝ (ekrDegreeVector d F) (ekrKneser n d (ekrDegreeVector d F)) =
      ∑ i ∈ Finset.range (d + 1), ekrDegreeCoeff n k d i * familyWeight k F i := by
  rw [ekrDegreeVector_eq hu, ← inner_ekrDegreeMap,
    family_quadratic_of_star_triangular F (ekrDegreeMap_symmetric n k d)
      (ekrDegreeMap_triangular n hd)]
  let f := fun i => (if i ≤ d then ekrDegreeCoeff n k d i else 0) * familyWeight k F i
  calc
    _ = ∑ i ∈ Finset.range (d + 1), f i := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))
      intro i _ hi
      have hi' : ¬i ≤ d := fun h => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [f, hi']
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp only [f, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-- Ordered disjoint pairs, in the unbundled notation of the specification.
This is the quadratic term before shifting the degrees by the threshold. -/
theorem disjoint_degree_sum_eq_weights {F : Finset (Finset (Fin n))}
    (hu : IsUniformFamily k F) (hd : d ≤ k) :
    (∑ D ∈ uniformSubsets n d, ∑ B ∈ uniformSubsets n d,
      if Disjoint B D then (subsetDegree F D : ℝ) * (subsetDegree F B : ℝ) else 0) =
      ∑ i ∈ Finset.range (d + 1), ekrDegreeCoeff n k d i * familyWeight k F i := by
  rw [← degree_form_weight_sum hu hd]
  let pair := fun D B : Finset (Fin n) =>
    if Disjoint B D then (subsetDegree F D : ℝ) * (subsetDegree F B : ℝ) else 0
  change (∑ D ∈ uniformSubsets n d, ∑ B ∈ uniformSubsets n d, pair D B) = _
  rw [← Finset.sum_coe_sort (uniformSubsets n d)
    (fun D => ∑ B ∈ uniformSubsets n d, pair D B), PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro D _
  rw [← Finset.sum_coe_sort (uniformSubsets n d) (pair D.val), Real.inner_apply,
    ekrKneser_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro B _
  rw [Real.inner_apply, avoidVector_apply]
  by_cases h : Disjoint B.val D.val <;> simp [pair, h, ekrDegreeVector, PiLp.toLp_apply]

end DegreeForm

end T0EKR.Proofs

end
