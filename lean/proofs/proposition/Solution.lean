import Target

open Matrix

private abbrev Witness.Letters (d : ℕ) := Fin d × Fin d

private noncomputable def Witness.diagWeight {d : ℕ} (i : Letters d) : ℂ :=
  if i.1 = i.2 then 1 else 0

private noncomputable def Witness.D (d : ℕ) : Matrix (Letters d) (Letters d) ℂ :=
  diagonal diagWeight

private noncomputable def Witness.J (d : ℕ) : Matrix (Letters d) (Letters d) ℂ :=
  vecMulVec diagWeight diagWeight

private noncomputable def Witness.S (d : ℕ) : Matrix (Letters d) (Letters d) ℂ :=
  Matrix.of fun i j => if i = j.swap then 1 else 0

private noncomputable def Witness.P (d : ℕ) : Matrix (Letters d) (Letters d) ℂ :=
  (2 : ℂ)⁻¹ • (1 + S d)

/-- The matrix dI minus the all-ones matrix on equal-index tensors. -/
private noncomputable def Witness.B (d : ℕ) : Matrix (Letters d) (Letters d) ℂ :=
  (d : ℂ) • D d - J d

private def Witness.partialTranspose {d : ℕ}
    (A : Matrix (Letters d) (Letters d) ℂ) : Matrix (Letters d) (Letters d) ℂ :=
  Matrix.of fun i j => A (i.1, j.2) (j.1, i.2)

private theorem Witness.left_swap {d : ℕ} (A : Matrix (Letters d) (Letters d) ℂ)
    (i j : Letters d) : (S d * A) i j = A i.swap j := by
  classical
  simp [S, Matrix.mul_apply, ← Prod.swap_inj (p := i)]

private theorem Witness.right_swap {d : ℕ} (A : Matrix (Letters d) (Letters d) ℂ)
    (i j : Letters d) : (A * S d) i j = A i j.swap := by
  classical
  simp [S, Matrix.mul_apply]

private theorem Witness.selfAdjoint (d : ℕ) : (B d).IsHermitian := by
  show (B d)ᴴ = B d
  ext i j
  simp only [B, D, J, Matrix.conjTranspose_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i.1 = i.2 <;> simp [diagWeight, hi]
  · by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;>
      simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij), diagWeight, hi, hj]

private theorem Witness.diagonal_idempotent (d : ℕ) : D d * D d = D d := by
  rw [D, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  simp [diagWeight]

private theorem Witness.diagonal_ones (d : ℕ) : D d * J d = J d := by
  ext i j
  by_cases hi : i.1 = i.2 <;> simp [D, J, Matrix.diagonal_mul, vecMulVec_apply, diagWeight, hi]

private theorem Witness.ones_diagonal (d : ℕ) : J d * D d = J d := by
  ext i j
  by_cases hj : j.1 = j.2 <;> simp [D, J, Matrix.mul_diagonal, vecMulVec_apply, diagWeight, hj]

private theorem Witness.ones_square (d : ℕ) : J d * J d = (d : ℂ) • J d := by
  have h : (diagWeight : Letters d → ℂ) ⬝ᵥ diagWeight = (d : ℂ) := by
    simp [dotProduct, diagWeight, Fintype.sum_prod_type, Finset.sum_ite_eq]
  rw [J, Matrix.vecMulVec_mul_vecMulVec, h]
  ext i j
  simp [vecMulVec_apply, mul_left_comm]

private theorem Witness.square (d : ℕ) : B d * B d = (d : ℂ) • B d := by
  simp only [B, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    diagonal_idempotent, diagonal_ones, ones_diagonal, ones_square, smul_sub]
  abel

private theorem Witness.projection_square (d : ℕ) : P d * P d = P d := by
  have h : S d * S d = 1 := by
    ext i j
    rw [left_swap]
    simp [S, Matrix.one_apply]
  rw [P, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, h]
  simp only [one_mul, mul_one, smul_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem Witness.project_D (d : ℕ) : P d * D d = D d := by
  have h : S d * D d = D d := by
    ext i j
    rw [left_swap]
    by_cases hi : i.1 = i.2
    · rw [show i.swap = i from Prod.ext hi.symm hi]
    · simp [D, diagonal_apply, diagWeight, hi, Ne.symm hi]
  rw [P, Matrix.smul_mul, add_mul, one_mul, h]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem Witness.D_project (d : ℕ) : D d * P d = D d := by
  have h : D d * S d = D d := by
    ext i j
    rw [right_swap]
    by_cases hj : j.1 = j.2
    · rw [show j.swap = j from Prod.ext hj.symm hj]
    · by_cases h : i = j.swap
      · subst i
        simp [D, diagonal_apply, diagWeight, Ne.symm hj]
      · by_cases hij : i = j
        · subst i
          simp [D, diagonal_apply, diagWeight, hj]
        · simp [D, h, hij]
  rw [P, Matrix.mul_smul, mul_add, mul_one, h]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem Witness.project_S (d : ℕ) : P d * S d = P d := by
  have h : S d * S d = 1 := by
    ext i j
    rw [left_swap]
    simp [S, Matrix.one_apply]
  rw [P, Matrix.smul_mul, add_mul, one_mul, h, add_comm]

private theorem Witness.transpose_D (d : ℕ) : partialTranspose (D d) = D d := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [partialTranspose, D, diagonal_apply, diagWeight]
  aesop

private theorem Witness.transpose_J (d : ℕ) : partialTranspose (J d) = S d := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [partialTranspose, J, S, vecMulVec_apply, diagWeight]
  aesop

private theorem Witness.compress (d : ℕ) :
    P d * partialTranspose ((d : ℂ) • B d) * P d =
      (d : ℂ) • ((d : ℂ) • D d - P d) := by
  have h : partialTranspose ((d : ℂ) • B d) =
      (d : ℂ) • ((d : ℂ) • partialTranspose (D d) - partialTranspose (J d)) := rfl
  rw [h, transpose_D, transpose_J]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
    project_D, project_S, D_project, projection_square]

private noncomputable def Witness.value {d : ℕ} (i : Letters d) : ℝ :=
  if i.1 = i.2 then (d : ℝ) * ((d : ℝ) - 1)
  else if i.1 < i.2 then -(d : ℝ) else 0

private noncomputable def Witness.orient {d : ℕ} (i : Letters d) : ℂ :=
  if i.1 ≤ i.2 then 1 else -1

private noncomputable def Witness.off {d : ℕ} (i : Letters d) : ℂ :=
  if i.1 = i.2 then 0 else 1

/-- The change of basis has a Hadamard block for each pair of distinct labels. -/
private noncomputable def Witness.Q (d : ℕ) : Matrix (Letters d) (Letters d) ℂ :=
  diagonal orient + diagonal off * S d

private theorem Witness.Q_entry {d : ℕ} (i j : Letters d) :
    Q d i j = (if i = j then orient i else 0) +
      off i * (if i = j.swap then 1 else 0) := by
  simp [Q, S, diagonal_apply, Matrix.diagonal_mul]

private theorem Witness.Q_mul {d : ℕ} (A : Matrix (Letters d) (Letters d) ℂ)
    (i j : Letters d) :
    (Q d * A) i j = orient i * A i j + off i * A i.swap j := by
  rw [Q, add_mul, mul_assoc]
  simp only [Matrix.add_apply, Matrix.diagonal_mul, left_swap]

private theorem Witness.Q_square (d : ℕ) :
    Q d * Q d = diagonal (fun i => if i.1 = i.2 then (1 : ℂ) else 2) := by
  ext i j
  rw [Q_mul, Q_entry i j, Q_entry i.swap j]
  have hs : i.swap = j.swap ↔ i = j := Prod.swap_inj
  have hs' : i.swap = j ↔ i = j.swap := by
    rw [← Prod.swap_inj (p := i.swap), Prod.swap_swap]
  simp only [diagonal_apply, hs, hs']
  by_cases hij : i = j
  · subst j
    by_cases h : i.1 = i.2
    · simp [orient, off, h]
    · have hi : i ≠ i.swap := fun he => h (congrArg Prod.fst he)
      by_cases hlt : i.1 < i.2
      · simp [orient, off, h, hi, Ne.symm h, hlt.le]
        norm_num
      · have hgt : i.2 < i.1 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)
        simp [orient, off, h, hi, Ne.symm h, not_le_of_gt hgt]
        norm_num
  · by_cases his : i = j.swap
    · subst i
      have h : j.1 ≠ j.2 := fun he => hij (Prod.ext he.symm he)
      by_cases hlt : j.1 < j.2
      · simp [orient, off, h, Ne.symm h, hij, hlt.le, not_le_of_gt hlt]
      · have hgt : j.2 < j.1 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)
        simp [orient, off, h, Ne.symm h, hij, hgt.le, not_le_of_gt hgt]
    · simp [hij, his]

private theorem Witness.Q_unit (d : ℕ) : IsUnit (Q d) := by
  apply isUnit_of_mul_isUnit_left (y := Q d)
  rw [Q_square, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  split_ifs <;> exact isUnit_iff_ne_zero.mpr (by norm_num)

private theorem Witness.spectrum (d : ℕ) :
    ((d : ℂ) • ((d : ℂ) • D d - P d)) * Q d =
      Q d * diagonal (fun i => (value i : ℂ)) := by
  ext i j
  simp only [Matrix.smul_mul, sub_mul, P, add_mul, one_mul, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul, D, left_swap]
  rw [Q_entry i j, Q_entry i.swap j]
  have hs : i.swap = j.swap ↔ i = j := Prod.swap_inj
  have hs' : i.swap = j ↔ i = j.swap := by
    rw [← Prod.swap_inj (p := i.swap), Prod.swap_swap]
  simp only [hs, hs']
  by_cases hij : i = j
  · subst j
    by_cases h : i.1 = i.2
    · rcases i with ⟨a, b⟩
      change a = b at h
      subst b
      simp [orient, off, diagWeight, value]
      exact Or.inl (by norm_num)
    · have hi : i ≠ i.swap := fun he => h (congrArg Prod.fst he)
      by_cases hlt : i.1 < i.2
      · simp [orient, off, diagWeight, value, h, hi, Ne.symm h, hlt, hlt.le]
        ring
      · have hgt : i.2 < i.1 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)
        simp [orient, off, diagWeight, value, h, hi, Ne.symm h, hlt, not_le_of_gt hgt]
  · by_cases his : i = j.swap
    · subst i
      have h : j.1 ≠ j.2 := fun he => hij (Prod.ext he.symm he)
      by_cases hlt : j.1 < j.2
      · simp [orient, off, diagWeight, value, h, Ne.symm h, hij, hlt, hlt.le]
        ring
      · have hgt : j.2 < j.1 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)
        simp [orient, off, diagWeight, value, h, Ne.symm h, hij, hlt, not_le_of_gt hgt]
    · simp [hij, his]

private theorem Witness.support (d : ℕ) : P d * ((d : ℂ) • B d) * P d = (d : ℂ) • B d := by
  have h₁ : D d * B d = B d := by
    simp [B, mul_sub, diagonal_idempotent, diagonal_ones]
  have h₂ : B d * D d = B d := by
    simp [B, sub_mul, diagonal_idempotent, ones_diagonal]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    P d * B d * P d = P d * (D d * B d * D d) * P d := by rw [h₁, h₂]
    _ = (P d * D d) * B d * (D d * P d) := by simp only [mul_assoc]
    _ = B d := by rw [project_D, D_project, h₁, h₂]

private theorem Witness.compressed_hermitian (d : ℕ) :
    ((d : ℂ) • ((d : ℂ) • D d - P d)).IsHermitian := by
  have hD : (D d).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext i
    by_cases h : i.1 = i.2 <;> simp [diagWeight, h]
  have hS : (S d).IsHermitian := by
    show (S d)ᴴ = S d
    ext i j
    have hs : j = i.swap ↔ i = j.swap := by
      rw [← Prod.swap_inj (p := j), Prod.swap_swap, eq_comm]
    by_cases h : i = j.swap <;> simp [S, hs, h]
  have hP : (P d).IsHermitian := by
    apply (Matrix.isHermitian_one.add hS).smul
    simp [IsSelfAdjoint]
  have hScalar : IsSelfAdjoint (d : ℂ) := by simp [IsSelfAdjoint]
  exact ((hD.smul hScalar).sub hP).smul hScalar

open scoped ComplexOrder in
theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro d hd
  dsimp only
  have hp : (Matrix.of fun i j : Witness.Letters d =>
      ((if i = j then (1 : ℂ) else 0) + (if i = j.swap then 1 else 0)) / 2) =
        Witness.P d := by
    ext i j
    simp [Witness.P, Witness.S, Matrix.one_apply, div_eq_mul_inv, mul_comm]
  rw [hp]
  let X := (d : ℂ) • Witness.B d
  let eigenvalues := Witness.value (d := d)
  let negativeIndices := Finset.univ.filter (fun i : Witness.Letters d => i.1 < i.2)
  have hX : X.PosSemidef := by
    have h : X = (Witness.B d)ᴴ * Witness.B d := by
      rw [(Witness.selfAdjoint d).eq, Witness.square]
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  refine ⟨X, eigenvalues, negativeIndices, hX.isHermitian, ?_, Witness.support d, ?_, ?_, ?_, ?_⟩
  · intro v
    exact (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg v)).1
  · change (Witness.P d * Witness.partialTranspose ((d : ℂ) • Witness.B d) *
        Witness.P d).IsHermitian
    rw [Witness.compress]
    exact Witness.compressed_hermitian d
  · let W := (d : ℂ) • ((d : ℂ) • Witness.D d - Witness.P d)
    let E := diagonal (fun i => (eigenvalues i : ℂ))
    change (Witness.P d * Witness.partialTranspose ((d : ℂ) • Witness.B d) *
        Witness.P d).charpoly = _
    rw [Witness.compress]
    change W.charpoly = _
    obtain ⟨Q, hQ⟩ := Witness.Q_unit d
    have h : W * (Q : Matrix _ _ ℂ) = Q.val * E := by
      rw [hQ]
      exact Witness.spectrum d
    have hw : W = Q.val * E * Q.val⁻¹ := by
      rw [← h, mul_assoc]
      simp
    rw [hw, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]
  · intro i
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    change i ∈ Finset.univ.filter _ ↔ Witness.value i < 0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Witness.value]
    by_cases h : i.1 = i.2
    · simp [h, mul_nonneg (by linarith : 0 ≤ (d : ℝ)) (by linarith : 0 ≤ (d : ℝ) - 1)]
    · simp only [h, ite_false]
      split_ifs with hlt <;> simp_all
      linarith
  · have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin d)))
    simpa [negativeIndices, Nat.choose_two_right] using h
