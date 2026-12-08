import Target

open Polynomial

universe u

private theorem iterate_square {K : Type*} [CommMonoid K] (n : ℕ) (x : K) :
    (fun y : K => y ^ 2)^[n] x = x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]

private theorem polynomial_eq_of_values {K : Type*} [Field K] [Infinite K]
    {p q : K[X]} (h : ∀ x : K, p.eval x = q.eval x) : p = q :=
  p.eq_of_infinite_eval_eq q (Set.infinite_univ.mono (fun x _ => h x))

/-- Swapping the variables makes the parameter degree the outer polynomial degree. -/
private theorem swapped_eval {K : Type*} [Field K] (P : K[X][X]) (x y : K) :
    (Bivariate.swap P).evalEval x y = P.evalEval y x := by
  simpa only [coe_aevalAeval_eq_evalEval] using Bivariate.aevalAeval_swap x y P

/-- Commuting with a power map of degree at least two forces parameter degree zero. -/
private theorem commuting_family_fixed {K : Type*} [Field K] [Infinite K]
    (P : K[X][X]) (e : ℕ) (he : 1 < e)
    (h : ∀ t x : K, (P.evalEval t x) ^ e = P.evalEval t (x ^ e)) :
    ∃ Q : K[X], ∀ t x : K, P.evalEval t x = Q.eval x := by
  let R := Bivariate.swap P
  let substitute := compRingHom (X ^ e : K[X])
  have hmap (x : K) :
      (evalRingHom x).comp substitute = evalRingHom (x ^ e) := by
    ext
    · simp [substitute]
    · simp [substitute]
  have hidentity : R.map substitute = R ^ e := by
    have hs (x : K) :
        (R.map substitute).map (evalRingHom x) = (R ^ e).map (evalRingHom x) := by
      apply polynomial_eq_of_values
      intro t
      rw [map_map, hmap, map_evalRingHom_eval, map_evalRingHom_eval, evalEval_pow]
      unfold R
      rw [swapped_eval, swapped_eval]
      exact (h t x).symm
    apply Polynomial.ext
    intro i
    apply polynomial_eq_of_values
    intro x
    simpa only [coeff_map, coe_evalRingHom] using
      congrArg (fun p : K[X] => p.coeff i) (hs x)
  have hdegree : e * R.natDegree ≤ R.natDegree := by
    rw [← natDegree_pow, ← hidentity]
    exact natDegree_map_le
  have hzero : R.natDegree = 0 := by
    by_contra hne
    have hlt := Nat.mul_lt_mul_of_pos_right he (Nat.pos_of_ne_zero hne)
    exact (not_lt_of_ge hdegree) (by simpa using hlt)
  refine ⟨R.coeff 0, fun t x => ?_⟩
  calc
    P.evalEval t x = R.evalEval x t := (swapped_eval P x t).symm
    _ = (C (R.coeff 0)).evalEval x t :=
      congrArg (fun p => p.evalEval x t) (eq_C_of_natDegree_eq_zero hzero)
    _ = (R.coeff 0).eval x := evalEval_C x t _

private theorem no_power_divisibility {a b : ℕ} (hb : b.Prime)
    (hab : ¬ b ∣ a) (hb2 : ¬ b ∣ 2) (m n : ℕ) (Q : ℕ) :
    a * 2 ^ m ≠ Q * (b * 2 ^ n) := by
  intro h
  apply (hb.dvd_mul.mp (show b ∣ a * 2 ^ m from ⟨Q * 2 ^ n, by rw [h]; ac_rfl⟩)).elim hab
  exact fun hpow => hb2 (hb.dvd_of_dvd_pow hpow)

private theorem no_power_relation {K : Type*} [Field K] [Infinite K]
    (Q : K[X]) (m n : ℕ)
    (h : ∀ t : K, t ^ (3 * 2 ^ m) = Q.eval (t ^ (5 * 2 ^ n)) ∨
      t ^ (5 * 2 ^ m) = Q.eval (t ^ (3 * 2 ^ n))) : False := by
  let A : K[X] := X ^ (3 * 2 ^ m) - Q.comp (X ^ (5 * 2 ^ n))
  let B : K[X] := X ^ (5 * 2 ^ m) - Q.comp (X ^ (3 * 2 ^ n))
  have hzero : A * B = 0 := by
    apply polynomial_eq_of_values
    intro t
    rcases h t with ht | ht
    · simp [A, eval_comp, ht]
    · simp [B, eval_comp, ht]
  rcases mul_eq_zero.mp hzero with hA | hB
  · have hdeg := congrArg natDegree (sub_eq_zero.mp hA)
    simp only [natDegree_X_pow, natDegree_comp] at hdeg
    exact no_power_divisibility (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 3)
      (by decide) m n Q.natDegree hdeg
  · have hdeg := congrArg natDegree (sub_eq_zero.mp hB)
    simp only [natDegree_X_pow, natDegree_comp] at hdeg
    exact no_power_divisibility (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 5)
      (by decide) m n Q.natDegree hdeg

private theorem infinitely_many_hits {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    Set.Infinite {t : K | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      (t ^ 3) ^ (2 ^ m) = 1 ∧ (t ^ 5) ^ (2 ^ n) = 1} := by
  classical
  intro hfinite
  let r := hfinite.toFinset.card + 1
  have hr : 0 < r := Nat.succ_pos _
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (2 ^ r)
  have hsubset : nthRootsFinset (2 ^ r) (1 : K) ⊆ hfinite.toFinset := by
    intro t ht
    rw [Set.Finite.mem_toFinset]
    have ht' := (mem_nthRootsFinset (by positivity : 0 < 2 ^ r) (1 : K)).mp ht
    exact ⟨r, r, hr, hr, by rw [← pow_mul, mul_comm, pow_mul, ht', one_pow],
      by rw [← pow_mul, mul_comm, pow_mul, ht', one_pow]⟩
  have hcard := Finset.card_le_card hsubset
  rw [hζ.card_nthRootsFinset] at hcard
  exact (Nat.lt_two_pow_self (n := r)).not_ge (hcard.trans (Nat.le_succ _))

/-- The family x squared with marked sections X cubed and X to the fifth refutes the claim. -/
theorem wishpool_disproof : ¬ wishpool_target_prop.{u} := by
  intro conjecture
  let L := ULift.{u} ℚ
  have : CharZero L := ⟨fun a b hab =>
    Nat.cast_injective (R := ℚ) (by
      simpa using congrArg (ULift.ringEquiv : L ≃+* ℚ) hab)⟩
  let K := AlgebraicClosure L
  have hf (t : K) : Collision28.family 2 (fun _ => 0) t = fun y => y ^ 2 := by
    funext x
    simp [Collision28.family, Collision28.markedValue]
  have h := conjecture L 2 (by decide) (fun _ => 0) (X ^ 3) (X ^ 5) 1
  simp only [hf, Collision28.markedValue, eval₂_pow, eval₂_X, eval₂_one, iterate_square] at h
  rcases h (infinitely_many_hits (K := K)) with h₁ | h₂
  · obtain ⟨g, k, m, n, hk, hg⟩ := h₁
    let P := g.map (mapRingHom (algebraMap L K))
    have hspecialize (t x : K) :
        (Collision28.specialize g t).eval x = P.evalEval t x := by
      rw [Collision28.specialize, eval_map, eval₂_eval₂RingHom_apply]
    have hcomm (t x : K) : (P.evalEval t x) ^ (2 ^ k) = P.evalEval t (x ^ (2 ^ k)) := by
      have heq := congrFun (hg t).1 x
      simp only [Function.comp_apply, iterate_square, hspecialize] at heq
      exact heq
    obtain ⟨Q, hQ⟩ := commuting_family_fixed P (2 ^ k)
      (one_lt_pow₀ (by decide) (Nat.ne_of_gt hk)) hcomm
    apply no_power_relation Q m n
    intro t
    simpa only [hspecialize, hQ, ← pow_mul] using (hg t).2
  · obtain ⟨k, _, h | h⟩ := h₂
    · simpa [zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))] using h (0 : K)
    · simpa [zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))] using h (0 : K)
