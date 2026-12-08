import Mathlib

open Polynomial

universe u

/-- Evaluate a marked polynomial in the fixed algebraic closure of the base field. -/
noncomputable def Collision28.markedValue {L : Type u} [Field L]
    (a : L[X]) (parameter : AlgebraicClosure L) : AlgebraicClosure L :=
  a.eval₂ (algebraMap L (AlgebraicClosure L)) parameter

/-- The normal form is monic of degree d and has zero coefficient at degree d - 1. -/
noncomputable def Collision28.family {L : Type u} [Field L] (d : ℕ)
    (c : Fin (d - 1) → L[X]) (parameter x : AlgebraicClosure L) : AlgebraicClosure L :=
  x ^ d + ∑ i : Fin (d - 1), Collision28.markedValue (c i) parameter * x ^ (i : ℕ)

/-- Specialize a polynomial family at a parameter in the algebraic closure. -/
noncomputable def Collision28.specialize {L : Type u} [Field L] (g : L[X][X])
    (parameter : AlgebraicClosure L) : (AlgebraicClosure L)[X] :=
  g.map (eval₂RingHom (algebraMap L (AlgebraicClosure L)) parameter)

/-- Asgarli–Ghioca, arXiv:2508.06279v2, Remark 2.8 with Conjecture 2.6 (1)–(2). -/
def wishpool_target_prop : Prop :=
  ∀ (L : Type u) [Field L] [CharZero L] (d : ℕ) (_ : 2 ≤ d)
    (c : Fin (d - 1) → L[X]) (α₁ α₂ β : L[X]),
    let f := Collision28.family d c
    let a₁ := Collision28.markedValue α₁
    let a₂ := Collision28.markedValue α₂
    let b := Collision28.markedValue β
    Set.Infinite {parameter : AlgebraicClosure L |
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
        (f parameter)^[m] (a₁ parameter) = b parameter ∧
        (f parameter)^[n] (a₂ parameter) = b parameter} →
    (∃ (g : L[X][X]) (k m n : ℕ), 0 < k ∧
      ∀ parameter : AlgebraicClosure L,
        let G := (Collision28.specialize g parameter).eval
        (f parameter)^[k] ∘ G = G ∘ (f parameter)^[k] ∧
        ((f parameter)^[m] (a₁ parameter) = G ((f parameter)^[n] (a₂ parameter)) ∨
         (f parameter)^[m] (a₂ parameter) = G ((f parameter)^[n] (a₁ parameter)))) ∨
    (∃ k : ℕ, 0 < k ∧
      ((∀ parameter, (f parameter)^[k] (a₁ parameter) = b parameter) ∨
       (∀ parameter, (f parameter)^[k] (a₂ parameter) = b parameter)))
