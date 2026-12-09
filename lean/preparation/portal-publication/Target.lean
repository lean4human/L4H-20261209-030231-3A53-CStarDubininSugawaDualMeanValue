import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

/-- Product of a nonempty list of factors, with zero as the unused empty-list value. -/
def KrishnaDualMeanValue.factorProd {A : Type*} [Mul A] [Zero A] : List A → A
  | [] => 0
  | [x] => x
  | x :: tail@(_ :: _) => x * KrishnaDualMeanValue.factorProd tail

def KrishnaDualMeanValue.poly {A : Type*} [NonUnitalCommRing A] {n : ℕ}
    (a : Fin n → A) (z : A) : A :=
  KrishnaDualMeanValue.factorProd (List.ofFn fun i => z - a i)

def KrishnaDualMeanValue.deriv {A : Type*} [NonUnitalCommRing A] {n : ℕ}
    (a : Fin n → A) (z : A) : A :=
  ∑ j : Fin n, KrishnaDualMeanValue.factorProd ((List.ofFn fun i => z - a i).eraseIdx j)

/-- Krishna, arXiv:2206.08154v1, Conjecture 3.1. -/
def wishpool_target_prop : Prop :=
  ∀ (A : Type) [NonUnitalCommCStarAlgebra A] (n : ℕ), 2 ≤ n →
    ∀ (a : Fin n → A) (z : A), KrishnaDualMeanValue.deriv a z ≠ 0 →
      ∃ w : A, KrishnaDualMeanValue.deriv a w = 0 ∧
        ‖KrishnaDualMeanValue.deriv a z‖ / (n : ℝ) ≤
          ‖KrishnaDualMeanValue.poly a z - KrishnaDualMeanValue.poly a w‖ / ‖z - w‖
