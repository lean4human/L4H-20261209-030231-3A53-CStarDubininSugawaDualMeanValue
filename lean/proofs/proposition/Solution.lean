-- trureturing-ref: 150fa8326d7ceb83d193426db10090878718f520
import Target
import D5.S3.Quantum.Algebra.CStarDualMeanValue

open scoped BigOperators

private theorem factorProd_eq_prod {A : Type*} [MonoidWithZero A] (factors : List A)
    (hne : factors ≠ []) : KrishnaDualMeanValue.factorProd factors = factors.prod := by
  induction factors with
  | nil => exact (hne rfl).elim
  | cons x tail ih =>
    cases tail with
    | nil => simp [KrishnaDualMeanValue.factorProd]
    | cons y ys =>
      rw [KrishnaDualMeanValue.factorProd, List.prod_cons, ih (by simp)]

private theorem poly_eq_orderedPoly {A : Type} [CommCStarAlgebra A] {n : ℕ}
    (hn : 2 ≤ n) (a : Fin n → A) (z : A) :
    KrishnaDualMeanValue.poly a z = D5.S3.Quantum.Algebra.CStarDualMeanValue.orderedPoly a z := by
  apply factorProd_eq_prod
  intro h
  have hlen := congrArg List.length h
  simp at hlen
  omega

private theorem deriv_eq_orderedDeriv {A : Type} [CommCStarAlgebra A] {n : ℕ}
    (hn : 2 ≤ n) (a : Fin n → A) (z : A) :
    KrishnaDualMeanValue.deriv a z = D5.S3.Quantum.Algebra.CStarSchoenberg.orderedDeriv a z := by
  unfold KrishnaDualMeanValue.deriv D5.S3.Quantum.Algebra.CStarSchoenberg.orderedDeriv
  apply Finset.sum_congr rfl
  intro j _
  apply factorProd_eq_prod
  intro h
  have hlen := congrArg List.length h
  have hj := j.isLt
  simp [List.length_eraseIdx, hj] at hlen
  omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Quantum.Algebra.CStarDualMeanValue.result
  intro A _ n hn a z hz
  have hcase := h A n hn a z
  simp only [poly_eq_orderedPoly hn, deriv_eq_orderedDeriv hn] at hcase
  exact hcase hz
