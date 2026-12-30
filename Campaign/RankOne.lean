import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! # Averaging finite sums of rank-one updates

For each weight, a finite family of permutations averages it to one,
leaving every other weight fixed. No group action is required.
The two vectors in a rank-one term may be different.
-/

noncomputable section
namespace Campaign.RankOne
open Finset Matrix
open scoped Classical
variable {R : Type*} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The extra row makes the update affine even when A is singular. -/
theorem affine_det (A : Matrix ι ι R) (u v : ι → R) :
    ∃ d : R, ∀ c : R, (A + c • vecMulVec u v).det = A.det + c*d := by
  let D (c : R) := fromBlocks A (replicateCol Unit u)
    (replicateRow Unit (fun i => -(c*v i))) 1
  let w : ι ⊕ Unit → R := Sum.elim (fun i => -v i) (fun _ => 0)
  let r : ι ⊕ Unit := Sum.inr ()
  have entry (c : R) : D c = updateRow (D 0) r ((D 0) r + c • w) := by
    ext i j
    rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩ <;>
      simp [D,r,w,updateRow,Function.update,fromBlocks,replicateRow,replicateCol]
  have calcD (c : R) : (D c).det = (A + c • vecMulVec u v).det := by
    unfold D
    rw [det_fromBlocks_one₂₂]
    congr 1
    ext i j
    simp [Matrix.mul_apply,replicateRow,replicateCol,vecMulVec]
    ring
  have z : (D 0).det = A.det := by simpa using calcD 0
  refine ⟨(updateRow (D 0) r w).det,fun c => ?_⟩
  rw [← calcD,entry c,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,z]

variable [IsDomain R] [CharZero R] {X G : Type} [Fintype X] [Fintype G] [Nonempty G]

/-- Remove one variable coefficient by averaging over permutations of the sample. -/
lemma average_update (A : X → Matrix ι ι R) (u v : ι → R) (w : X → R)
    (shift : G → Equiv.Perm X) (fixed : ∀ g x, A (shift g x) = A x)
    (mean : ∀ x, ∑ g, w (shift g x) = Fintype.card G) :
    ∑ x, (A x + w x • vecMulVec u v).det = ∑ x, (A x + vecMulVec u v).det := by
  let f (x : X) := (A x + w x • vecMulVec u v).det
  have g (x : X) : ∑ j, f (shift j x) = (Fintype.card G:R) * (A x + vecMulVec u v).det := by
    obtain ⟨d,h⟩ := affine_det (A x) u v
    have a := h 1
    rw [one_smul,one_mul] at a
    simp only [f,fixed,h,sum_add_distrib,← sum_mul,mean,sum_const,card_univ,nsmul_eq_mul,a,mul_add]
  apply mul_left_cancel₀ (show (Fintype.card G:R) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  change _ * ∑ x, f x = _
  conv_rhs => rw [mul_sum]
  simp_rw [← g]
  rw [sum_comm]
  simp only [Equiv.sum_comp,sum_const,card_univ,nsmul_eq_mul]

/-- Determinant averaging for an arbitrary finite family of rank-one matrices. -/
theorem average_rank_one {I : Type} [Fintype I] (u v : I → ι → R) (w : I → X → R)
    (shift : I → G → Equiv.Perm X)
    (fixed : ∀ i j, i ≠ j → ∀ g x, w j (shift i g x) = w j x)
    (mean : ∀ i x, ∑ g, w i (shift i g x) = Fintype.card G) :
    (∑ x, (∑ i, w i x • vecMulVec (u i) (v i)).det) =
      Fintype.card X * (∑ i, vecMulVec (u i) (v i)).det := by
  have aux (s : Finset I) (B : Matrix ι ι R) :
      (∑ x, (B + ∑ i ∈ s, w i x • vecMulVec (u i) (v i)).det) =
        Fintype.card X * (B + ∑ i ∈ s, vecMulVec (u i) (v i)).det := by
    induction s using Finset.induction_on generalizing B with
    | empty => simp
    | @insert i s h ih =>
      let A (x : X) := B + ∑ j ∈ s, w j x • vecMulVec (u j) (v j)
      have a (g x) : A (shift i g x) = A x := by
        unfold A
        congr 1
        exact sum_congr rfl fun j hj => by rw [fixed i j (fun e => h (e.symm ▸ hj))]
      have p := average_update A (u i) (v i) (w i) (shift i) a (mean i)
      simp only [sum_insert h,← add_assoc]
      simp only [A,add_right_comm B _ (w i _ • _),add_right_comm B _ (vecMulVec (u i) (v i))] at p
      exact p.trans (ih _)
  simpa only [zero_add] using aux univ 0

end Campaign.RankOne
