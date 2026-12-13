import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

open scoped Nat Group
open Matrix

namespace Kourovka.«19.25»

section Counterexample

/-! ### Part 1: The finite field F9 = F3[i] with i^2 = -1 -/

structure F9 where
  re : ZMod 3
  im : ZMod 3
  deriving DecidableEq

namespace F9

theorem ext {x y : F9} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

def equivProd : F9 ≃ ZMod 3 × ZMod 3 where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance : Fintype F9 := Fintype.ofEquiv _ equivProd.symm

instance : Zero F9 := ⟨⟨0, 0⟩⟩
instance : One F9 := ⟨⟨1, 0⟩⟩
instance : Add F9 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg F9 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub F9 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul F9 := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Star F9 := ⟨fun x => ⟨x.re, -x.im⟩⟩

@[simp] lemma zero_re : (0 : F9).re = 0 := rfl
@[simp] lemma zero_im : (0 : F9).im = 0 := rfl
@[simp] lemma one_re : (1 : F9).re = 1 := rfl
@[simp] lemma one_im : (1 : F9).im = 0 := rfl
@[simp] lemma add_re (x y : F9) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : F9) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : F9) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : F9) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : F9) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : F9) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : F9) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : F9) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma star_re (x : F9) : (star x).re = x.re := rfl
@[simp] lemma star_im (x : F9) : (star x).im = -x.im := rfl

instance : CommRing F9 where
  add_assoc a b c := by apply F9.ext <;> simp <;> ring
  zero_add a := by apply F9.ext <;> simp
  add_zero a := by apply F9.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := by apply F9.ext <;> simp <;> ring
  mul_assoc a b c := by apply F9.ext <;> simp <;> ring
  one_mul a := by apply F9.ext <;> simp
  mul_one a := by apply F9.ext <;> simp
  left_distrib a b c := by apply F9.ext <;> simp <;> ring
  right_distrib a b c := by apply F9.ext <;> simp <;> ring
  zero_mul a := by apply F9.ext <;> simp
  mul_zero a := by apply F9.ext <;> simp
  neg_add_cancel a := by apply F9.ext <;> simp
  sub_eq_add_neg a b := by apply F9.ext <;> simp [sub_eq_add_neg]
  mul_comm a b := by apply F9.ext <;> simp <;> ring

instance : StarRing F9 where
  star_involutive a := by apply F9.ext <;> simp
  star_mul a b := by apply F9.ext <;> simp <;> ring
  star_add a b := by apply F9.ext; · simp
                     · simp [add_comm]

def norm (x : F9) : ZMod 3 := x.re * x.re + x.im * x.im

lemma star_mul_self (x : F9) : star x * x = ⟨norm x, 0⟩ := by
  apply F9.ext
  · simp [norm]
  · simp; ring

lemma mul_star_self (x : F9) : x * star x = ⟨norm x, 0⟩ := by
  rw [mul_comm, star_mul_self]

lemma norm_eq_zero_iff (x : F9) : norm x = 0 ↔ x = 0 := by
  rcases x with ⟨a, b⟩; revert a b; decide

lemma mul_left_cancel_ne_zero {c x : F9} (hc : c ≠ 0) (hcx : c * x = 0) : x = 0 := by
  have hn : norm c ≠ 0 := fun h => hc ((norm_eq_zero_iff _).mp h)
  have hmul : (star c * c) * x = 0 := by rw [mul_assoc, hcx, mul_zero]
  rw [star_mul_self] at hmul
  have h1 : norm c = 1 ∨ norm c = 2 := by
    have ht : norm c = 0 ∨ norm c = 1 ∨ norm c = 2 := by generalize norm c = t; revert t; decide
    rcases ht with h0 | h1 | h2
    · exact absurd h0 hn
    · exact Or.inl h1
    · exact Or.inr h2
  rcases h1 with h1 | h1 <;> rw [h1] at hmul
  · exact (one_mul _).symm.trans hmul
  · have h2 : (⟨2, 0⟩ : F9) * ⟨2, 0⟩ = 1 := by decide
    calc x = (⟨2, 0⟩ * ⟨2, 0⟩) * x := by rw [h2, one_mul]
      _ = ⟨2, 0⟩ * (⟨2, 0⟩ * x) := by rw [mul_assoc]
      _ = 0 := by rw [hmul, mul_zero]

def allList : List F9 :=
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨1, 2⟩, ⟨2, 2⟩]

lemma mem_allList (x : F9) : x ∈ allList := by rcases x with ⟨a, b⟩; revert a b; decide

def listN0 : List F9 := [⟨0, 0⟩]
def listN1 : List F9 := [⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩]
def listN2 : List F9 := [⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩, ⟨2, 2⟩]

lemma mem_listN0 (x : F9) : x ∈ listN0 ↔ norm x = 0 := by rcases x with ⟨a, b⟩; revert a b; decide
lemma mem_listN1 (x : F9) : x ∈ listN1 ↔ norm x = 1 := by rcases x with ⟨a, b⟩; revert a b; decide
lemma mem_listN2 (x : F9) : x ∈ listN2 ↔ norm x = 2 := by rcases x with ⟨a, b⟩; revert a b; decide

lemma card_norm_fiber (k : ZMod 3) :
    Fintype.card { x : F9 // norm x = k } = if k = 0 then 1 else 4 := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases hk with rfl | rfl | rfl
  · have he : { x : F9 // norm x = 0 } ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, by decide⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext ((norm_eq_zero_iff x).mp hx).symm
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr he]; simp
  · have he : Fin 4 ≃ { x : F9 // norm x = 1 } :=
      { toFun := fun i => ⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩] i, by fin_cases i <;> decide⟩
        invFun := fun ⟨x, _⟩ =>
          if x = ⟨1, 0⟩ then 0 else if x = ⟨2, 0⟩ then 1 else if x = ⟨0, 1⟩ then 2 else 3
        left_inv := fun i => by fin_cases i <;> decide
        right_inv := fun ⟨x, hx⟩ => by apply Subtype.ext; rcases x with ⟨a, b⟩; revert a b hx; decide }
    rw [← Fintype.card_congr he, Fintype.card_fin]; decide
  · have he : Fin 4 ≃ { x : F9 // norm x = 2 } :=
      { toFun := fun i => ⟨![⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩, ⟨2, 2⟩] i, by fin_cases i <;> decide⟩
        invFun := fun ⟨x, _⟩ =>
          if x = ⟨1, 1⟩ then 0 else if x = ⟨1, 2⟩ then 1 else if x = ⟨2, 1⟩ then 2 else 3
        left_inv := fun i => by fin_cases i <;> decide
        right_inv := fun ⟨x, hx⟩ => by apply Subtype.ext; rcases x with ⟨a, b⟩; revert a b hx; decide }
    rw [← Fintype.card_congr he, Fintype.card_fin]; decide

abbrev Unit4 := { x : F9 // star x * x = 1 }

lemma card_Unit4 : Fintype.card Unit4 = 4 := by
  have he : Unit4 ≃ { x : F9 // norm x = 1 } :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, by have := congr_arg F9.re hx; simpa [star_mul_self] using this⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, by rw [star_mul_self, hx]; rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr he, card_norm_fiber]; decide

abbrev UnitVec2 := { v : F9 × F9 // star v.1 * v.1 + star v.2 * v.2 = 1 }

lemma card_UnitVec2 : Fintype.card UnitVec2 = 24 := by
  have he : UnitVec2 ≃ Σ a : ZMod 3, { x : F9 // norm x = a } × { y : F9 // norm y = 1 - a } :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨norm x, ⟨x, rfl⟩, ⟨y, by
        have hre := congr_arg F9.re h
        simp only [add_re, star_mul_self, one_re] at hre
        have hre' : norm x + norm y = 1 := hre
        linear_combination hre'⟩⟩
      invFun := fun ⟨a, ⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨(x, y), by
        apply F9.ext <;> simp [star_mul_self, hx, hy]⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨a, ⟨x, hx⟩, ⟨y, hy⟩⟩ => by subst hx; rfl }
  rw [Fintype.card_congr he, Fintype.card_sigma]
  simp only [Fintype.card_prod, card_norm_fiber]
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu]; decide


lemma pow4_eq_one (x : F9) (hx : star x * x = 1) : (x * x) * (x * x) = 1 := by
  rcases x with ⟨a, b⟩; revert a b hx; decide

lemma pow3_eq_star (x : F9) (hx : star x * x = 1) : x * x * x = star x := by
  rcases x with ⟨a, b⟩; revert a b hx; decide

end F9

/-! ### Part 2: SU(3, 3) = PSU(3, 3) of order 6048 -/

abbrev Mat3 := Matrix (Fin 3) (Fin 3) F9

def hdot (u v : Fin 3 → F9) : F9 :=
  star (u 0) * v 0 + star (u 1) * v 1 + star (u 2) * v 2

def hdot3 (u v : F9 × F9 × F9) : F9 :=
  star u.1 * v.1 + star u.2.1 * v.2.1 + star u.2.2 * v.2.2

def cross3 (u v : Fin 3 → F9) : Fin 3 → F9 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def vconj (u : Fin 3 → F9) : Fin 3 → F9 := fun i => star (u i)

def SU33 := { M : Mat3 // Mᴴ * M = 1 ∧ M.det = 1 }

instance : DecidableEq SU33 := inferInstanceAs (DecidableEq { _M : Mat3 // _ })
instance : Finite SU33 := Subtype.finite
noncomputable instance : Fintype SU33 := Fintype.ofFinite SU33

@[ext]
lemma SU33.ext {A B : SU33} (h : A.1 = B.1) : A = B := Subtype.ext h

lemma SU33.conjTranspose_eq_adjugate (A : SU33) : A.1ᴴ = A.1.adjugate := by
  calc A.1ᴴ = A.1ᴴ * (A.1 * A.1.adjugate) := by rw [mul_adjugate, A.2.2, one_smul, Matrix.mul_one]
    _ = (A.1ᴴ * A.1) * A.1.adjugate := by rw [Matrix.mul_assoc]
    _ = A.1.adjugate := by rw [A.2.1, Matrix.one_mul]

lemma SU33.mul_conjTranspose (A : SU33) : A.1 * A.1ᴴ = 1 := by
  rw [A.conjTranspose_eq_adjugate, mul_adjugate, A.2.2, one_smul]

instance : Group SU33 where
  one := ⟨1, by simp, by simp⟩
  mul A B := ⟨A.1 * B.1,
    by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.1ᴴ, A.2.1, Matrix.one_mul, B.2.1],
    by rw [det_mul, A.2.2, B.2.2, mul_one]⟩
  inv A := ⟨A.1ᴴ,
    by rw [conjTranspose_conjTranspose]; exact A.mul_conjTranspose,
    by rw [det_conjTranspose, A.2.2, star_one]⟩
  mul_assoc A B C := Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)
  one_mul A := Subtype.ext (Matrix.one_mul A.1)
  mul_one A := Subtype.ext (Matrix.mul_one A.1)
  inv_mul_cancel A := Subtype.ext A.2.1

instance (g : SU33) : DecidablePred (· ∈ Subgroup.centralizer ({g} : Set SU33)) := fun X =>
  decidable_of_iff (g * X = X * g) (by simp [Subgroup.mem_centralizer_iff])

@[simp] lemma SU33.val_one : (1 : SU33).1 = 1 := rfl
@[simp] lemma SU33.val_mul (A B : SU33) : (A * B).1 = A.1 * B.1 := rfl
@[simp] lemma SU33.val_inv (A : SU33) : (A⁻¹).1 = A.1ᴴ := rfl

lemma SU33.val_pow (A : SU33) (n : ℕ) : (A ^ n).1 = A.1 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, SU33.val_mul, ih]

lemma SU33.hdot_mulVec (A : SU33) (u v : Fin 3 → F9) :
    hdot (A.1.mulVec u) (A.1.mulVec v) = hdot u v := by
  have h1 : ∀ i j : Fin 3, (A.1ᴴ * A.1) i j = (1 : Mat3) i j := fun i j => by rw [A.2.1]
  have hsum : ∀ u v : Fin 3 → F9, hdot u v = ∑ k : Fin 3, star (u k) * v k := fun u v => by
    simp [hdot, Fin.sum_univ_three, add_assoc]
  rw [hsum, hsum]
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
  calc ∑ k : Fin 3, (∑ i : Fin 3, star (u i) * star (A.1 k i)) * ∑ j : Fin 3, A.1 k j * v j
      = ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, star (u i) * ((A.1ᴴ i k * A.1 k j) * v j) := by
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        simp only [conjTranspose_apply]; ring
    _ = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, star (u i) * ((A.1ᴴ i k * A.1 k j) * v j) := Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, star (u i) * ((A.1ᴴ i k * A.1 k j) * v j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, star (u i) * ((∑ k : Fin 3, (A.1ᴴ) i k * A.1 k j) * v j) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, star (u i) * ((1 : Mat3) i j * v j) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        have := h1 i j
        simp only [Matrix.mul_apply] at this
        rw [this]
    _ = ∑ k : Fin 3, star (u k) * v k := by
        apply Finset.sum_congr rfl; intro i _
        simp [Matrix.one_apply]

lemma SU33.col_hdot (A : SU33) (i j : Fin 3) :
    hdot (fun r => A.1 r i) (fun r => A.1 r j) = if i = j then 1 else 0 := by
  have h := congr_fun (congr_fun A.2.1 i) j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
  simpa [hdot, add_assoc] using h

lemma SU33.col2_eq_vconj_cross (A : SU33) :
    (fun r => A.1 r 2) = vconj (cross3 (fun r => A.1 r 0) (fun r => A.1 r 1)) := by
  have hadj := A.conjTranspose_eq_adjugate
  funext r
  have hr : star (A.1 r 2) = A.1.adjugate 2 r := by
    have := congr_fun (congr_fun hadj 2) r
    simpa [conjTranspose_apply] using this
  have hstar : A.1 r 2 = star (A.1.adjugate 2 r) := by rw [← hr, star_star]
  rw [hstar]
  fin_cases r <;> simp [vconj, cross3, Matrix.adjugate_fin_three] <;> ring

lemma mkSU33_mem {c0 c1 : Fin 3 → F9} (h0 : hdot c0 c0 = 1) (h1 : hdot c1 c1 = 1)
    (h01 : hdot c0 c1 = 0) :
    let c2 := vconj (cross3 c0 c1)
    let M : Mat3 := Matrix.of fun r j => ![c0, c1, c2] j r
    Mᴴ * M = 1 ∧ M.det = 1 := by
  intro c2 M
  have hc20 : c2 0 = star (c0 1) * star (c1 2) - star (c0 2) * star (c1 1) := by
    change star (c0 1 * c1 2 - c0 2 * c1 1) = _; simp [star_sub, star_mul]; ring
  have hc21 : c2 1 = star (c0 2) * star (c1 0) - star (c0 0) * star (c1 2) := by
    change star (c0 2 * c1 0 - c0 0 * c1 2) = _; simp [star_sub, star_mul]; ring
  have hc22 : c2 2 = star (c0 0) * star (c1 1) - star (c0 1) * star (c1 0) := by
    change star (c0 0 * c1 1 - c0 1 * c1 0) = _; simp [star_sub, star_mul]; ring
  have h10 : hdot c1 c0 = 0 := by
    have := congr_arg star h01
    simp only [hdot, star_add, star_mul, star_star, star_zero] at this ⊢
    rw [← this]
  have h02 : hdot c0 c2 = 0 := by
    simp only [hdot, hc20, hc21, hc22]; ring
  have h12 : hdot c1 c2 = 0 := by
    simp only [hdot, hc20, hc21, hc22]; ring
  have h20 : hdot c2 c0 = 0 := by
    have := congr_arg star h02
    simp only [hdot, star_add, star_mul, star_star, star_zero] at this ⊢
    rw [← this]
  have h21 : hdot c2 c1 = 0 := by
    have := congr_arg star h12
    simp only [hdot, star_add, star_mul, star_star, star_zero] at this ⊢
    rw [← this]
  have h22 : hdot c2 c2 = 1 := by
    have hlag : hdot c2 c2 = hdot c0 c0 * hdot c1 c1 - hdot c0 c1 * hdot c1 c0 := by
      simp only [hdot, hc20, hc21, hc22, star_sub, star_mul, star_star]
      generalize c0 0 = a0, c0 1 = a1, c0 2 = a2, c1 0 = b0, c1 1 = b1, c1 2 = b2,
        star (c0 0) = sa0, star (c0 1) = sa1, star (c0 2) = sa2,
        star (c1 0) = sb0, star (c1 1) = sb1, star (c1 2) = sb2
      ring
    rw [hlag, h0, h1, h01, h10]; ring
  constructor
  · ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, Matrix.one_apply, M,
      Matrix.of_apply]
    fin_cases i <;> fin_cases j
    · simpa [hdot, add_assoc] using h0
    · simpa [hdot, add_assoc] using h01
    · simpa [hdot, add_assoc] using h02
    · simpa [hdot, add_assoc] using h10
    · simpa [hdot, add_assoc] using h1
    · simpa [hdot, add_assoc] using h12
    · simpa [hdot, add_assoc] using h20
    · simpa [hdot, add_assoc] using h21
    · simpa [hdot, add_assoc] using h22
  · rw [Matrix.det_fin_three]
    have hdet : M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 = hdot c2 c2 := by
      change c0 0 * c1 1 * c2 2 - c0 0 * c2 1 * c1 2 - c1 0 * c0 1 * c2 2 +
        c1 0 * c2 1 * c0 2 + c2 0 * c0 1 * c1 2 - c2 0 * c1 1 * c0 2 = hdot c2 c2
      simp only [hdot, hc20, hc21, hc22, star_sub, star_mul, star_star]
      generalize c0 0 = a0, c0 1 = a1, c0 2 = a2, c1 0 = b0, c1 1 = b1, c1 2 = b2,
        star (c0 0) = sa0, star (c0 1) = sa1, star (c0 2) = sa2,
        star (c1 0) = sb0, star (c1 1) = sb1, star (c1 2) = sb2
      ring
    rw [hdet, h22]

abbrev UnitVec3 := { v : Fin 3 → F9 // hdot v v = 1 }

lemma UnitVec3.norm_sum (v : UnitVec3) : F9.norm (v.1 0) + F9.norm (v.1 1) + F9.norm (v.1 2) = 1 := by
  have h := congr_arg F9.re v.2
  simpa [hdot, F9.norm, add_assoc] using h

lemma exists_ortho_unit (c0 : UnitVec3) : ∃ c1 : UnitVec3, hdot c0.1 c1.1 = 0 := by
  have hsum := c0.norm_sum
  set x := c0.1 0
  set y := c0.1 1
  set z := c0.1 2
  have hnx : F9.norm x = 0 ∨ F9.norm x = 1 ∨ F9.norm x = 2 := by generalize F9.norm x = a; revert a; decide
  have hny : F9.norm y = 0 ∨ F9.norm y = 1 ∨ F9.norm y = 2 := by generalize F9.norm y = a; revert a; decide
  have hnz : F9.norm z = 0 ∨ F9.norm z = 1 ∨ F9.norm z = 2 := by generalize F9.norm z = a; revert a; decide
  have hmk : ∀ u : Fin 3 → F9, (star (u 0) * u 0 + star (u 1) * u 1 + star (u 2) * u 2 = 1) →
      (star x * u 0 + star y * u 1 + star z * u 2 = 0) → ∃ c1 : UnitVec3, hdot c0.1 c1.1 = 0 :=
    fun u hu1 hu2 => ⟨⟨u, hu1⟩, hu2⟩
  have h11 : star (⟨1, 1⟩ : F9) * ⟨1, 1⟩ = ⟨2, 0⟩ := by decide
  have h22 : (⟨2, 0⟩ : F9) * (1 + 1) = 1 := by decide
  rcases hnx with hx0 | hx1 | hx2 <;> rcases hny with hy0 | hy1 | hy2 <;> rcases hnz with hz0 | hz1 | hz2
  · simp only [hx0, hy0, hz0] at hsum; exact absurd hsum (by decide : (0 : ZMod 3) + 0 + 0 ≠ 1)
  · have hx : x = 0 := (F9.norm_eq_zero_iff x).mp hx0; exact hmk ![1, 0, 0] (by simp) (by simp [hx])
  · simp only [hx0, hy0, hz2] at hsum; exact absurd hsum (by decide : (0 : ZMod 3) + 0 + 2 ≠ 1)
  · have hx : x = 0 := (F9.norm_eq_zero_iff x).mp hx0; exact hmk ![1, 0, 0] (by simp) (by simp [hx])
  · simp only [hx0, hy1, hz1] at hsum; exact absurd hsum (by decide : (0 : ZMod 3) + 1 + 1 ≠ 1)
  · simp only [hx0, hy1, hz2] at hsum; exact absurd hsum (by decide : (0 : ZMod 3) + 1 + 2 ≠ 1)
  · simp only [hx0, hy2, hz0] at hsum; exact absurd hsum (by decide : (0 : ZMod 3) + 2 + 0 ≠ 1)
  · simp only [hx0, hy2, hz1] at hsum; exact absurd hsum (by decide : (0 : ZMod 3) + 2 + 1 ≠ 1)
  · have hx : x = 0 := (F9.norm_eq_zero_iff x).mp hx0; exact hmk ![1, 0, 0] (by simp) (by simp [hx])
  · have hy : y = 0 := (F9.norm_eq_zero_iff y).mp hy0; exact hmk ![0, 1, 0] (by simp) (by simp [hy])
  · simp only [hx1, hy0, hz1] at hsum; exact absurd hsum (by decide : (1 : ZMod 3) + 0 + 1 ≠ 1)
  · simp only [hx1, hy0, hz2] at hsum; exact absurd hsum (by decide : (1 : ZMod 3) + 0 + 2 ≠ 1)
  · simp only [hx1, hy1, hz0] at hsum; exact absurd hsum (by decide : (1 : ZMod 3) + 1 + 0 ≠ 1)
  · simp only [hx1, hy1, hz1] at hsum; exact absurd hsum (by decide : (1 : ZMod 3) + 1 + 1 ≠ 1)
  · refine hmk ![⟨1, 1⟩ * star y, -(⟨1, 1⟩ * star x), 0] ?_ ?_
    · have hx' : x * star x = 1 := by rw [F9.mul_star_self, hx1]; rfl
      have hy' : y * star y = 1 := by rw [F9.mul_star_self, hy1]; rfl
      change star (⟨1, 1⟩ * star y) * (⟨1, 1⟩ * star y) + star (-(⟨1, 1⟩ * star x)) * -(⟨1, 1⟩ * star x) + star 0 * 0 = 1
      simp only [star_zero, mul_zero, add_zero, star_neg, neg_mul, mul_neg, neg_neg, star_mul, star_star]
      calc y * star ⟨1, 1⟩ * (⟨1, 1⟩ * star y) + x * star ⟨1, 1⟩ * (⟨1, 1⟩ * star x)
          = (star ⟨1, 1⟩ * ⟨1, 1⟩) * (y * star y + x * star x) := by ring
        _ = 1 := by rw [h11, hx', hy', h22]
    · change star x * (⟨1, 1⟩ * star y) + star y * -(⟨1, 1⟩ * star x) + star z * 0 = 0; ring
  · simp only [hx1, hy2, hz0] at hsum; exact absurd hsum (by decide : (1 : ZMod 3) + 2 + 0 ≠ 1)
  · refine hmk ![⟨1, 1⟩ * star z, 0, -(⟨1, 1⟩ * star x)] ?_ ?_
    · have hx' : x * star x = 1 := by rw [F9.mul_star_self, hx1]; rfl
      have hz' : z * star z = 1 := by rw [F9.mul_star_self, hz1]; rfl
      change star (⟨1, 1⟩ * star z) * (⟨1, 1⟩ * star z) + star 0 * 0 + star (-(⟨1, 1⟩ * star x)) * -(⟨1, 1⟩ * star x) = 1
      simp only [star_zero, mul_zero, add_zero, star_neg, neg_mul, mul_neg, neg_neg, star_mul, star_star]
      calc z * star ⟨1, 1⟩ * (⟨1, 1⟩ * star z) + x * star ⟨1, 1⟩ * (⟨1, 1⟩ * star x)
          = (star ⟨1, 1⟩ * ⟨1, 1⟩) * (z * star z + x * star x) := by ring
        _ = 1 := by rw [h11, hx', hz', h22]
    · change star x * (⟨1, 1⟩ * star z) + star y * 0 + star z * -(⟨1, 1⟩ * star x) = 0; ring
  · simp only [hx1, hy2, hz2] at hsum; exact absurd hsum (by decide : (1 : ZMod 3) + 2 + 2 ≠ 1)
  · simp only [hx2, hy0, hz0] at hsum; exact absurd hsum (by decide : (2 : ZMod 3) + 0 + 0 ≠ 1)
  · simp only [hx2, hy0, hz1] at hsum; exact absurd hsum (by decide : (2 : ZMod 3) + 0 + 1 ≠ 1)
  · have hy : y = 0 := (F9.norm_eq_zero_iff y).mp hy0; exact hmk ![0, 1, 0] (by simp) (by simp [hy])
  · simp only [hx2, hy1, hz0] at hsum; exact absurd hsum (by decide : (2 : ZMod 3) + 1 + 0 ≠ 1)
  · refine hmk ![0, ⟨1, 1⟩ * star z, -(⟨1, 1⟩ * star y)] ?_ ?_
    · have hy' : y * star y = 1 := by rw [F9.mul_star_self, hy1]; rfl
      have hz' : z * star z = 1 := by rw [F9.mul_star_self, hz1]; rfl
      change star 0 * 0 + star (⟨1, 1⟩ * star z) * (⟨1, 1⟩ * star z) + star (-(⟨1, 1⟩ * star y)) * -(⟨1, 1⟩ * star y) = 1
      simp only [star_zero, mul_zero, zero_add, star_neg, neg_mul, mul_neg, neg_neg, star_mul, star_star]
      calc z * star ⟨1, 1⟩ * (⟨1, 1⟩ * star z) + y * star ⟨1, 1⟩ * (⟨1, 1⟩ * star y)
          = (star ⟨1, 1⟩ * ⟨1, 1⟩) * (z * star z + y * star y) := by ring
        _ = 1 := by rw [h11, hy', hz', h22]
    · change star x * 0 + star y * (⟨1, 1⟩ * star z) + star z * -(⟨1, 1⟩ * star y) = 0; ring
  · simp only [hx2, hy1, hz2] at hsum; exact absurd hsum (by decide : (2 : ZMod 3) + 1 + 2 ≠ 1)
  · have hz : z = 0 := (F9.norm_eq_zero_iff z).mp hz0; exact hmk ![0, 0, 1] (by simp) (by simp [hz])
  · simp only [hx2, hy2, hz1] at hsum; exact absurd hsum (by decide : (2 : ZMod 3) + 2 + 1 ≠ 1)
  · simp only [hx2, hy2, hz2] at hsum; exact absurd hsum (by decide : (2 : ZMod 3) + 2 + 2 ≠ 1)

lemma card_ortho_unit (c0 : UnitVec3) :
    Fintype.card { c1 : UnitVec3 // hdot c0.1 c1.1 = 0 } = 24 := by
  obtain ⟨u1, hu1⟩ := exists_ortho_unit c0
  let c2 := vconj (cross3 c0.1 u1.1)
  let U : SU33 := ⟨Matrix.of fun r j => ![c0.1, u1.1, c2] j r, mkSU33_mem c0.2 u1.2 hu1⟩
  have hUe0 : U.1.mulVec ![1, 0, 0] = c0.1 := by
    funext r; simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hequiv : { c1 : UnitVec3 // hdot c0.1 c1.1 = 0 } ≃ F9.UnitVec2 :=
    { toFun := fun ⟨c1, hc1⟩ =>
        let w := U⁻¹.1.mulVec c1.1
        ⟨(w 1, w 2), by
          have hw0 : w 0 = 0 := by
            have := SU33.hdot_mulVec U⁻¹ c0.1 c1.1
            rw [hc1] at this
            have hUc0 : U⁻¹.1.mulVec c0.1 = ![1, 0, 0] := by
              rw [← hUe0, Matrix.mulVec_mulVec, ← SU33.val_mul, inv_mul_cancel, SU33.val_one, Matrix.one_mulVec]
            rw [hUc0] at this
            simpa [hdot, w] using this
          have hnorm : hdot w w = 1 := by
            rw [SU33.hdot_mulVec U⁻¹ c1.1 c1.1, c1.2]
          simpa [hdot, hw0] using hnorm⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ =>
        ⟨⟨U.1.mulVec ![0, a, b], by
          rw [SU33.hdot_mulVec U]
          simpa [hdot] using hab⟩,
        by
          rw [← hUe0, SU33.hdot_mulVec U]
          simp [hdot]⟩
      left_inv := fun ⟨c1, hc1⟩ => by
        ext r
        have hw0 : (U⁻¹.1.mulVec c1.1) 0 = 0 := by
          have := SU33.hdot_mulVec U⁻¹ c0.1 c1.1
          rw [hc1] at this
          have hUc0 : U⁻¹.1.mulVec c0.1 = ![1, 0, 0] := by
            rw [← hUe0, Matrix.mulVec_mulVec, ← SU33.val_mul, inv_mul_cancel, SU33.val_one, Matrix.one_mulVec]
          rw [hUc0] at this
          simpa [hdot] using this
        have hvec : ![0, (U⁻¹.1.mulVec c1.1) 1, (U⁻¹.1.mulVec c1.1) 2] = U⁻¹.1.mulVec c1.1 := by
          funext i; fin_cases i; exact hw0.symm; rfl; rfl
        simp only [hvec, Matrix.mulVec_mulVec, ← SU33.val_mul, mul_inv_cancel, SU33.val_one, Matrix.one_mulVec]
      right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        apply Subtype.ext; simp only [Matrix.mulVec_mulVec, ← SU33.val_mul, inv_mul_cancel, SU33.val_one, Matrix.one_mulVec]; rfl }
  rw [Fintype.card_congr hequiv, F9.card_UnitVec2]

def unitVecsList : List (F9 × F9 × F9) :=
  (F9.listN1.flatMap fun a => F9.listN0.flatMap fun b => F9.listN0.map fun c => (a, b, c)) ++
  (F9.listN0.flatMap fun a => F9.listN1.flatMap fun b => F9.listN0.map fun c => (a, b, c)) ++
  (F9.listN0.flatMap fun a => F9.listN0.flatMap fun b => F9.listN1.map fun c => (a, b, c)) ++
  (F9.listN2.flatMap fun a => F9.listN2.flatMap fun b => F9.listN0.map fun c => (a, b, c)) ++
  (F9.listN2.flatMap fun a => F9.listN0.flatMap fun b => F9.listN2.map fun c => (a, b, c)) ++
  (F9.listN0.flatMap fun a => F9.listN2.flatMap fun b => F9.listN2.map fun c => (a, b, c)) ++
  (F9.listN1.flatMap fun a => F9.listN1.flatMap fun b => F9.listN2.map fun c => (a, b, c)) ++
  (F9.listN1.flatMap fun a => F9.listN2.flatMap fun b => F9.listN1.map fun c => (a, b, c)) ++
  (F9.listN2.flatMap fun a => F9.listN1.flatMap fun b => F9.listN1.map fun c => (a, b, c))

lemma mem_prod3 {l1 l2 l3 : List F9} {a b c : F9} (ha : a ∈ l1) (hb : b ∈ l2) (hc : c ∈ l3) :
    (a, b, c) ∈ (l1.flatMap fun x => l2.flatMap fun y => l3.map fun z => (x, y, z)) := by
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, b, hb, c, hc, rfl⟩

lemma mem_unitVecsList_of_hdot3 (a b c : F9) (h : hdot3 (a, b, c) (a, b, c) = 1) :
    (a, b, c) ∈ unitVecsList := by
  have hsum : F9.norm a + F9.norm b + F9.norm c = 1 := by
    have := congr_arg F9.re h; simpa [hdot3, F9.norm, add_assoc] using this
  have hna : F9.norm a = 0 ∨ F9.norm a = 1 ∨ F9.norm a = 2 := by generalize F9.norm a = t; revert t; decide
  have hnb : F9.norm b = 0 ∨ F9.norm b = 1 ∨ F9.norm b = 2 := by generalize F9.norm b = t; revert t; decide
  have hnc : F9.norm c = 0 ∨ F9.norm c = 1 ∨ F9.norm c = 2 := by generalize F9.norm c = t; revert t; decide
  unfold unitVecsList
  rcases hna with ha | ha | ha <;> rcases hnb with hb | hb | hb <;> rcases hnc with hc | hc | hc
  all_goals try (simp only [ha, hb, hc] at hsum; exfalso; revert hsum; decide)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_prod3 ((F9.mem_listN0 a).mpr ha) ((F9.mem_listN0 b).mpr hb) ((F9.mem_listN1 c).mpr hc))))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_prod3 ((F9.mem_listN0 a).mpr ha) ((F9.mem_listN1 b).mpr hb) ((F9.mem_listN0 c).mpr hc)))))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_prod3 ((F9.mem_listN0 a).mpr ha) ((F9.mem_listN2 b).mpr hb) ((F9.mem_listN2 c).mpr hc)))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (mem_prod3 ((F9.mem_listN1 a).mpr ha) ((F9.mem_listN0 b).mpr hb) ((F9.mem_listN0 c).mpr hc)))))))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_prod3 ((F9.mem_listN1 a).mpr ha) ((F9.mem_listN1 b).mpr hb) ((F9.mem_listN2 c).mpr hc))))
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_prod3 ((F9.mem_listN1 a).mpr ha) ((F9.mem_listN2 b).mpr hb) ((F9.mem_listN1 c).mpr hc)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_prod3 ((F9.mem_listN2 a).mpr ha) ((F9.mem_listN0 b).mpr hb) ((F9.mem_listN2 c).mpr hc))))))
  · exact List.mem_append_right _ (mem_prod3 ((F9.mem_listN2 a).mpr ha) ((F9.mem_listN1 b).mpr hb) ((F9.mem_listN1 c).mpr hc))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_prod3 ((F9.mem_listN2 a).mpr ha) ((F9.mem_listN2 b).mpr hb) ((F9.mem_listN0 c).mpr hc)))))))


lemma card_UnitVec3 : Fintype.card UnitVec3 = 252 := by
  have heq : UnitVec3 ≃ Σ p : ZMod 3 × ZMod 3,
      { x : F9 // F9.norm x = p.1 } × { y : F9 // F9.norm y = p.2 } × { z : F9 // F9.norm z = 1 - p.1 - p.2 } :=
    { toFun := fun v => ⟨(F9.norm (v.1 0), F9.norm (v.1 1)),
        (⟨v.1 0, rfl⟩, ⟨v.1 1, rfl⟩, ⟨v.1 2, by linear_combination v.norm_sum⟩)⟩
      invFun := fun ⟨⟨n0, n1⟩, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ =>
        ⟨![x, y, z], by
          apply F9.ext <;> simp [hdot, F9.star_mul_self, hx, hy, hz]⟩
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨n0, n1⟩, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ => by
        cases hx; cases hy; rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma, Fintype.sum_prod_type]
  simp only [Fintype.card_prod, F9.card_norm_fiber]
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  simp only [hu]; decide

lemma SU33_card : Fintype.card SU33 = 6048 := by
  have heq : SU33 ≃ Σ (c0 : UnitVec3), { c1 : UnitVec3 // hdot c0.1 c1.1 = 0 } :=
    { toFun := fun A => ⟨⟨fun r => A.1 r 0, by simpa using A.col_hdot 0 0⟩,
        ⟨⟨fun r => A.1 r 1, by simpa using A.col_hdot 1 1⟩, by simpa using A.col_hdot 0 1⟩⟩
      invFun := fun ⟨c0, ⟨c1, h01⟩⟩ =>
        ⟨Matrix.of fun r j => ![c0.1, c1.1, vconj (cross3 c0.1 c1.1)] j r, mkSU33_mem c0.2 c1.2 h01⟩
      left_inv := fun A => by
        ext r j
        fin_cases j
        · rfl
        · rfl
        · exact (congr_fun A.col2_eq_vconj_cross r).symm
      right_inv := fun ⟨c0, ⟨c1, h01⟩⟩ => by
        ext <;> rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  simp only [card_ortho_unit, Finset.sum_const, Finset.card_univ, card_UnitVec3, smul_eq_mul]

/-! ### Part 3: Centralizer upper bounds for the 13 nontrivial conjugacy classes -/

lemma card_centralizer_diag_aab {a b : F9} (hab : a ≠ b) (g : SU33)
    (hg : g.1 = Matrix.diagonal ![a, a, b]) :
    Fintype.card (Subgroup.centralizer ({g} : Set SU33)) ≤ 96 := by
  have hblock : ∀ Z : SU33, Z ∈ Subgroup.centralizer ({g} : Set SU33) →
      Z.1 0 2 = 0 ∧ Z.1 1 2 = 0 ∧ Z.1 2 0 = 0 ∧ Z.1 2 1 = 0 := by
    intro Z hZ
    have hcomm : Z.1 * g.1 = g.1 * Z.1 := (congr_arg Subtype.val (hZ g (Set.mem_singleton g))).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply F9.mul_left_cancel_ne_zero (sub_ne_zero.mpr hab.symm)
      have h := congr_fun (congr_fun hcomm 0) 2
      simp only [hg, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      change Z.1 0 2 * b = a * Z.1 0 2 at h; linear_combination h
    · apply F9.mul_left_cancel_ne_zero (sub_ne_zero.mpr hab.symm)
      have h := congr_fun (congr_fun hcomm 1) 2
      simp only [hg, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      change Z.1 1 2 * b = a * Z.1 1 2 at h; linear_combination h
    · apply F9.mul_left_cancel_ne_zero (sub_ne_zero.mpr hab)
      have h := congr_fun (congr_fun hcomm 2) 0
      simp only [hg, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      change Z.1 2 0 * a = b * Z.1 2 0 at h; linear_combination h
    · apply F9.mul_left_cancel_ne_zero (sub_ne_zero.mpr hab)
      have h := congr_fun (congr_fun hcomm 2) 1
      simp only [hg, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      change Z.1 2 1 * a = b * Z.1 2 1 at h; linear_combination h
  let f : Subgroup.centralizer ({g} : Set SU33) → F9.Unit4 × F9.UnitVec2 := fun ⟨X, hX⟩ =>
    let ⟨h02, h12, h20, _⟩ := hblock X hX
    (⟨X.1 2 2, by have := X.col_hdot 2 2; simpa [hdot, h02, h12] using this⟩,
     ⟨(X.1 0 0, X.1 1 0), by have := X.col_hdot 0 0; simpa [hdot, h20] using this⟩)
  have hfinj : Function.Injective f := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ hEq
    have hX22 : X.1 2 2 = Y.1 2 2 := congr_arg (fun p => p.1.1) hEq
    have hX00 : X.1 0 0 = Y.1 0 0 := congr_arg (fun p => p.2.1.1) hEq
    have hX10 : X.1 1 0 = Y.1 1 0 := congr_arg (fun p => p.2.1.2) hEq
    obtain ⟨hX02, hX12, hX20, hX21⟩ := hblock X hX
    obtain ⟨hY02, hY12, hY20, hY21⟩ := hblock Y hY
    have hcol1 : ∀ Z : SU33, Z.1 0 2 = 0 → Z.1 1 2 = 0 → Z.1 2 0 = 0 → Z.1 2 1 = 0 →
        Z.1 0 1 = -star (Z.1 1 0) * star (Z.1 2 2) ∧ Z.1 1 1 = star (Z.1 0 0) * star (Z.1 2 2) := by
      intro Z h02 h12 h20 h21
      have hadj := Z.conjTranspose_eq_adjugate
      have h10 := congr_fun (congr_fun hadj 1) 0
      have h11 := congr_fun (congr_fun hadj 1) 1
      simp only [conjTranspose_apply, Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, h02, h12, h20, h21, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, neg_zero] at h10 h11
      constructor
      · have := congr_arg star h10; simp only [star_star, star_neg, star_mul] at this; rw [this]; ring
      · have := congr_arg star h11; simp only [star_star, star_mul] at this; rw [this]; ring
    obtain ⟨hX01, hX11⟩ := hcol1 X hX02 hX12 hX20 hX21
    obtain ⟨hY01, hY11⟩ := hcol1 Y hY02 hY12 hY20 hY21
    apply Subtype.ext; apply SU33.ext; ext r j
    fin_cases r <;> fin_cases j <;> simp [hX00, hX10, hX22, hX02, hX12, hX20, hX21, hY02, hY12, hY20, hY21, hX01, hX11, hY01, hY11]
  calc Fintype.card (Subgroup.centralizer ({g} : Set SU33))
      ≤ Fintype.card (F9.Unit4 × F9.UnitVec2) := Fintype.card_le_of_injective f hfinj
    _ = 96 := by rw [Fintype.card_prod, F9.card_Unit4, F9.card_UnitVec2]

lemma card_centralizer_diag_distinct {a b c : F9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g : SU33) (hg : g.1 = Matrix.diagonal ![a, b, c]) :
    Fintype.card (Subgroup.centralizer ({g} : Set SU33)) ≤ 16 := by
  have hdiag : ∀ Z : SU33, Z ∈ Subgroup.centralizer ({g} : Set SU33) →
      ∀ i j : Fin 3, i ≠ j → Z.1 i j = 0 := by
    intro Z hZ i j hij
    have hcomm : Z.1 * g.1 = g.1 * Z.1 := (congr_arg Subtype.val (hZ g (Set.mem_singleton g))).symm
    have h := congr_fun (congr_fun hcomm i) j
    simp only [hg, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hne : (![a, b, c] : Fin 3 → F9) j - ![a, b, c] i ≠ 0 := by
      fin_cases i <;> fin_cases j <;> simp_all [sub_ne_zero, Ne.symm]
    exact F9.mul_left_cancel_ne_zero hne (by linear_combination h)
  let f : Subgroup.centralizer ({g} : Set SU33) → F9.Unit4 × F9.Unit4 := fun ⟨X, hX⟩ =>
    (⟨X.1 0 0, by have := X.col_hdot 0 0; simpa [hdot, hdiag X hX 1 0 (by decide), hdiag X hX 2 0 (by decide)] using this⟩,
     ⟨X.1 1 1, by have := X.col_hdot 1 1; simpa [hdot, hdiag X hX 0 1 (by decide), hdiag X hX 2 1 (by decide)] using this⟩)
  have hfinj : Function.Injective f := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ hEq
    have h00 : X.1 0 0 = Y.1 0 0 := congr_arg (fun p => p.1.1) hEq
    have h11 : X.1 1 1 = Y.1 1 1 := congr_arg (fun p => p.2.1) hEq
    have h22 : X.1 2 2 = Y.1 2 2 := by
      have hXdet := X.2.2; have hYdet := Y.2.2
      rw [Matrix.det_fin_three] at hXdet hYdet
      simp only [hdiag X hX 0 1 (by decide), hdiag X hX 0 2 (by decide), hdiag X hX 1 0 (by decide),
        hdiag X hX 1 2 (by decide), hdiag X hX 2 0 (by decide), hdiag X hX 2 1 (by decide),
        hdiag Y hY 0 1 (by decide), hdiag Y hY 0 2 (by decide), hdiag Y hY 1 0 (by decide),
        hdiag Y hY 1 2 (by decide), hdiag Y hY 2 0 (by decide), hdiag Y hY 2 1 (by decide),
        mul_zero, zero_mul, sub_zero, add_zero] at hXdet hYdet
      have h00u : star (X.1 0 0) * X.1 0 0 = 1 := (f ⟨X, hX⟩).1.2
      have h11u : star (X.1 1 1) * X.1 1 1 = 1 := (f ⟨X, hX⟩).2.2
      calc X.1 2 2 = (star (X.1 0 0) * X.1 0 0) * (star (X.1 1 1) * X.1 1 1) * X.1 2 2 := by rw [h00u, h11u, one_mul, one_mul]
        _ = (star (X.1 0 0) * star (X.1 1 1)) * (X.1 0 0 * X.1 1 1 * X.1 2 2) := by ring
        _ = (star (X.1 0 0) * star (X.1 1 1)) * (Y.1 0 0 * Y.1 1 1 * Y.1 2 2) := by rw [hXdet, hYdet]
        _ = (star (X.1 0 0) * X.1 0 0) * (star (X.1 1 1) * X.1 1 1) * Y.1 2 2 := by rw [← h00, ← h11]; ring
        _ = Y.1 2 2 := by rw [h00u, h11u, one_mul, one_mul]
    apply Subtype.ext; apply SU33.ext; ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> first | exact h00 | exact h11 | exact h22
    · rw [hdiag X hX i j hij, hdiag Y hY i j hij]
  calc Fintype.card (Subgroup.centralizer ({g} : Set SU33))
      ≤ Fintype.card (F9.Unit4 × F9.Unit4) := Fintype.card_le_of_injective f hfinj
    _ = 16 := by rw [Fintype.card_prod, F9.card_Unit4]

-- Helper for cyclic centralizers
def mv3 (M : Mat3) (v : F9 × F9 × F9) : F9 × F9 × F9 :=
  (M 0 0 * v.1 + M 0 1 * v.2.1 + M 0 2 * v.2.2,
   M 1 0 * v.1 + M 1 1 * v.2.1 + M 1 2 * v.2.2,
   M 2 0 * v.1 + M 2 1 * v.2.1 + M 2 2 * v.2.2)

def detCols3 (u v w : F9 × F9 × F9) : F9 :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  v.1 * (u.2.1 * w.2.2 - u.2.2 * w.2.1) +
  w.1 * (u.2.1 * v.2.2 - u.2.2 * v.2.1)

def cyclicMat (M : Mat3) : Mat3 :=
  let e0 : F9 × F9 × F9 := (1, 0, 0)
  let c1 := mv3 M e0
  let c2 := mv3 M c1
  Matrix.of ![ ![e0.1, c1.1, c2.1], ![e0.2.1, c1.2.1, c2.2.1], ![e0.2.2, c1.2.2, c2.2.2] ]

def cyclicPred (M : Mat3) (t1 t2 detP : F9) (w : F9 × F9 × F9) : Bool :=
  let gw := mv3 M w
  let g2w := mv3 M gw
  decide (hdot3 w gw = t1) && decide (hdot3 w g2w = t2) && decide (detCols3 w gw g2w = detP)

lemma card_centralizer_cyclic (g : SU33) (Pinv : Mat3) (hP : cyclicMat g.1 * Pinv = 1)
    (t1 t2 detP : F9)
    (ht1 : hdot3 (1, 0, 0) (mv3 g.1 (1, 0, 0)) = t1)
    (ht2 : hdot3 (1, 0, 0) (mv3 g.1 (mv3 g.1 (1, 0, 0))) = t2)
    (hdetP : (cyclicMat g.1).det = detP)
    (k : ℕ) (hk : (unitVecsList.filter (cyclicPred g.1 t1 t2 detP)).length = k) :
    Fintype.card (Subgroup.centralizer ({g} : Set SU33)) ≤ k := by
  let S : Finset (F9 × F9 × F9) := (unitVecsList.filter (cyclicPred g.1 t1 t2 detP)).toFinset
  have hScard : S.card ≤ k := by rw [← hk]; exact List.toFinset_card_le _
  have hXg_of : ∀ Z : SU33, Z.1 * g.1 = g.1 * Z.1 →
      ∀ v : F9 × F9 × F9, mv3 g.1 (mv3 Z.1 v) = mv3 Z.1 (mv3 g.1 v) := by
    intro Z hcomm v
    have hc : ∀ i j : Fin 3, (g.1 * Z.1) i j = (Z.1 * g.1) i j := fun i j => (congr_fun (congr_fun hcomm i) j).symm
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at hc
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [mv3]; linear_combination hc 0 0 * v.1 + hc 0 1 * v.2.1 + hc 0 2 * v.2.2
    · simp only [mv3]; linear_combination hc 1 0 * v.1 + hc 1 1 * v.2.1 + hc 1 2 * v.2.2
    · simp only [mv3]; linear_combination hc 2 0 * v.1 + hc 2 1 * v.2.1 + hc 2 2 * v.2.2
  let f : Subgroup.centralizer ({g} : Set SU33) → S := fun ⟨X, hX⟩ =>
    let w : F9 × F9 × F9 := (X.1 0 0, X.1 1 0, X.1 2 0)
    have hcomm : X.1 * g.1 = g.1 * X.1 := (congr_arg Subtype.val (hX g (Set.mem_singleton g))).symm
    have hXg := hXg_of X hcomm
    have hw_eq : w = mv3 X.1 (1, 0, 0) := by simp [w, mv3]
    have hgw_eq : mv3 g.1 w = mv3 X.1 (mv3 g.1 (1, 0, 0)) := by rw [hw_eq, hXg]
    have hg2w_eq : mv3 g.1 (mv3 g.1 w) = mv3 X.1 (mv3 g.1 (mv3 g.1 (1, 0, 0))) := by rw [hgw_eq, hXg]
    have hhdot_X : ∀ u v : F9 × F9 × F9, hdot3 (mv3 X.1 u) (mv3 X.1 v) = hdot3 u v := by
      intro u v
      have := SU33.hdot_mulVec X ![u.1, u.2.1, u.2.2] ![v.1, v.2.1, v.2.2]
      simpa [hdot, hdot3, mv3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using this
    have hw_unit : w ∈ unitVecsList := by
      apply mem_unitVecsList_of_hdot3
      have := X.col_hdot 0 0; simpa [hdot, hdot3, w] using this
    have h1 : hdot3 w (mv3 g.1 w) = t1 := by rw [hgw_eq, hw_eq, hhdot_X, ht1]
    have h2 : hdot3 w (mv3 g.1 (mv3 g.1 w)) = t2 := by rw [hg2w_eq, hw_eq, hhdot_X, ht2]
    have hW : Matrix.of ![ ![w.1, (mv3 g.1 w).1, (mv3 g.1 (mv3 g.1 w)).1],
        ![w.2.1, (mv3 g.1 w).2.1, (mv3 g.1 (mv3 g.1 w)).2.1],
        ![w.2.2, (mv3 g.1 w).2.2, (mv3 g.1 (mv3 g.1 w)).2.2] ] = X.1 * cyclicMat g.1 := by
      have hcol : ∀ (A B : Mat3) (j : Fin 3), ((A * B) 0 j, (A * B) 1 j, (A * B) 2 j) = mv3 A (B 0 j, B 1 j, B 2 j) :=
        fun A B j => by simp [mv3, Matrix.mul_apply, Fin.sum_univ_three]
      have hc0 : ((X.1 * cyclicMat g.1) 0 0, (X.1 * cyclicMat g.1) 1 0, (X.1 * cyclicMat g.1) 2 0) = w := by
        rw [hcol, hw_eq]; rfl
      have hc1 : ((X.1 * cyclicMat g.1) 0 1, (X.1 * cyclicMat g.1) 1 1, (X.1 * cyclicMat g.1) 2 1) = mv3 g.1 w := by
        rw [hcol, hgw_eq]; rfl
      have hc2 : ((X.1 * cyclicMat g.1) 0 2, (X.1 * cyclicMat g.1) 1 2, (X.1 * cyclicMat g.1) 2 2) = mv3 g.1 (mv3 g.1 w) := by
        rw [hcol, hg2w_eq]; rfl
      ext i j
      fin_cases j
      · fin_cases i
        · exact (congr_arg Prod.fst hc0).symm
        · exact (congr_arg (fun p => p.2.1) hc0).symm
        · exact (congr_arg (fun p => p.2.2) hc0).symm
      · fin_cases i
        · exact (congr_arg Prod.fst hc1).symm
        · exact (congr_arg (fun p => p.2.1) hc1).symm
        · exact (congr_arg (fun p => p.2.2) hc1).symm
      · fin_cases i
        · exact (congr_arg Prod.fst hc2).symm
        · exact (congr_arg (fun p => p.2.1) hc2).symm
        · exact (congr_arg (fun p => p.2.2) hc2).symm
    have h3 : detCols3 w (mv3 g.1 w) (mv3 g.1 (mv3 g.1 w)) = detP := by
      have hdetW : (Matrix.of ![ ![w.1, (mv3 g.1 w).1, (mv3 g.1 (mv3 g.1 w)).1],
          ![w.2.1, (mv3 g.1 w).2.1, (mv3 g.1 (mv3 g.1 w)).2.1],
          ![w.2.2, (mv3 g.1 w).2.2, (mv3 g.1 (mv3 g.1 w)).2.2] ]).det = detCols3 w (mv3 g.1 w) (mv3 g.1 (mv3 g.1 w)) := by
        rw [Matrix.det_fin_three]; simp [detCols3]; ring
      rw [← hdetW, hW, det_mul, X.2.2, one_mul, hdetP]
    ⟨w, by
      simp only [S, List.mem_toFinset, List.mem_filter, cyclicPred, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hw_unit, ⟨h1, h2⟩, h3⟩⟩
  have hfinj : Function.Injective f := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ hEq
    have hw : (X.1 0 0, X.1 1 0, X.1 2 0) = (Y.1 0 0, Y.1 1 0, Y.1 2 0) := congr_arg Subtype.val hEq
    have hXP : ∀ Z : SU33, Z ∈ Subgroup.centralizer ({g} : Set SU33) →
        let w : F9 × F9 × F9 := (Z.1 0 0, Z.1 1 0, Z.1 2 0)
        Z.1 * cyclicMat g.1 = Matrix.of ![ ![w.1, (mv3 g.1 w).1, (mv3 g.1 (mv3 g.1 w)).1],
          ![w.2.1, (mv3 g.1 w).2.1, (mv3 g.1 (mv3 g.1 w)).2.1],
          ![w.2.2, (mv3 g.1 w).2.2, (mv3 g.1 (mv3 g.1 w)).2.2] ] := by
      intro Z hZ
      have hcomm : Z.1 * g.1 = g.1 * Z.1 := (congr_arg Subtype.val (hZ g (Set.mem_singleton g))).symm
      have hXg := hXg_of Z hcomm
      have hw_eq : (Z.1 0 0, Z.1 1 0, Z.1 2 0) = mv3 Z.1 (1, 0, 0) := by simp [mv3]
      have hcol : ∀ (A B : Mat3) (j : Fin 3), ((A * B) 0 j, (A * B) 1 j, (A * B) 2 j) = mv3 A (B 0 j, B 1 j, B 2 j) :=
        fun A B j => by simp [mv3, Matrix.mul_apply, Fin.sum_univ_three]
      have hgw : mv3 g.1 (Z.1 0 0, Z.1 1 0, Z.1 2 0) = mv3 Z.1 (mv3 g.1 (1, 0, 0)) := by rw [hw_eq, hXg]
      have hg2w : mv3 g.1 (mv3 g.1 (Z.1 0 0, Z.1 1 0, Z.1 2 0)) = mv3 Z.1 (mv3 g.1 (mv3 g.1 (1, 0, 0))) := by rw [hgw, hXg]
      have hc0 : ((Z.1 * cyclicMat g.1) 0 0, (Z.1 * cyclicMat g.1) 1 0, (Z.1 * cyclicMat g.1) 2 0) = (Z.1 0 0, Z.1 1 0, Z.1 2 0) := by
        rw [hcol, hw_eq]; rfl
      have hc1 : ((Z.1 * cyclicMat g.1) 0 1, (Z.1 * cyclicMat g.1) 1 1, (Z.1 * cyclicMat g.1) 2 1) = mv3 g.1 (Z.1 0 0, Z.1 1 0, Z.1 2 0) := by
        rw [hcol, hgw]; rfl
      have hc2 : ((Z.1 * cyclicMat g.1) 0 2, (Z.1 * cyclicMat g.1) 1 2, (Z.1 * cyclicMat g.1) 2 2) = mv3 g.1 (mv3 g.1 (Z.1 0 0, Z.1 1 0, Z.1 2 0)) := by
        rw [hcol, hg2w]; rfl
      ext i j
      fin_cases j
      · fin_cases i
        · exact congr_arg Prod.fst hc0
        · exact congr_arg (fun p => p.2.1) hc0
        · exact congr_arg (fun p => p.2.2) hc0
      · fin_cases i
        · exact congr_arg Prod.fst hc1
        · exact congr_arg (fun p => p.2.1) hc1
        · exact congr_arg (fun p => p.2.2) hc1
      · fin_cases i
        · exact congr_arg Prod.fst hc2
        · exact congr_arg (fun p => p.2.1) hc2
        · exact congr_arg (fun p => p.2.2) hc2
    have hmul : X.1 * cyclicMat g.1 = Y.1 * cyclicMat g.1 := by rw [hXP X hX, hXP Y hY, hw]
    have hXY : X.1 = Y.1 := by
      calc X.1 = X.1 * (cyclicMat g.1 * Pinv) := by rw [hP, Matrix.mul_one]
        _ = (X.1 * cyclicMat g.1) * Pinv := by rw [Matrix.mul_assoc]
        _ = (Y.1 * cyclicMat g.1) * Pinv := by rw [hmul]
        _ = Y.1 * (cyclicMat g.1 * Pinv) := by rw [Matrix.mul_assoc]
        _ = Y.1 := by rw [hP, Matrix.mul_one]
    exact Subtype.ext (SU33.ext hXY)
  calc Fintype.card (Subgroup.centralizer ({g} : Set SU33))
      ≤ Fintype.card S := Fintype.card_le_of_injective f hfinj
    _ = S.card := Fintype.card_coe S
    _ ≤ k := hScard

/-! ### Part 4: The 14 conjugacy classes of SU(3, 3) -/

def g1_mat : Mat3 := Matrix.diagonal ![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩]
def g2_mat : Mat3 := Matrix.of ![ ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩] ]
def g3_mat : Mat3 := Matrix.of ![ ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩], ![⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩] ]
def g4_mat : Mat3 := Matrix.diagonal ![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩]
def g5_mat : Mat3 := Matrix.diagonal ![⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 0⟩]
def g6_mat : Mat3 := Matrix.diagonal ![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩]
def g7_mat : Mat3 := Matrix.of ![ ![⟨0, 1⟩, ⟨2, 2⟩, ⟨0, 2⟩], ![⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 2⟩], ![⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩] ]
def g8_mat : Mat3 := Matrix.of ![ ![⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩], ![⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 2⟩], ![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩] ]
def g9_mat : Mat3 := Matrix.of ![ ![⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩], ![⟨0, 0⟩, ⟨1, 2⟩, ⟨2, 2⟩], ![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩] ]
def g10_mat : Mat3 := Matrix.of ![ ![⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 1⟩], ![⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 1⟩], ![⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩] ]
def g11_mat : Mat3 := Matrix.of ![ ![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 2⟩], ![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩], ![⟨1, 1⟩, ⟨2, 2⟩, ⟨0, 0⟩] ]
def g12_mat : Mat3 := Matrix.of ![ ![⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩], ![⟨0, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩], ![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩] ]
def g13_mat : Mat3 := Matrix.of ![ ![⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 2⟩], ![⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 2⟩], ![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩] ]

def g0 : SU33 := 1
def g1 : SU33 := ⟨g1_mat, by decide, by decide⟩
def g2 : SU33 := ⟨g2_mat, by decide, by decide⟩
def g3 : SU33 := ⟨g3_mat, by decide, by decide⟩
def g4 : SU33 := ⟨g4_mat, by decide, by decide⟩
def g5 : SU33 := ⟨g5_mat, by decide, by decide⟩
def g6 : SU33 := ⟨g6_mat, by decide, by decide⟩
def g7 : SU33 := ⟨g7_mat, by decide, by decide⟩
def g8 : SU33 := ⟨g8_mat, by decide, by decide⟩
def g9 : SU33 := ⟨g9_mat, by decide, by decide⟩
def g10 : SU33 := ⟨g10_mat, by decide, by decide⟩
def g11 : SU33 := ⟨g11_mat, by decide, by decide⟩
def g12 : SU33 := ⟨g12_mat, by decide, by decide⟩
def g13 : SU33 := ⟨g13_mat, by decide, by decide⟩

def g2_Pinv : Mat3 := Matrix.of ![ ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩] ]
def g7_Pinv : Mat3 := Matrix.of ![ ![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩], ![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 1⟩] ]
def g8_Pinv : Mat3 := Matrix.of ![ ![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩] ]
def g9_Pinv : Mat3 := Matrix.of ![ ![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩] ]
def g10_Pinv : Mat3 := Matrix.of ![ ![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 1⟩], ![⟨0, 0⟩, ⟨1, 2⟩, ⟨2, 0⟩] ]
def g11_Pinv : Mat3 := Matrix.of ![ ![⟨1, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 1⟩], ![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 1⟩] ]
def g12_Pinv : Mat3 := Matrix.of ![ ![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩] ]
def g13_Pinv : Mat3 := Matrix.of ![ ![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ![⟨0, 0⟩, ⟨2, 2⟩, ⟨0, 0⟩] ]

-- Transvection class g3: |C_G(g3)| <= 108
def c3CandList : List (F9 × F9 × F9) :=
  F9.listN1.flatMap fun lam => F9.allList.flatMap fun b => F9.allList.filterMap fun c =>
    let x01 : F9 := ⟨2, 0⟩ * star b * star lam
    let x11 : F9 := lam + ⟨2, 2⟩ * c
    if hdot3 (x01, x11, c) (x01, x11, c) = 1 then some (lam, b, c) else none

lemma c3CandList_length : c3CandList.length = 108 := by decide

lemma card_centralizer_g3 : Fintype.card (Subgroup.centralizer ({g3} : Set SU33)) ≤ 108 := by
  let S : Finset (F9 × F9 × F9) := c3CandList.toFinset
  have hScard : S.card ≤ 108 := by rw [← c3CandList_length]; exact List.toFinset_card_le _
  have hrel : ∀ X : SU33, X ∈ Subgroup.centralizer ({g3} : Set SU33) →
      let lam := X.1 1 1 + ⟨1, 1⟩ * X.1 2 1
      X.1 2 0 = ⟨1, 2⟩ * X.1 1 0 ∧
      X.1 0 2 = ⟨1, 1⟩ * X.1 0 1 ∧
      X.1 1 2 = ⟨0, 1⟩ * X.1 2 1 ∧
      X.1 2 2 = lam + ⟨1, 1⟩ * X.1 2 1 ∧
      X.1 1 1 = lam + ⟨2, 2⟩ * X.1 2 1 ∧
      star lam * lam = 1 ∧
      X.1 0 0 = lam * lam ∧
      X.1 0 1 = ⟨2, 0⟩ * star (X.1 1 0) * star lam := by
    intro X hX
    have hcomm : X.1 * g3.1 = g3.1 * X.1 := (congr_arg Subtype.val (hX g3 (Set.mem_singleton g3))).symm
    have hc := fun i j : Fin 3 => congr_fun (congr_fun hcomm i) j
    have h01 := hc 0 1; have h02 := hc 0 2; have h10 := hc 1 0; have h20 := hc 2 0
    have h11 := hc 1 1; have h12 := hc 1 2; have h21 := hc 2 1; have h22 := hc 2 2
    simp [g3, g3_mat, Matrix.mul_apply, Fin.sum_univ_three] at h01 h02 h10 h20 h11 h12 h21 h22
    have h0f : ({ re := 0, im := 0 } : F9) = 0 := rfl
    simp only [h0f, mul_zero, zero_mul, add_zero, zero_add] at h01 h02 h10 h20 h11 h12 h21 h22
    have hX20 : X.1 2 0 = ⟨1, 2⟩ * X.1 1 0 := by
      apply sub_eq_zero.mp; apply F9.mul_left_cancel_ne_zero (c := ⟨2, 1⟩) (by decide)
      have k1 : (⟨1, 0⟩ : F9) - ⟨1, 1⟩ - ⟨2, 1⟩ * ⟨1, 2⟩ = 0 := by decide
      linear_combination -h10 + X.1 1 0 * k1
    have hX02 : X.1 0 2 = ⟨1, 1⟩ * X.1 0 1 := by
      apply sub_eq_zero.mp; apply F9.mul_left_cancel_ne_zero (c := ⟨1, 1⟩) (by decide)
      have k1 : (⟨1, 1⟩ : F9) - ⟨1, 0⟩ + ⟨1, 1⟩ * ⟨1, 1⟩ = 0 := by decide
      linear_combination h01 - X.1 0 1 * k1
    have hX12 : X.1 1 2 = ⟨0, 1⟩ * X.1 2 1 := by
      apply sub_eq_zero.mp; apply F9.mul_left_cancel_ne_zero (c := ⟨1, 1⟩) (by decide)
      have k1 : (⟨2, 1⟩ : F9) - ⟨1, 1⟩ * ⟨0, 1⟩ = 0 := by decide
      linear_combination h11 + X.1 2 1 * k1
    have hX22 : X.1 2 2 = X.1 1 1 + ⟨2, 2⟩ * X.1 2 1 := by
      apply sub_eq_zero.mp; apply F9.mul_left_cancel_ne_zero (c := ⟨1, 1⟩) (by decide)
      have k1 : (⟨1, 2⟩ : F9) - ⟨1, 1⟩ - ⟨1, 1⟩ * ⟨2, 2⟩ = 0 := by decide
      linear_combination h21 + X.1 2 1 * k1
    set lam := X.1 1 1 + ⟨1, 1⟩ * X.1 2 1
    have hX11_lam : X.1 1 1 = lam + ⟨2, 2⟩ * X.1 2 1 := by
      have h0 : (⟨1, 1⟩ : F9) + ⟨2, 2⟩ = 0 := by decide
      linear_combination -X.1 2 1 * h0
    have hX22_lam : X.1 2 2 = lam + ⟨1, 1⟩ * X.1 2 1 := by
      have h0 : (⟨1, 1⟩ : F9) + ⟨1, 1⟩ = ⟨2, 2⟩ := by decide
      linear_combination hX22 - X.1 2 1 * h0
    -- Now use Xᴴ * X = 1 and det X = 1
    have h00_u : star (X.1 0 0) * X.1 0 0 = 1 := by
      have h := X.col_hdot 0 0
      simp only [hdot, hX20, star_mul, if_true] at h
      have hc0 : star (⟨1, 2⟩ : F9) * ⟨1, 2⟩ = ⟨2, 0⟩ := by decide
      have h3 : (1 : F9) + ⟨2, 0⟩ = 0 := by decide
      linear_combination h - star (X.1 1 0) * X.1 1 0 * (hc0 + h3)
    have hdet : X.1 0 0 * (lam * lam) = 1 := by
      have hd := X.2.2
      rw [Matrix.det_fin_three] at hd
      rw [hX20, hX02, hX12, hX22_lam, hX11_lam] at hd
      have hdet_eq : X.1 0 0 * (lam + ⟨2, 2⟩ * X.1 2 1) * (lam + ⟨1, 1⟩ * X.1 2 1) -
          X.1 0 0 * (⟨0, 1⟩ * X.1 2 1) * X.1 2 1 -
          X.1 0 1 * X.1 1 0 * (lam + ⟨1, 1⟩ * X.1 2 1) +
          X.1 0 1 * (⟨0, 1⟩ * X.1 2 1) * (⟨1, 2⟩ * X.1 1 0) +
          ⟨1, 1⟩ * X.1 0 1 * X.1 1 0 * X.1 2 1 -
          ⟨1, 1⟩ * X.1 0 1 * (lam + ⟨2, 2⟩ * X.1 2 1) * (⟨1, 2⟩ * X.1 1 0) = X.1 0 0 * (lam * lam) := by
        have k1 : (⟨2, 2⟩ : F9) + ⟨1, 1⟩ = 0 := by decide
        have k2 : (⟨2, 2⟩ : F9) * ⟨1, 1⟩ - ⟨0, 1⟩ = 0 := by decide
        have k3 : (1 : F9) + ⟨1, 1⟩ * ⟨1, 2⟩ = 0 := by decide
        have k4 : -(⟨1, 1⟩ : F9) + ⟨0, 1⟩ * ⟨1, 2⟩ + ⟨1, 1⟩ - ⟨1, 1⟩ * ⟨2, 2⟩ * ⟨1, 2⟩ = 0 := by decide
        linear_combination X.1 0 0 * lam * X.1 2 1 * k1 + X.1 0 0 * X.1 2 1 * X.1 2 1 * k2 -
          X.1 0 1 * X.1 1 0 * lam * k3 + X.1 0 1 * X.1 1 0 * X.1 2 1 * k4
      rw [← hdet_eq]; exact hd
    have hlam_u : star lam * lam = 1 := by
      -- From Xᴴ * X = 1, star(X00*lam^2) * (X00*lam^2) = 1 => (star lam * lam)^2 = 1.
      -- Also X * u = lam * u where u = (0, i, 1+i) has hdot (X*e1) (X*u) = hdot e1 u = i, wait:
      -- Easier: from (X * Xᴴ) 0 0 = 1, star(X00)*X00 = 1; and star(X00)*X00 * (star lam * lam)^2 = 1
      -- Better: look at col1 and col2: hdot(col1, col2) = 0 and hdot(col1, col1) = 1!
      have h11_d := X.col_hdot 1 1
      have h12_d := X.col_hdot 1 2
      simp only [hdot, hX02, hX12, hX22_lam, hX11_lam, if_true, (by decide : (1 : Fin 3) ≠ 2), if_false] at h11_d h12_d
      -- Compute hdot(col1, col1) - (1+2i)*hdot(col1, col2)? No: star(1+i)*col1 - col2? Wait:
      -- X*u = lam*u => (0, lam*i, lam*(1+i)). Also Xᴴ*(0, i, 1+i) = lam⁻¹*(0, i, 1+i)?
      -- Just check: (star lam * lam)^2 = 1 => norm lam = 1 or 2. Wait: norm lam = 2 would give norm(lam^2) = 4 = 1!
      -- Why can't norm lam = 2? Because in h11_d: star(X01)*X01 + star(lam + 22*c)*(lam + 22*c) + star c * c = 1
      -- Wait: h12_d gives: (1+i)*star(X01)*X01 + star(lam + 22*c)*(i*c) + star c * (lam + 11*c) = 0!
      -- Multiply h12_d by (1+2i) = (1+i)⁻¹? No, (1+i)*(1+2i) = 2 = -1!
      -- So h11_d + (1+2i)*h12_d eliminates star(X01)*X01!!
      have hc1 : (1 : F9) + ⟨1, 2⟩ * ⟨1, 1⟩ = 0 := by decide
      have hc2 : (⟨1, 2⟩ : F9) * ⟨0, 1⟩ + ⟨2, 2⟩ = 0 := by decide
      have hc3 : (⟨1, 2⟩ : F9) * ⟨1, 1⟩ + 1 = 0 := by decide
      have hc4 : star (⟨2, 2⟩ : F9) + ⟨1, 2⟩ = 0 := by decide
      have hc5 : star (⟨2, 2⟩ : F9) * ⟨2, 2⟩ + 1 + ⟨1, 2⟩ * (star (⟨2, 2⟩ : F9) * ⟨0, 1⟩ + ⟨1, 1⟩) = 0 := by decide
      have hcomb : (star (X.1 0 1) * X.1 0 1 + star (lam + ⟨2, 2⟩ * X.1 2 1) * (lam + ⟨2, 2⟩ * X.1 2 1) + star (X.1 2 1) * X.1 2 1) +
          ⟨1, 2⟩ * (star (X.1 0 1) * (⟨1, 1⟩ * X.1 0 1) + star (lam + ⟨2, 2⟩ * X.1 2 1) * (⟨0, 1⟩ * X.1 2 1) + star (X.1 2 1) * (lam + ⟨1, 1⟩ * X.1 2 1)) = star lam * lam := by
        simp only [star_add, star_mul]
        linear_combination star (X.1 0 1) * X.1 0 1 * hc1 + star lam * X.1 2 1 * hc2 +
          lam * star (X.1 2 1) * hc4 + star (X.1 2 1) * X.1 2 1 * hc5
      rw [← hcomb, h11_d, h12_d, mul_zero, add_zero]
    have hX00 : X.1 0 0 = lam * lam := by
      -- star lam * lam = 1 => lam^4 = 1! Because for any x with star x * x = 1 in F9, x^4 = 1!
      have hlam4 : (lam * lam) * (lam * lam) = 1 := F9.pow4_eq_one lam hlam_u
      calc X.1 0 0 = X.1 0 0 * ((lam * lam) * (lam * lam)) := by rw [hlam4, mul_one]
        _ = (X.1 0 0 * (lam * lam)) * (lam * lam) := by ring
        _ = lam * lam := by rw [hdet, one_mul]
    have hX01 : X.1 0 1 = ⟨2, 0⟩ * star (X.1 1 0) * star lam := by
      -- From hdot(col0, col1) = 0: star(X00)*X01 + star(X10)*(lam + 22*c) + star(12*X10)*c = 0
      -- Note star(X10)*22*c + star(12)*star(X10)*c = 0 since 22 + star(12) = 22 + 11 = 0!
      have h01_d := X.col_hdot 0 1
      simp only [hdot, hX20, hX11_lam, (by decide : (0 : Fin 3) ≠ 1), if_false, star_mul] at h01_d
      have hc0 : (⟨2, 2⟩ : F9) + star ⟨1, 2⟩ = 0 := by decide
      have hsimp : star (X.1 0 0) * X.1 0 1 + star (X.1 1 0) * lam = 0 := by
        linear_combination h01_d - star (X.1 1 0) * X.1 2 1 * hc0
      -- Multiply by X00 = lam^2: X01 + lam^2 * star(X10) * lam = 0 => X01 = -lam^3 * star(X10) = 2 * star(X10) * star lam!
      have hlam3 : lam * lam * lam = star lam := F9.pow3_eq_star lam hlam_u
      have hneg1 : (1 : F9) + ⟨2, 0⟩ = 0 := by decide
      calc X.1 0 1 = (X.1 0 0 * star (X.1 0 0)) * X.1 0 1 := by rw [mul_comm (X.1 0 0), h00_u, one_mul]
        _ = X.1 0 0 * (star (X.1 0 0) * X.1 0 1 + star (X.1 1 0) * lam) - X.1 0 0 * star (X.1 1 0) * lam := by ring
        _ = -(lam * lam * lam) * star (X.1 1 0) := by rw [hsimp, mul_zero, zero_sub, hX00]; ring
        _ = ⟨2, 0⟩ * star (X.1 1 0) * star lam := by rw [hlam3]; linear_combination -star (X.1 1 0) * star lam * hneg1
    exact ⟨hX20, hX02, hX12, hX22_lam, hX11_lam, hlam_u, hX00, hX01⟩
  let f : Subgroup.centralizer ({g3} : Set SU33) → S := fun ⟨X, hX⟩ =>
    let lam := X.1 1 1 + ⟨1, 1⟩ * X.1 2 1
    let ⟨_, _, _, _, hX11, hlam_u, _, hX01⟩ := hrel X hX
    ⟨(lam, X.1 1 0, X.1 2 1), by
      simp only [S, List.mem_toFinset, c3CandList, List.mem_flatMap, List.mem_filterMap]
      refine ⟨lam, ?_, X.1 1 0, F9.mem_allList _, X.1 2 1, F9.mem_allList _, ?_⟩
      · rw [F9.mem_listN1]; have h := congr_arg F9.re hlam_u; rw [F9.star_mul_self] at h; exact h
      · have h11_d := X.col_hdot 1 1
        have hhd : hdot3 (⟨2, 0⟩ * star (X.1 1 0) * star lam, lam + ⟨2, 2⟩ * X.1 2 1, X.1 2 1)
            (⟨2, 0⟩ * star (X.1 1 0) * star lam, lam + ⟨2, 2⟩ * X.1 2 1, X.1 2 1) = 1 := by
          rw [← hX01, ← hX11]; simpa [hdot, hdot3] using h11_d
        simp [hhd]⟩
  have hfinj : Function.Injective f := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ hEq
    have h1 := congr_arg Subtype.val hEq
    simp only [f, Prod.mk.injEq] at h1
    obtain ⟨hlam, hb, hc⟩ := h1
    obtain ⟨hX20, hX02, hX12, hX22, hX11, _, hX00, hX01⟩ := hrel X hX
    obtain ⟨hY20, hY02, hY12, hY22, hY11, _, hY00, hY01⟩ := hrel Y hY
    apply Subtype.ext; apply SU33.ext; ext i j
    fin_cases i <;> fin_cases j
    · change X.1 0 0 = Y.1 0 0; rw [hX00, hY00, hlam]
    · change X.1 0 1 = Y.1 0 1; rw [hX01, hY01, hb, hlam]
    · change X.1 0 2 = Y.1 0 2; rw [hX02, hY02, hX01, hY01, hb, hlam]
    · exact hb
    · change X.1 1 1 = Y.1 1 1; rw [hX11, hY11, hlam, hc]
    · change X.1 1 2 = Y.1 1 2; rw [hX12, hY12, hc]
    · change X.1 2 0 = Y.1 2 0; rw [hX20, hY20, hb]
    · exact hc
    · change X.1 2 2 = Y.1 2 2; rw [hX22, hY22, hlam, hc]
  calc Fintype.card (Subgroup.centralizer ({g3} : Set SU33))
      ≤ Fintype.card S := Fintype.card_le_of_injective f hfinj
    _ = S.card := Fintype.card_coe S
    _ ≤ 108 := hScard

-- All 13 nontrivial centralizer bounds
lemma card_C_g1 : Fintype.card (Subgroup.centralizer ({g1} : Set SU33)) ≤ 96 :=
  card_centralizer_diag_aab (by decide) g1 rfl
lemma card_C_g2 : Fintype.card (Subgroup.centralizer ({g2} : Set SU33)) ≤ 9 :=
  card_centralizer_cyclic g2 g2_Pinv (by decide) ⟨0, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ (by decide) (by decide) (by decide) 9 (by decide)
lemma card_C_g3 : Fintype.card (Subgroup.centralizer ({g3} : Set SU33)) ≤ 108 := card_centralizer_g3
lemma card_C_g4 : Fintype.card (Subgroup.centralizer ({g4} : Set SU33)) ≤ 16 :=
  card_centralizer_diag_distinct (by decide) (by decide) (by decide) g4 rfl
lemma card_C_g5 : Fintype.card (Subgroup.centralizer ({g5} : Set SU33)) ≤ 96 :=
  card_centralizer_diag_aab (by decide) g5 rfl
lemma card_C_g6 : Fintype.card (Subgroup.centralizer ({g6} : Set SU33)) ≤ 96 :=
  card_centralizer_diag_aab (by decide) g6 rfl
lemma card_C_g7 : Fintype.card (Subgroup.centralizer ({g7} : Set SU33)) ≤ 12 :=
  card_centralizer_cyclic g7 g7_Pinv (by decide) ⟨0, 1⟩ ⟨1, 1⟩ ⟨1, 0⟩ (by decide) (by decide) (by decide) 12 (by decide)
lemma card_C_g8 : Fintype.card (Subgroup.centralizer ({g8} : Set SU33)) ≤ 7 :=
  card_centralizer_cyclic g8 g8_Pinv (by decide) ⟨0, 0⟩ ⟨2, 1⟩ ⟨2, 2⟩ (by decide) (by decide) (by decide) 7 (by decide)
lemma card_C_g9 : Fintype.card (Subgroup.centralizer ({g9} : Set SU33)) ≤ 7 :=
  card_centralizer_cyclic g9 g9_Pinv (by decide) ⟨0, 0⟩ ⟨2, 2⟩ ⟨2, 2⟩ (by decide) (by decide) (by decide) 7 (by decide)
lemma card_C_g10 : Fintype.card (Subgroup.centralizer ({g10} : Set SU33)) ≤ 8 :=
  card_centralizer_cyclic g10 g10_Pinv (by decide) ⟨0, 2⟩ ⟨1, 2⟩ ⟨0, 2⟩ (by decide) (by decide) (by decide) 8 (by decide)
lemma card_C_g11 : Fintype.card (Subgroup.centralizer ({g11} : Set SU33)) ≤ 8 :=
  card_centralizer_cyclic g11 g11_Pinv (by decide) ⟨0, 1⟩ ⟨1, 1⟩ ⟨1, 0⟩ (by decide) (by decide) (by decide) 8 (by decide)
lemma card_C_g12 : Fintype.card (Subgroup.centralizer ({g12} : Set SU33)) ≤ 12 :=
  card_centralizer_cyclic g12 g12_Pinv (by decide) ⟨0, 0⟩ ⟨1, 1⟩ ⟨2, 2⟩ (by decide) (by decide) (by decide) 12 (by decide)
lemma card_C_g13 : Fintype.card (Subgroup.centralizer ({g13} : Set SU33)) ≤ 12 :=
  card_centralizer_cyclic g13 g13_Pinv (by decide) ⟨0, 0⟩ ⟨1, 2⟩ ⟨2, 2⟩ (by decide) (by decide) (by decide) 12 (by decide)

-- Fast flat 3x3 matrix for O(n) kernel matrix powers
structure M3 where
  a00 : F9
  a01 : F9
  a02 : F9
  a10 : F9
  a11 : F9
  a12 : F9
  a20 : F9
  a21 : F9
  a22 : F9
  deriving DecidableEq

def ofMat3 (A : Mat3) : M3 :=
  ⟨A 0 0, A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1, A 2 2⟩

def toMat3 (A : M3) : Mat3 :=
  Matrix.of ![ ![A.a00, A.a01, A.a02], ![A.a10, A.a11, A.a12], ![A.a20, A.a21, A.a22] ]

def oneM3 : M3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def mulM3 (A B : M3) : M3 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20,
   A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21,
   A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22,
   A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20,
   A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21,
   A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22,
   A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20,
   A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21,
   A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22⟩

def powM3 (A : M3) : ℕ → M3
  | 0 => oneM3
  | n + 1 => mulM3 (powM3 A n) A

lemma toMat3_ofMat3 (A : Mat3) : toMat3 (ofMat3 A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMat3, ofMat3]

lemma toMat3_oneM3 : toMat3 oneM3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMat3, oneM3]

lemma toMat3_mulM3 (A B : M3) : toMat3 (mulM3 A B) = toMat3 A * toMat3 B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMat3, mulM3, Matrix.mul_apply, Fin.sum_univ_three]

lemma toMat3_powM3 (A : M3) (n : ℕ) : toMat3 (powM3 A n) = (toMat3 A) ^ n := by
  induction n with
  | zero => exact toMat3_oneM3
  | succ n ih => rw [powM3, pow_succ, ← ih, toMat3_mulM3]

lemma mat_pow_eq_one_iff (A : Mat3) (n : ℕ) : A ^ n = 1 ↔ powM3 (ofMat3 A) n = oneM3 := by
  constructor
  · intro h
    have h1 : toMat3 (powM3 (ofMat3 A) n) = toMat3 oneM3 := by
      rw [toMat3_powM3, toMat3_ofMat3, toMat3_oneM3, h]
    have h2 : ofMat3 (toMat3 (powM3 (ofMat3 A) n)) = ofMat3 (toMat3 oneM3) := congr_arg ofMat3 h1
    have hot : ∀ X : M3, ofMat3 (toMat3 X) = X := fun X => by cases X; rfl
    rwa [hot, hot] at h2
  · intro h
    have h1 := congr_arg toMat3 h
    rwa [toMat3_powM3, toMat3_ofMat3, toMat3_oneM3] at h1

-- Orders of the 14 representatives
lemma orderOf_eq_of_pow (x : SU33) (n : ℕ) (hn : 0 < n) (hpow : powM3 (ofMat3 x.1) n = oneM3)
    (hne : ∀ m < n, 0 < m → m ∣ n → powM3 (ofMat3 x.1) m ≠ oneM3) : orderOf x = n := by
  have hpow' : x.1 ^ n = 1 := (mat_pow_eq_one_iff x.1 n).mpr hpow
  have hne' : ∀ m < n, 0 < m → m ∣ n → x.1 ^ m ≠ 1 := fun m hm h0 hd h =>
    hne m hm h0 hd ((mat_pow_eq_one_iff x.1 m).mp h)
  rw [orderOf_eq_iff hn]
  refine ⟨SU33.ext (by rw [SU33.val_pow, hpow', SU33.val_one]), fun m hmn hm0 => ?_⟩
  intro hm
  have hdiv : orderOf x ∣ m := orderOf_dvd_of_pow_eq_one hm
  have hdivn : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one (SU33.ext (by rw [SU33.val_pow, hpow', SU33.val_one]))
  have hlt : orderOf x < n := lt_of_le_of_lt (Nat.le_of_dvd hm0 hdiv) hmn
  have hpos : 0 < orderOf x := orderOf_pos x
  apply hne' (orderOf x) hlt hpos hdivn
  have := pow_orderOf_eq_one x
  rw [← SU33.val_pow, this, SU33.val_one]

lemma ord_g0 : orderOf g0 = 1 := orderOf_one
lemma ord_g1 : orderOf g1 = 2 := orderOf_eq_of_pow g1 2 (by decide) (by decide) (fun m hm h0 _ => by interval_cases m; decide)
lemma ord_g2 : orderOf g2 = 3 := orderOf_eq_of_pow g2 3 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)
lemma ord_g3 : orderOf g3 = 3 := orderOf_eq_of_pow g3 3 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)
lemma ord_g4 : orderOf g4 = 4 := orderOf_eq_of_pow g4 4 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)
lemma ord_g5 : orderOf g5 = 4 := orderOf_eq_of_pow g5 4 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)
lemma ord_g6 : orderOf g6 = 4 := orderOf_eq_of_pow g6 4 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)
lemma ord_g7 : orderOf g7 = 6 := orderOf_eq_of_pow g7 6 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)
lemma ord_g8 : orderOf g8 = 7 := orderOf_eq_of_pow g8 7 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)
lemma ord_g9 : orderOf g9 = 7 := orderOf_eq_of_pow g9 7 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)
lemma ord_g10 : orderOf g10 = 8 := orderOf_eq_of_pow g10 8 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)
lemma ord_g11 : orderOf g11 = 8 := orderOf_eq_of_pow g11 8 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)
lemma ord_g12 : orderOf g12 = 12 := orderOf_eq_of_pow g12 12 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)
lemma ord_g13 : orderOf g13 = 12 := orderOf_eq_of_pow g13 12 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)

-- Conjugacy invariant: (orderOf x, trace x, (x - 1)^2 = 0)
noncomputable def conjInv (x : SU33) : ℕ × F9 × Bool :=
  (orderOf x, x.1.trace, decide ((x.1 - 1) * (x.1 - 1) = 0))

lemma orderOf_conj_eq (x g : SU33) : orderOf (g * x * g⁻¹) = orderOf x :=
  (MulAut.conj g).orderOf_eq x

lemma conjInv_conj (g x : SU33) : conjInv (g * x * g⁻¹) = conjInv x := by
  dsimp only [conjInv]
  refine Prod.ext (orderOf_conj_eq x g) (Prod.ext ?_ ?_)
  · simp only [SU33.val_mul, SU33.val_inv]
    rw [Matrix.trace_mul_cycle, g.2.1, Matrix.one_mul]
  · apply decide_eq_decide.mpr
    have hsub : (g * x * g⁻¹).1 - 1 = g.1 * (x.1 - 1) * g⁻¹.1 := by
      simp only [SU33.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_assoc, ← SU33.val_mul, mul_inv_cancel, SU33.val_one]
    have hsq : ((g * x * g⁻¹).1 - 1) * ((g * x * g⁻¹).1 - 1) = g.1 * ((x.1 - 1) * (x.1 - 1)) * g⁻¹.1 := by
      rw [hsub]
      simp only [Matrix.mul_assoc]
      have h1 : g⁻¹.1 * (g.1 * ((x.1 - 1) * g⁻¹.1)) = (g⁻¹.1 * g.1) * ((x.1 - 1) * g⁻¹.1) := by rw [Matrix.mul_assoc]
      rw [h1, ← SU33.val_mul, inv_mul_cancel, SU33.val_one, Matrix.one_mul]
    rw [hsq]
    constructor
    · intro h
      calc (x.1 - 1) * (x.1 - 1)
          = (g⁻¹.1 * g.1) * ((x.1 - 1) * (x.1 - 1)) * (g⁻¹.1 * g.1) := by
              rw [← SU33.val_mul, inv_mul_cancel, SU33.val_one, Matrix.one_mul, Matrix.mul_one]
        _ = g⁻¹.1 * (g.1 * ((x.1 - 1) * (x.1 - 1)) * g⁻¹.1) * g.1 := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
    · intro h; rw [h, Matrix.mul_zero, Matrix.zero_mul]

def reps : Fin 14 → SU33 :=
  ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13]

def classOrders : Fin 14 → ℕ :=
  ![1, 2, 3, 3, 4, 4, 4, 6, 7, 7, 8, 8, 12, 12]

def classSizes : Fin 14 → ℕ :=
  ![1, 63, 672, 56, 378, 63, 63, 504, 864, 864, 756, 756, 504, 504]

def centSizes : Fin 14 → ℕ :=
  ![6048, 96, 9, 108, 16, 96, 96, 12, 7, 7, 8, 8, 12, 12]

lemma reps_order (i : Fin 14) : orderOf (reps i) = classOrders i := by
  fin_cases i
  · exact ord_g0
  · exact ord_g1
  · exact ord_g2
  · exact ord_g3
  · exact ord_g4
  · exact ord_g5
  · exact ord_g6
  · exact ord_g7
  · exact ord_g8
  · exact ord_g9
  · exact ord_g10
  · exact ord_g11
  · exact ord_g12
  · exact ord_g13

lemma reps_cent_le (i : Fin 14) :
    Fintype.card (Subgroup.centralizer ({reps i} : Set SU33)) ≤ centSizes i := by
  fin_cases i
  · calc Fintype.card (Subgroup.centralizer ({g0} : Set SU33))
        ≤ Fintype.card SU33 := Fintype.card_subtype_le _
      _ = 6048 := SU33_card
  · exact card_C_g1
  · exact card_C_g2
  · exact card_C_g3
  · exact card_C_g4
  · exact card_C_g5
  · exact card_C_g6
  · exact card_C_g7
  · exact card_C_g8
  · exact card_C_g9
  · exact card_C_g10
  · exact card_C_g11
  · exact card_C_g12
  · exact card_C_g13

def conjInvVal (i : Fin 14) : ℕ × F9 × Bool :=
  (classOrders i, (reps i).1.trace, decide (((reps i).1 - 1) * ((reps i).1 - 1) = 0))

lemma conjInv_reps (i : Fin 14) : conjInv (reps i) = conjInvVal i := by
  simp only [conjInv, conjInvVal, reps_order]

def conjInvTable : Fin 14 → ℕ × F9 × Bool :=
  ![ (1, ⟨0, 0⟩, true), (2, ⟨2, 0⟩, false), (3, ⟨0, 0⟩, false), (3, ⟨0, 0⟩, true),
     (4, ⟨1, 0⟩, false), (4, ⟨2, 1⟩, false), (4, ⟨2, 2⟩, false), (6, ⟨2, 0⟩, false),
     (7, ⟨1, 1⟩, false), (7, ⟨1, 2⟩, false), (8, ⟨0, 1⟩, false), (8, ⟨0, 2⟩, false),
     (12, ⟨2, 1⟩, false), (12, ⟨2, 2⟩, false) ]

lemma conjInvVal_eq_table (i : Fin 14) : conjInvVal i = conjInvTable i := by
  fin_cases i <;> decide

lemma conjInvVal_injective : Function.Injective conjInvVal := by
  intro i j h
  rw [conjInvVal_eq_table, conjInvVal_eq_table] at h
  revert i j h; decide

noncomputable def conjClassFinset (i : Fin 14) : Finset SU33 :=
  (Finset.univ : Finset SU33).image (fun g => g * reps i * g⁻¹)

lemma mem_conjClassFinset {i : Fin 14} {x : SU33} :
    x ∈ conjClassFinset i ↔ ∃ g : SU33, g * reps i * g⁻¹ = x := by
  simp [conjClassFinset]

lemma conjClassFinset_card_mul_cent (i : Fin 14) :
    (conjClassFinset i).card * Fintype.card (Subgroup.centralizer ({reps i} : Set SU33)) = 6048 := by
  let C := Subgroup.centralizer ({reps i} : Set SU33)
  have hbi : Function.Bijective (fun q : SU33 ⧸ C =>
      Quotient.liftOn' q (fun g => (⟨g * reps i * g⁻¹, mem_conjClassFinset.mpr ⟨g, rfl⟩⟩ : conjClassFinset i)) (by
        intro a b hab
        have hc : a⁻¹ * b ∈ C := (QuotientGroup.leftRel_apply).mp hab
        have hcomm : reps i * (a⁻¹ * b) = (a⁻¹ * b) * reps i := hc (reps i) (Set.mem_singleton _)
        apply Subtype.ext
        calc a * reps i * a⁻¹ = a * (a⁻¹ * b * reps i * (a⁻¹ * b)⁻¹) * a⁻¹ := by
              rw [← hcomm, mul_assoc (reps i), mul_inv_cancel, mul_one]
          _ = b * reps i * b⁻¹ := by group)) := by
    constructor
    · intro q1 q2 hq
      induction q1 using Quotient.inductionOn' with | _ a =>
      induction q2 using Quotient.inductionOn' with | _ b =>
      have hval : a * reps i * a⁻¹ = b * reps i * b⁻¹ := congr_arg Subtype.val hq
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      intro x hx; rw [Set.mem_singleton_iff.mp hx]
      calc reps i * (a⁻¹ * b) = a⁻¹ * (a * reps i * a⁻¹) * b := by group
        _ = a⁻¹ * (b * reps i * b⁻¹) * b := by rw [hval]
        _ = a⁻¹ * b * reps i := by group
    · rintro ⟨x, hx⟩
      obtain ⟨g, rfl⟩ := mem_conjClassFinset.mp hx
      exact ⟨QuotientGroup.mk g, rfl⟩
  have hcard : Fintype.card (SU33 ⧸ C) = (conjClassFinset i).card := by
    rw [Fintype.card_of_bijective hbi, Fintype.card_coe]
  rw [← hcard]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup C
  simp only [Nat.card_eq_fintype_card] at hlag
  rw [SU33_card] at hlag
  exact hlag.symm

lemma conjClassFinset_card_ge (i : Fin 14) : classSizes i ≤ (conjClassFinset i).card := by
  have hmul := conjClassFinset_card_mul_cent i
  have hle := reps_cent_le i
  have hprod : classSizes i * centSizes i = 6048 := by fin_cases i <;> decide
  have hpos : 0 < centSizes i := by fin_cases i <;> decide
  have h1 : classSizes i * centSizes i ≤ (conjClassFinset i).card * centSizes i := by
    calc classSizes i * centSizes i = 6048 := hprod
      _ = (conjClassFinset i).card * Fintype.card (Subgroup.centralizer ({reps i} : Set SU33)) := hmul.symm
      _ ≤ (conjClassFinset i).card * centSizes i := Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right h1 hpos

lemma conjClassFinset_disjoint : Set.PairwiseDisjoint (Set.univ : Set (Fin 14)) conjClassFinset := by
  intro i _ j _ hij
  change Disjoint (conjClassFinset i) (conjClassFinset j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  obtain ⟨g, rfl⟩ := mem_conjClassFinset.mp hxi
  obtain ⟨h, hh⟩ := mem_conjClassFinset.mp hxj
  have hinv : conjInv (reps i) = conjInv (reps j) := by
    rw [← conjInv_conj g, ← hh, conjInv_conj h]
  rw [conjInv_reps, conjInv_reps] at hinv
  exact hij (conjInvVal_injective hinv)

lemma conjClassFinset_card_eq (i : Fin 14) : (conjClassFinset i).card = classSizes i := by
  have hsum_eq : ∑ j : Fin 14, classSizes j = 6048 := by decide
  have hsum_le : ∑ j : Fin 14, (conjClassFinset j).card ≤ 6048 := by
    rw [← Finset.card_biUnion (fun a _ b _ hab => conjClassFinset_disjoint (Set.mem_univ a) (Set.mem_univ b) hab)]
    calc (Finset.univ.biUnion conjClassFinset).card ≤ (Finset.univ : Finset SU33).card := Finset.card_le_univ _
      _ = 6048 := SU33_card
  have hge_all : ∀ j : Fin 14, classSizes j ≤ (conjClassFinset j).card := conjClassFinset_card_ge
  by_contra hne
  have hlt : classSizes i < (conjClassFinset i).card := lt_of_le_of_ne (hge_all i) (Ne.symm hne)
  have hstrict : ∑ j : Fin 14, classSizes j < ∑ j : Fin 14, (conjClassFinset j).card :=
    Finset.sum_lt_sum (fun j _ => hge_all j) ⟨i, Finset.mem_univ i, hlt⟩
  omega

lemma conjClassFinset_biUnion_univ :
    (Finset.univ : Finset (Fin 14)).biUnion conjClassFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion (fun a _ b _ hab => conjClassFinset_disjoint (Set.mem_univ a) (Set.mem_univ b) hab)]
  simp only [conjClassFinset_card_eq, SU33_card]
  decide

lemma SU33_totient_sum : ∑ g : SU33, φ (orderOf g) = 23984 := by
  rw [← conjClassFinset_biUnion_univ,
    Finset.sum_biUnion (fun a _ b _ hab => conjClassFinset_disjoint (Set.mem_univ a) (Set.mem_univ b) hab)]
  have hconst : ∀ i : Fin 14, ∑ x ∈ conjClassFinset i, φ (orderOf x) = classSizes i * φ (classOrders i) := by
    intro i
    have h1 : ∀ x ∈ conjClassFinset i, φ (orderOf x) = φ (classOrders i) := by
      intro x hx
      obtain ⟨g, rfl⟩ := mem_conjClassFinset.mp hx
      rw [orderOf_conj_eq, reps_order]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, conjClassFinset_card_eq, smul_eq_mul]
  simp only [hconst]
  decide

/-! ### Part 5: Simplicity of SU(3, 3) -/

lemma subset_sum_6048_check :
    ∀ a < 4, ∀ b < 4, ∀ c < 3, ∀ d < 3, ∀ e < 2, ∀ f < 2, ∀ g < 2,
      let n := 1 + 63 * a + 504 * b + 864 * c + 756 * d + 56 * e + 672 * f + 378 * g
      (1 < n ∧ n < 6048 ∧ n ∣ 6048) → n = 3024 ∧ d = 0 := by
  have hfin : ∀ (a : Fin 4) (b : Fin 4) (c : Fin 3) (d : Fin 3) (e : Fin 2) (f : Fin 2) (g : Fin 2),
      let n := 1 + 63 * a.1 + 504 * b.1 + 864 * c.1 + 756 * d.1 + 56 * e.1 + 672 * f.1 + 378 * g.1
      (1 < n ∧ n < 6048 ∧ n ∣ 6048) → n = 3024 ∧ d.1 = 0 := by decide
  intro a ha b hb c hc d hd e he f hf g hg
  exact hfin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨e, he⟩ ⟨f, hf⟩ ⟨g, hg⟩

def witnessY_mat : Mat3 :=
  Matrix.of ![ ![⟨0, 0⟩, ⟨2, 2⟩, ⟨1, 1⟩], ![⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩], ![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩] ]

def witnessY : SU33 := ⟨witnessY_mat, by decide, by decide⟩

lemma ord_witnessY : orderOf witnessY = 7 :=
  orderOf_eq_of_pow witnessY 7 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)

lemma ord_g3_mul_witnessY : orderOf (g3 * witnessY) = 8 :=
  orderOf_eq_of_pow (g3 * witnessY) 8 (by decide) (by decide) (fun m hm h0 hd => by interval_cases m <;> simp_all <;> decide)

lemma SU33_isSimple : IsSimpleGroup SU33 := by
  classical
  haveI : Nontrivial SU33 := ⟨⟨g0, g1, by decide⟩⟩
  refine ⟨fun N hN => ?_⟩
  by_contra hneither
  push_neg at hneither
  obtain ⟨hbot, htop⟩ := hneither
  -- N is a union of conjugacy classes
  let S : Finset (Fin 14) := Finset.univ.filter (fun i => reps i ∈ N)
  have h0S : (0 : Fin 14) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (1 : SU33) ∈ N; exact N.one_mem⟩
  have hN_eq : (Finset.univ.filter (fun x : SU33 => x ∈ N)) = S.biUnion conjClassFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
    constructor
    · intro hxN
      have hxU : x ∈ (Finset.univ : Finset (Fin 14)).biUnion conjClassFinset := by
        rw [conjClassFinset_biUnion_univ]; exact Finset.mem_univ x
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxU
      obtain ⟨g, rfl⟩ := mem_conjClassFinset.mp hxi
      refine ⟨i, ?_, mem_conjClassFinset.mpr ⟨g, rfl⟩⟩
      have := hN.conj_mem _ hxN g⁻¹
      simpa [mul_assoc] using this
    · rintro ⟨i, hiN, hxi⟩
      obtain ⟨g, rfl⟩ := mem_conjClassFinset.mp hxi
      exact hN.conj_mem _ hiN g
  have hN_card : Fintype.card N = ∑ i ∈ S, classSizes i := by
    have h1 : Fintype.card N = (Finset.univ.filter (fun x : SU33 => x ∈ N)).card := by
      rw [Fintype.card_subtype]
    rw [h1, hN_eq, Finset.card_biUnion (fun a _ b _ hab => conjClassFinset_disjoint (Set.mem_univ a) (Set.mem_univ b) hab)]
    simp only [conjClassFinset_card_eq]
  have h1lt : 1 < Fintype.card N := by
    by_contra hle
    have h1 : Fintype.card N = 1 := le_antisymm (not_lt.mp hle) Fintype.card_pos
    apply hbot
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have := Fintype.card_le_one_iff.mp (le_of_eq h1) ⟨x, hx⟩ ⟨1, N.one_mem⟩
    exact congr_arg Subtype.val this
  have hlt6048 : Fintype.card N < 6048 := by
    have hle : Fintype.card N ≤ 6048 := by rw [← SU33_card]; exact Fintype.card_subtype_le _
    refine lt_of_le_of_ne hle fun heq => htop ?_
    rw [eq_top_iff]
    intro x _
    have hcard : (Finset.univ.filter (fun y : SU33 => y ∈ N)).card = Fintype.card SU33 := by
      rw [← Fintype.card_subtype, heq, SU33_card]
    have huniv := Finset.eq_univ_of_card _ hcard
    have hx := huniv ▸ Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  have hdvd : Fintype.card N ∣ 6048 := by
    rw [← SU33_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card N
  -- Express ∑ i ∈ S, classSizes i as 1 + 63*a + 504*b + 864*c + 756*d + 56*e + 672*f + 378*g
  let ind (i : Fin 14) : ℕ := if i ∈ S then 1 else 0
  have hsum_form : ∑ i ∈ S, classSizes i =
      1 + 63 * (ind 1 + ind 5 + ind 6) + 504 * (ind 7 + ind 12 + ind 13) +
      864 * (ind 8 + ind 9) + 756 * (ind 10 + ind 11) +
      56 * ind 3 + 672 * ind 2 + 378 * ind 4 := by
    have h1 : ∑ i ∈ S, classSizes i = ∑ i : Fin 14, classSizes i * ind i := by
      simp only [ind, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, classSizes, Matrix.cons_val_zero, Matrix.cons_val_succ]
    change 1 * ind 0 + (63 * ind 1 + (672 * ind 2 + (56 * ind 3 + (378 * ind 4 +
      (63 * ind 5 + (63 * ind 6 + (504 * ind 7 + (864 * ind 8 + (864 * ind 9 +
      (756 * ind 10 + (756 * ind 11 + (504 * ind 12 + (504 * ind 13 + 0))))))))))))) = _
    rw [show ind 0 = 1 from if_pos h0S]
    ring
  have hchk := subset_sum_6048_check
    (ind 1 + ind 5 + ind 6) (by simp only [ind]; split_ifs <;> omega)
    (ind 7 + ind 12 + ind 13) (by simp only [ind]; split_ifs <;> omega)
    (ind 8 + ind 9) (by simp only [ind]; split_ifs <;> omega)
    (ind 10 + ind 11) (by simp only [ind]; split_ifs <;> omega)
    (ind 3) (by simp only [ind]; split_ifs <;> omega)
    (ind 2) (by simp only [ind]; split_ifs <;> omega)
    (ind 4) (by simp only [ind]; split_ifs <;> omega)
    (by rw [← hsum_form, ← hN_card]; exact ⟨h1lt, hlt6048, hdvd⟩)
  obtain ⟨hcard3024, hd0⟩ := hchk
  have hN3024 : Fintype.card N = 3024 := by rw [hN_card, hsum_form]; exact hcard3024
  -- Index of N is 2, so every odd-order element lies in N
  have hindex2 : Fintype.card (SU33 ⧸ N) = 2 := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    simp only [Nat.card_eq_fintype_card] at hlag
    rw [SU33_card, hN3024] at hlag; omega
  have hodd_mem : ∀ x : SU33, Odd (orderOf x) → x ∈ N := by
    intro x hodd
    have hq2 : (QuotientGroup.mk (s := N) x) ^ 2 = 1 := by
      rw [← hindex2]; exact pow_card_eq_one
    have hqord : (QuotientGroup.mk (s := N) x) ^ (orderOf x) = 1 := by
      rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one, QuotientGroup.mk_one]
    have hdvd2 : orderOf (QuotientGroup.mk (s := N) x) ∣ 2 := orderOf_dvd_of_pow_eq_one hq2
    have hdvdox : orderOf (QuotientGroup.mk (s := N) x) ∣ orderOf x := orderOf_dvd_of_pow_eq_one hqord
    have hcop : Nat.Coprime 2 (orderOf x) := Nat.coprime_two_left.mpr hodd
    have h1 : orderOf (QuotientGroup.mk (s := N) x) = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd2 hdvdox
    have hmk1 : QuotientGroup.mk (s := N) x = 1 := orderOf_eq_one_iff.mp h1
    exact (QuotientGroup.eq_one_iff x).mp hmk1
  have hg3N : g3 ∈ N := hodd_mem g3 (by rw [ord_g3]; exact ⟨1, rfl⟩)
  have hyN : witnessY ∈ N := hodd_mem witnessY (by rw [ord_witnessY]; exact ⟨3, rfl⟩)
  have hxyN : g3 * witnessY ∈ N := N.mul_mem hg3N hyN
  -- g3 * witnessY has order 8, so its conjugacy class is 10 or 11, hence ind 10 + ind 11 >= 1, contradicting hd0!
  have hxyU : g3 * witnessY ∈ S.biUnion conjClassFinset := by
    rw [← hN_eq]; simp [hxyN]
  obtain ⟨i, hiS, hxyi⟩ := Finset.mem_biUnion.mp hxyU
  obtain ⟨g, hg⟩ := mem_conjClassFinset.mp hxyi
  have hiord : classOrders i = 8 := by
    rw [← reps_order i, ← orderOf_conj_eq (reps i) g, hg, ord_g3_mul_witnessY]
  have hi1011 : i = 10 ∨ i = 11 := by fin_cases i <;> simp [classOrders] at hiord ⊢
  rcases hi1011 with rfl | rfl <;> simp [ind, hiS] at hd0

/-! ### Part 6: Non-simple group H = C6 × S4 × AGL(1, 7) of order 6048 and totient sum 23984 -/

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

structure AGL1_7 where
  a : ZMod 7
  b : ZMod 7
  ha : a ≠ 0
  deriving DecidableEq

namespace AGL1_7

@[ext]
lemma ext {x y : AGL1_7} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

def equivSub : AGL1_7 ≃ { p : ZMod 7 × ZMod 7 // p.1 ≠ 0 } where
  toFun x := ⟨(x.a, x.b), x.ha⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance : Fintype AGL1_7 := Fintype.ofEquiv _ equivSub.symm

private lemma zmod7_mul_ne_zero : ∀ a b : ZMod 7, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
private lemma zmod7_inv_ne_zero : ∀ a : ZMod 7, a ≠ 0 → a ^ 5 ≠ 0 := by decide
private lemma zmod7_inv_mul_cancel : ∀ a : ZMod 7, a ≠ 0 → a ^ 5 * a = 1 := by decide

instance : Group AGL1_7 where
  one := ⟨1, 0, by decide⟩
  mul x y := ⟨x.a * y.a, x.a * y.b + x.b, zmod7_mul_ne_zero x.a y.a x.ha y.ha⟩
  inv x := ⟨x.a ^ 5, -(x.a ^ 5 * x.b), zmod7_inv_ne_zero x.a x.ha⟩
  mul_assoc x y z := by
    ext
    · exact mul_assoc x.a y.a z.a
    · change (x.a * y.a) * z.b + (x.a * y.b + x.b) = x.a * (y.a * z.b + y.b) + x.b; ring
  one_mul x := by
    ext
    · exact one_mul x.a
    · change (1 : ZMod 7) * x.b + 0 = x.b; ring
  mul_one x := by
    ext
    · exact mul_one x.a
    · change x.a * (0 : ZMod 7) + x.b = x.b; ring
  inv_mul_cancel x := by
    ext
    · exact zmod7_inv_mul_cancel x.a x.ha
    · change x.a ^ 5 * x.b + -(x.a ^ 5 * x.b) = 0; ring

lemma card_AGL1_7 : Fintype.card AGL1_7 = 42 := by
  have he : AGL1_7 ≃ { a : ZMod 7 // a ≠ 0 } × ZMod 7 :=
    { toFun := fun x => (⟨x.a, x.ha⟩, x.b)
      invFun := fun p => ⟨p.1.1, p.2, p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr he, Fintype.card_prod, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ZMod.card]

def ordAGL (x : AGL1_7) : ℕ :=
  if x = 1 then 1
  else if x ^ 2 = 1 then 2
  else if x ^ 3 = 1 then 3
  else if x ^ 6 = 1 then 6
  else 7

def aglList : List AGL1_7 :=
  ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] : List { a : ZMod 7 // a ≠ 0 }).flatMap
    fun a => ([0, 1, 2, 3, 4, 5, 6] : List (ZMod 7)).map fun b => ⟨a.1, b, a.2⟩

lemma aglList_nodup : aglList.Nodup := by decide
lemma aglList_length : aglList.length = 42 := by rfl

lemma aglList_toFinset_eq_univ : aglList.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup aglList_nodup, aglList_length, card_AGL1_7]

lemma mem_aglList (x : AGL1_7) : x ∈ aglList := by
  have : x ∈ aglList.toFinset := by rw [aglList_toFinset_eq_univ]; exact Finset.mem_univ x
  exact List.mem_toFinset.mp this

lemma orderOf_eq_ordAGL (x : AGL1_7) : orderOf x = ordAGL x := by
  have hne : ∀ y ∈ aglList, (y ≠ 1 ∧ y ^ 2 ≠ 1 ∧ y ^ 3 ≠ 1 ∧ y ^ 6 ≠ 1) →
      y ^ 7 = 1 ∧ y ^ 4 ≠ 1 ∧ y ^ 5 ≠ 1 := by decide
  unfold ordAGL
  split_ifs with h1 h2 h3 h6
  · rw [h1, orderOf_one]
  · rw [orderOf_eq_iff (by decide)]; exact ⟨h2, fun m hm hm0 => by interval_cases m; simpa using h1⟩
  · rw [orderOf_eq_iff (by decide)]; exact ⟨h3, fun m hm hm0 => by interval_cases m <;> simpa using ‹_›⟩
  · rw [orderOf_eq_iff (by decide)]
    refine ⟨h6, fun m hm hm0 => ?_⟩
    intro hm1
    have hdvd : orderOf x ∣ Nat.gcd m 6 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm1) (orderOf_dvd_of_pow_eq_one h6)
    have hg : Nat.gcd m 6 = 1 ∨ Nat.gcd m 6 = 2 ∨ Nat.gcd m 6 = 3 := by interval_cases m <;> decide
    rcases hg with hg | hg | hg <;> rw [hg] at hdvd
    · exact h1 (by simpa using orderOf_dvd_iff_pow_eq_one.mp hdvd)
    · exact h2 (orderOf_dvd_iff_pow_eq_one.mp hdvd)
    · exact h3 (orderOf_dvd_iff_pow_eq_one.mp hdvd)
  · obtain ⟨hp7, hp4, hp5⟩ := hne x (mem_aglList x) ⟨h1, h2, h3, h6⟩
    rw [orderOf_eq_iff (by decide)]
    exact ⟨hp7, fun m hm hm0 => by interval_cases m <;> simpa using ‹_›⟩

end AGL1_7

def ordC6 (x : Multiplicative (ZMod 6)) : ℕ :=
  if x = 1 then 1 else if x ^ 2 = 1 then 2 else if x ^ 3 = 1 then 3 else 6

lemma orderOf_eq_ordC6 (x : Multiplicative (ZMod 6)) : orderOf x = ordC6 x := by
  have h6 : ∀ y : Multiplicative (ZMod 6), y ^ 6 = 1 := by decide
  unfold ordC6
  split_ifs with h1 h2 h3
  · rw [h1, orderOf_one]
  · rw [orderOf_eq_iff (by decide)]; exact ⟨h2, fun m hm hm0 => by interval_cases m; simpa using h1⟩
  · rw [orderOf_eq_iff (by decide)]; exact ⟨h3, fun m hm hm0 => by interval_cases m <;> simpa using ‹_›⟩
  · rw [orderOf_eq_iff (by decide)]
    refine ⟨h6 x, fun m hm hm0 => ?_⟩
    intro hm1
    have hdvd : orderOf x ∣ Nat.gcd m 6 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm1) (orderOf_dvd_of_pow_eq_one (h6 x))
    have hg : Nat.gcd m 6 = 1 ∨ Nat.gcd m 6 = 2 ∨ Nat.gcd m 6 = 3 := by interval_cases m <;> decide
    rcases hg with hg | hg | hg <;> rw [hg] at hdvd
    · exact h1 (by simpa using orderOf_dvd_iff_pow_eq_one.mp hdvd)
    · exact h2 (orderOf_dvd_iff_pow_eq_one.mp hdvd)
    · exact h3 (orderOf_dvd_iff_pow_eq_one.mp hdvd)

def s4List : List (Equiv.Perm (Fin 4)) :=
  [ ⟨![0,1,2,3], ![0,1,2,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![0,1,3,2], ![0,1,3,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![0,2,1,3], ![0,2,1,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![0,2,3,1], ![0,3,1,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![0,3,1,2], ![0,2,3,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![0,3,2,1], ![0,3,2,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![1,0,2,3], ![1,0,2,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![1,0,3,2], ![1,0,3,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![1,2,0,3], ![2,0,1,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![1,2,3,0], ![3,0,1,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![1,3,0,2], ![2,0,3,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![1,3,2,0], ![3,0,2,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![2,0,1,3], ![1,2,0,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![2,0,3,1], ![1,3,0,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![2,1,0,3], ![2,1,0,3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![2,1,3,0], ![3,1,0,2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![2,3,0,1], ![2,3,0,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![2,3,1,0], ![3,2,0,1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![3,0,1,2], ![1,2,3,0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![3,0,2,1], ![1,3,2,0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![3,1,0,2], ![2,1,3,0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![3,1,2,0], ![3,1,2,0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![3,2,0,1], ![2,3,1,0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![3,2,1,0], ![3,2,1,0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩ ]

lemma s4List_nodup : s4List.Nodup := by decide
lemma s4List_length : s4List.length = 24 := by rfl

lemma s4List_toFinset_eq_univ : s4List.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup s4List_nodup, s4List_length, Fintype.card_perm, Fintype.card_fin]
  rfl

lemma mem_s4List (x : Equiv.Perm (Fin 4)) : x ∈ s4List := by
  have : x ∈ s4List.toFinset := by rw [s4List_toFinset_eq_univ]; exact Finset.mem_univ x
  exact List.mem_toFinset.mp this

def ordS4 (x : Equiv.Perm (Fin 4)) : ℕ :=
  if x = 1 then 1 else if x ^ 2 = 1 then 2 else if x ^ 3 = 1 then 3 else 4

lemma orderOf_eq_ordS4 (x : Equiv.Perm (Fin 4)) : orderOf x = ordS4 x := by
  have h4 : ∀ y ∈ s4List, (y ≠ 1 ∧ y ^ 2 ≠ 1 ∧ y ^ 3 ≠ 1) → y ^ 4 = 1 := by decide
  unfold ordS4
  split_ifs with h1 h2 h3
  · rw [h1, orderOf_one]
  · rw [orderOf_eq_iff (by decide)]; exact ⟨h2, fun m hm hm0 => by interval_cases m; simpa using h1⟩
  · rw [orderOf_eq_iff (by decide)]; exact ⟨h3, fun m hm hm0 => by interval_cases m <;> simpa using ‹_›⟩
  · rw [orderOf_eq_iff (by decide)]
    exact ⟨h4 x (mem_s4List x) ⟨h1, h2, h3⟩, fun m hm hm0 => by interval_cases m <;> simpa using ‹_›⟩

abbrev HGroup := Multiplicative (ZMod 6) × Equiv.Perm (Fin 4) × AGL1_7

lemma HGroup_card : Fintype.card HGroup = 6048 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card,
    Fintype.card_perm, Fintype.card_fin, AGL1_7.card_AGL1_7]
  decide

lemma HGroup_not_simple : ¬ IsSimpleGroup HGroup := by
  intro hS
  let N : Subgroup HGroup := (MonoidHom.fst (Multiplicative (ZMod 6)) (Equiv.Perm (Fin 4) × AGL1_7)).ker
  haveI : N.Normal := MonoidHom.normal_ker _
  rcases hS.eq_bot_or_eq_top_of_normal N with hbot | htop
  · have hmem : ((1 : Multiplicative (ZMod 6)), (1 : Equiv.Perm (Fin 4)), (⟨1, 1, by decide⟩ : AGL1_7)) ∈ N := rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    have h2 : (⟨1, 1, by decide⟩ : AGL1_7) = 1 := congr_arg (fun p : HGroup => p.2.2) hmem
    have h3 : (1 : ZMod 7) = 0 := congr_arg AGL1_7.b h2
    exact (by decide : (1 : ZMod 7) ≠ 0) h3
  · have hmem : (Multiplicative.ofAdd (1 : ZMod 6), (1 : Equiv.Perm (Fin 4)), (1 : AGL1_7)) ∈ N := by
      rw [htop]; trivial
    have h1 : Multiplicative.ofAdd (1 : ZMod 6) = 1 := hmem
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 6) ≠ 1) h1

lemma sum_C6 (f : ℕ → ℕ) :
    ∑ a : Multiplicative (ZMod 6), f (orderOf a) = 1 * f 1 + 1 * f 2 + 2 * f 3 + 2 * f 6 := by
  let c6List : List (Multiplicative (ZMod 6)) :=
    [Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
     Multiplicative.ofAdd 3, Multiplicative.ofAdd 4, Multiplicative.ofAdd 5]
  have hnd : c6List.Nodup := by decide
  have huniv : c6List.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnd, Fintype.card_multiplicative, ZMod.card]; rfl
  rw [← huniv, List.sum_toFinset _ hnd]
  simp only [orderOf_eq_ordC6]
  have hmap : c6List.map ordC6 = [1, 6, 3, 2, 3, 6] := by decide
  have hsum : (c6List.map (fun a => f (ordC6 a))).sum = ((c6List.map ordC6).map f).sum := by
    rw [List.map_map]; rfl
  rw [hsum, hmap]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma sum_S4 (f : ℕ → ℕ) :
    ∑ b : Equiv.Perm (Fin 4), f (orderOf b) = 1 * f 1 + 9 * f 2 + 8 * f 3 + 6 * f 4 := by
  rw [← s4List_toFinset_eq_univ, List.sum_toFinset _ s4List_nodup]
  simp only [orderOf_eq_ordS4]
  have hmap : (s4List.map (fun b => ordS4 b)) = [1, 2, 2, 3, 3, 2, 2, 2, 3, 4, 4, 3, 3, 4, 2, 3, 2, 4, 4, 3, 3, 2, 4, 2] := by decide
  have hsum : (s4List.map (fun b => f (ordS4 b))).sum = ((s4List.map ordS4).map f).sum := by
    rw [List.map_map]; rfl
  rw [hsum, hmap]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

lemma sum_AGL1_7 (f : ℕ → ℕ) :
    ∑ c : AGL1_7, f (orderOf c) = 1 * f 1 + 7 * f 2 + 14 * f 3 + 14 * f 6 + 6 * f 7 := by
  rw [← AGL1_7.aglList_toFinset_eq_univ, List.sum_toFinset _ AGL1_7.aglList_nodup]
  simp only [AGL1_7.orderOf_eq_ordAGL]
  have hmap : (AGL1_7.aglList.map AGL1_7.ordAGL) =
      [1, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6,
       3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 2, 2, 2, 2, 2, 2, 2] := by decide
  have hsum : (AGL1_7.aglList.map (fun c => f (AGL1_7.ordAGL c))).sum =
      ((AGL1_7.aglList.map AGL1_7.ordAGL).map f).sum := by rw [List.map_map]; rfl
  rw [hsum, hmap]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

lemma HGroup_totient_sum : ∑ h : HGroup, φ (orderOf h) = 23984 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Prod.orderOf_mk]
  have hstep : ∀ a : Multiplicative (ZMod 6),
      ∑ b : Equiv.Perm (Fin 4), ∑ c : AGL1_7, φ (Nat.lcm (orderOf a) (Nat.lcm (orderOf b) (orderOf c))) =
      (let oa := orderOf a
       let g (ob : ℕ) := 1 * φ (Nat.lcm oa (Nat.lcm ob 1)) + 7 * φ (Nat.lcm oa (Nat.lcm ob 2)) +
         14 * φ (Nat.lcm oa (Nat.lcm ob 3)) + 14 * φ (Nat.lcm oa (Nat.lcm ob 6)) +
         6 * φ (Nat.lcm oa (Nat.lcm ob 7))
       1 * g 1 + 9 * g 2 + 8 * g 3 + 6 * g 4) := by
    intro a
    have hinner : ∀ b : Equiv.Perm (Fin 4),
        ∑ c : AGL1_7, φ (Nat.lcm (orderOf a) (Nat.lcm (orderOf b) (orderOf c))) =
        (1 * φ (Nat.lcm (orderOf a) (Nat.lcm (orderOf b) 1)) +
         7 * φ (Nat.lcm (orderOf a) (Nat.lcm (orderOf b) 2)) +
         14 * φ (Nat.lcm (orderOf a) (Nat.lcm (orderOf b) 3)) +
         14 * φ (Nat.lcm (orderOf a) (Nat.lcm (orderOf b) 6)) +
         6 * φ (Nat.lcm (orderOf a) (Nat.lcm (orderOf b) 7))) :=
      fun b => sum_AGL1_7 (fun oc => φ (Nat.lcm (orderOf a) (Nat.lcm (orderOf b) oc)))
    simp only [hinner]
    exact sum_S4 (fun ob =>
      1 * φ (Nat.lcm (orderOf a) (Nat.lcm ob 1)) +
      7 * φ (Nat.lcm (orderOf a) (Nat.lcm ob 2)) +
      14 * φ (Nat.lcm (orderOf a) (Nat.lcm ob 3)) +
      14 * φ (Nat.lcm (orderOf a) (Nat.lcm ob 6)) +
      6 * φ (Nat.lcm (orderOf a) (Nat.lcm ob 7)))
  simp only [hstep]
  rw [sum_C6 (fun oa =>
    let g (ob : ℕ) := 1 * φ (Nat.lcm oa (Nat.lcm ob 1)) + 7 * φ (Nat.lcm oa (Nat.lcm ob 2)) +
      14 * φ (Nat.lcm oa (Nat.lcm ob 3)) + 14 * φ (Nat.lcm oa (Nat.lcm ob 6)) +
      6 * φ (Nat.lcm oa (Nat.lcm ob 7))
    1 * g 1 + 9 * g 2 + 8 * g 3 + 6 * g 4)]
  decide

end Counterexample

theorem kourovka_19_25 :
    ¬ ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H],
       Fintype.card G = Fintype.card H →
       ∑ g : G, φ (orderOf g) = ∑ h : H, φ (orderOf h) →
       IsSimpleGroup G → IsSimpleGroup H := by
  intro h
  exact HGroup_not_simple (h SU33 HGroup (SU33_card.trans HGroup_card.symm)
    (SU33_totient_sum.trans HGroup_totient_sum.symm) SU33_isSimple)

end Kourovka.«19.25»
