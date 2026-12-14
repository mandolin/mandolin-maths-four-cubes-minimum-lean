module

public import FourCubes.CommonFactor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

/-!
# The Eisenstein norm and congruence direction

The kernel of evaluation at a root of X² + X + 1 modulo d has an element
of least positive norm. Euclidean division shows that this element
generates the kernel. The determinant of two particular multiples gives
the exact norm d without a separate finite-index computation.
-/

namespace FourCubes
namespace Eisenstein

def intNorm (x : Eisenstein ℤ) : ℤ := x.re ^ 2 - x.re*x.im + x.im ^ 2

theorem intNorm_mul (x y : Eisenstein ℤ) : intNorm (x*y) = intNorm x * intNorm y := by
  simp only [intNorm, mul_re, mul_im]
  ring

theorem intNorm_conj (x : Eisenstein ℤ) : intNorm (conj x) = intNorm x := by
  unfold intNorm conj
  ring

theorem intNorm_nonneg (x : Eisenstein ℤ) : 0 ≤ intNorm x := by
  unfold intNorm
  nlinarith [sq_nonneg (2*x.re-x.im), sq_nonneg x.im]


/-- Every unit in the integral Eisenstein basis has one of these six
coefficient pairs. The multiplicative positive norm bounds both entries. -/
theorem isUnit_coefficients {x : Eisenstein ℤ} (hx : IsUnit x) :
    (x.re, x.im) ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)] :
      List (ℤ × ℤ)) := by
  obtain ⟨u, rfl⟩ := hx
  have hn : intNorm (u : Eisenstein ℤ) * intNorm (↑u⁻¹ : Eisenstein ℤ) = 1 := by
    rw [← intNorm_mul, Units.mul_inv]
    rfl
  have hu : IsUnit (intNorm (u : Eisenstein ℤ)) :=
    isUnit_iff_dvd_one.mpr ⟨_, hn.symm⟩
  have habs := Int.isUnit_iff_natAbs_eq.mp hu
  have hn1 : intNorm (u : Eisenstein ℤ) = 1 := by
    have hnon := intNorm_nonneg (u : Eisenstein ℤ)
    omega
  generalize ha : (u : Eisenstein ℤ).re = a at *
  generalize hb : (u : Eisenstein ℤ).im = b at *
  simp only [intNorm, ha, hb] at hn1
  have bound (r s : ℤ) (h : r^2-r*s+s^2 = 1) : -1 ≤ r ∧ r ≤ 1 := by
    have hs : 3*r^2 ≤ 4 := by nlinarith [sq_nonneg (r-2*s)]
    constructor
    · by_contra hn
      have hp : 0 ≤ (r+2)*(r-2) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith
    · by_contra hn
      have hp : 0 ≤ (r+2)*(r-2) := mul_nonneg (by omega) (by omega)
      nlinarith
  obtain ⟨alo, ahi⟩ := bound a b hn1
  obtain ⟨blo, bhi⟩ := bound b a (by linear_combination hn1)
  interval_cases a <;> interval_cases b <;> (try norm_num at hn1) <;> decide

private theorem intNorm_zero {x : Eisenstein ℤ} (h : intNorm x = 0) :
    x = scalar 0 := by
  have h₁ : x.im ^ 2 = 0 := by
    unfold intNorm at h
    nlinarith [sq_nonneg (2*x.re-x.im), sq_nonneg x.im]
  have hi : x.im = 0 := (mul_eq_zero.mp (by simpa [pow_two] using h₁)).elim id id
  have h₂ : x.re ^ 2 = 0 := by simpa [intNorm, hi] using h
  exact Eisenstein.ext ((mul_eq_zero.mp (by simpa [pow_two] using h₂)).elim id id) hi

private def nearest (u n : ℤ) : ℤ := (2*u+n) / (2*n)

private theorem nearest_bounds (u : ℤ) {n : ℤ} (hn : 0 < n) :
    -n ≤ 2*(u-n * nearest u n) ∧ 2*(u-n * nearest u n) ≤ n := by
  have hn2 : 0 < 2*n := by omega
  have heq : (2*u+n) % (2*n) = 2*(u-n * nearest u n)+n := by
    unfold nearest
    linear_combination Int.emod_add_mul_ediv (2*u+n) (2*n)
  have hlo := Int.emod_nonneg (2*u+n) (ne_of_gt hn2)
  have hhi := Int.emod_lt_of_pos (2*u+n) hn2
  rw [heq] at hlo hhi
  omega

private theorem interval_square_bound {n a : ℤ} (ha : -n ≤ a ∧ a ≤ n) :
    a ^ 2 ≤ n ^ 2 := by
  have lo : 0 ≤ n+a := by omega
  have hi : 0 ≤ n-a := by omega
  nlinarith [mul_nonneg hi lo]

/-- Euclidean division in the integral basis. Both rational coefficients of the
quotient are rounded to nearest integers using the same positive denominator. -/
private theorem exists_small_remainder (x g : Eisenstein ℤ) (hg : 0 < intNorm g) :
    ∃ u : Eisenstein ℤ, intNorm (x-g*u) < intNorm g := by
  let n := intNorm g
  let v := x * conj g
  let u : Eisenstein ℤ := ⟨nearest v.re n, nearest v.im n⟩
  let r : Eisenstein ℤ := ⟨v.re-n*u.re, v.im-n*u.im⟩
  have hnorm : intNorm (x-g*u)*n = intNorm r := by
    calc
      _ = intNorm ((x-g*u)*conj g) := by
        rw [intNorm_mul, intNorm_conj]
      _ = _ := by
        congr 1
        ext <;> simp only [r, v, n, intNorm, mul_re, mul_im, sub_re, sub_im, conj] <;> ring
  have ha : -(n) ≤ 2*r.re ∧ 2*r.re ≤ n := nearest_bounds v.re hg
  have hb : -(n) ≤ 2*r.im ∧ 2*r.im ≤ n := nearest_bounds v.im hg
  have hsa := interval_square_bound ha
  have hsb := interval_square_bound hb
  have hbnd : 4 * intNorm r ≤ 3*n^2 := by
    unfold intNorm
    nlinarith [sq_nonneg (2*r.re + 2*r.im)]
  refine ⟨u, ?_⟩
  by_contra! hc
  have hmul := mul_le_mul_of_nonneg_right hc (le_of_lt hg)
  change n * n ≤ intNorm (x-g*u) * n at hmul
  rw [hnorm] at hmul
  nlinarith [sq_pos_of_pos (show 0 < n from hg)]


/-- Mathlib's ring model of the same integral Eisenstein coefficients. -/
abbrev IntegerRing := QuadraticAlgebra ℤ (-1) (-1)

def integerRingCoeffs : IntegerRing ≃ Eisenstein ℤ where
  toFun x := ⟨x.re, x.im⟩
  invFun x := ⟨x.re, x.im⟩
  left_inv := by intro ⟨_, _⟩; rfl
  right_inv := by intro ⟨_, _⟩; rfl

private theorem integerRingCoeffs_mul (x y : IntegerRing) :
    integerRingCoeffs (x*y) = integerRingCoeffs x * integerRingCoeffs y := by
  ext <;> simp [integerRingCoeffs, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

private theorem integerRingCoeffs_sub (x y : IntegerRing) :
    integerRingCoeffs (x-y) = integerRingCoeffs x - integerRingCoeffs y := rfl

def integerRingNorm (x : IntegerRing) : ℤ := intNorm (integerRingCoeffs x)

theorem integerRingNorm_mul (x y : IntegerRing) :
    integerRingNorm (x*y) = integerRingNorm x * integerRingNorm y := by
  simp only [integerRingNorm, integerRingCoeffs_mul, intNorm_mul]

theorem integerRingNorm_nonneg (x : IntegerRing) : 0 ≤ integerRingNorm x :=
  intNorm_nonneg _

theorem integerRingNorm_pos {x : IntegerRing} (hx : x ≠ 0) : 0 < integerRingNorm x := by
  have hn : integerRingNorm x ≠ 0 := by
    intro h
    apply hx
    exact integerRingCoeffs.injective (intNorm_zero h)
  exact lt_of_le_of_ne (integerRingNorm_nonneg x) (Ne.symm hn)

/-- Reuse the already verified nearest-coordinate division in the ring
model that supports ideals, primality, and polynomial gcds. -/
theorem integerRing_small_remainder (x : IntegerRing) {g : IntegerRing} (hg : g ≠ 0) :
    ∃ u : IntegerRing, integerRingNorm (x-g*u) < integerRingNorm g := by
  obtain ⟨u, hu⟩ := exists_small_remainder (integerRingCoeffs x) (integerRingCoeffs g) (integerRingNorm_pos hg)
  refine ⟨integerRingCoeffs.symm u, ?_⟩
  simpa only [integerRingNorm, integerRingCoeffs_sub, integerRingCoeffs_mul,
    Equiv.apply_symm_apply] using hu

noncomputable def integerRingQuotient (x g : IntegerRing) : IntegerRing :=
  if h : g = 0 then 0 else Classical.choose (integerRing_small_remainder x h)

/-- The concrete integer ring is Euclidean, by the norm division above. -/
noncomputable instance integerRingEuclidean : EuclideanDomain IntegerRing where
  quotient := integerRingQuotient
  quotient_zero x := by simp [integerRingQuotient]
  remainder x g := x - g * integerRingQuotient x g
  quotient_mul_add_remainder_eq x g := by ring
  r := fun x y => (integerRingNorm x).toNat < (integerRingNorm y).toNat
  r_wellFounded := (measure fun x => (integerRingNorm x).toNat).wf
  remainder_lt x g hg := by
    dsimp only [integerRingQuotient]
    rw [dif_neg hg]
    have h := Classical.choose_spec (integerRing_small_remainder x hg)
    have hr := integerRingNorm_nonneg (x - g * Classical.choose (integerRing_small_remainder x hg))
    have hg' := integerRingNorm_nonneg g
    omega
  mul_left_not_lt a b hb := by
    have ha := integerRingNorm_nonneg a
    have hb' := integerRingNorm_pos hb
    have hm : integerRingNorm a ≤ integerRingNorm (a*b) := by
      rw [integerRingNorm_mul]
      nlinarith
    have hn := integerRingNorm_nonneg (a*b)
    omega


theorem integerRingNorm_eq_norm (x : IntegerRing) : integerRingNorm x = x.norm := by
  change x.re^2 - x.re*x.im + x.im^2 = x.norm
  rw [QuadraticAlgebra.norm_def]
  ring

theorem integerRing_lambda_prime : Prime (1 - (QuadraticAlgebra.omega : IntegerRing)) := by
  let lam : IntegerRing := 1 - QuadraticAlgebra.omega
  have hl : integerRingNorm lam = 3 := by decide
  change Prime lam
  apply (UniqueFactorizationMonoid.irreducible_iff_prime (α := IntegerRing)).mp
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hn : integerRingNorm lam * integerRingNorm (↑u⁻¹ : IntegerRing) = 1 := by
      rw [← integerRingNorm_mul, ← hu, Units.mul_inv]
      rfl
    rw [hl] at hn
    omega
  · intro a b hab
    have he : integerRingNorm a * integerRingNorm b = 3 := by
      rw [← integerRingNorm_mul, ← hab, hl]
    have ha := integerRingNorm_nonneg a
    have hb := integerRingNorm_nonneg b
    have hd : (integerRingNorm a).natAbs ∣ 3 := by
      simpa using
        (Int.natAbs_dvd_natAbs.mpr (show integerRingNorm a ∣ (3 : ℤ) from ⟨_, he.symm⟩))
    have unitOfNorm (x : IntegerRing) (h : integerRingNorm x = 1) : IsUnit x :=
      Unitary.isUnit_coe (U := ⟨x, QuadraticAlgebra.mem_unitary (by rwa [← integerRingNorm_eq_norm])⟩)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
    · exact Or.inl (unitOfNorm a (by omega))
    · have ha3 : integerRingNorm a = 3 := by omega
      rw [ha3] at he
      exact Or.inr (unitOfNorm b (by omega))


theorem integerRing_unit_coefficients {x : IntegerRing} (hx : IsUnit x) :
    (x.re, x.im) ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)] :
      List (ℤ × ℤ)) := by
  let f : IntegerRing →* Eisenstein ℤ :=
    { toFun := integerRingCoeffs
      map_one' := rfl
      map_mul' := integerRingCoeffs_mul }
  exact isUnit_coefficients (hx.map f)

private def inKernel (d z : ℤ) (x : Eisenstein ℤ) : Prop :=
  d ∣ x.re + z*x.im

private theorem inKernel_sub {d z : ℤ} {x y : Eisenstein ℤ}
    (hx : inKernel d z x) (hy : inKernel d z y) : inKernel d z (x-y) := by
  unfold inKernel at *
  have he : (x-y).re + z*(x-y).im = (x.re + z*x.im) - (y.re + z*y.im) := by
    simp only [sub_re, sub_im]
    ring
  rw [he]
  exact dvd_sub hx hy

private theorem inKernel_mul {d z : ℤ} {x : Eisenstein ℤ}
    (hz : d ∣ z^2+z+1) (hx : inKernel d z x) (y : Eisenstein ℤ) :
    inKernel d z (x*y) := by
  unfold inKernel at *
  have h := dvd_sub (dvd_mul_of_dvd_left hx (y.re+z*y.im))
    (dvd_mul_of_dvd_left hz (x.im*y.im))
  have he : (x*y).re + z*(x*y).im =
      (x.re + z*x.im)*(y.re + z*y.im) - (z^2+z+1)*(x.im*y.im) := by
    simp only [mul_re, mul_im]
    ring
  rw [he]
  exact h

private theorem inKernel_dvd_norm {d z : ℤ} {x : Eisenstein ℤ}
    (hz : d ∣ z^2+z+1) (hx : inKernel d z x) : d ∣ intNorm x := by
  have h := dvd_add (dvd_mul_of_dvd_left hx (x.re-(z+1)*x.im))
    (dvd_mul_of_dvd_left hz (x.im^2))
  have he : intNorm x = (x.re + z*x.im)*(x.re-(z+1)*x.im) + (z^2+z+1)*x.im^2 := by
    unfold intNorm
    ring
  rw [he]
  exact h

private theorem exists_kernel_generator {d z : ℤ} (hd : 0 < d) (hz : d ∣ z^2+z+1) :
    ∃ g : Eisenstein ℤ, inKernel d z g ∧ 0 < intNorm g ∧
      ∀ x, inKernel d z x → ∃ y, x = g*y := by
  classical
  let Good : ℕ → Prop := fun n =>
    ∃ g : Eisenstein ℤ, inKernel d z g ∧ intNorm g = (n : ℤ) ∧ 0 < n
  have hex : ∃ n, Good n := by
    refine ⟨d.natAbs^2, scalar d, ?_, ?_, ?_⟩
    · simp [inKernel, scalar]
    · simp [intNorm, scalar, Int.natAbs_of_nonneg (le_of_lt hd)]
    · exact pow_pos (Int.natAbs_pos.mpr (ne_of_gt hd)) _
  obtain ⟨g,hg,hgn,hpos⟩ := Nat.find_spec hex
  have hgpos : 0 < intNorm g := by
    rw [hgn]
    exact_mod_cast hpos
  refine ⟨g, hg, hgpos, ?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := exists_small_remainder x g hgpos
  have hm := inKernel_sub hx (inKernel_mul hz hg y)
  have hn : intNorm (x-g*y) = 0 := by
    by_contra hn
    have hnp := lt_of_le_of_ne (intNorm_nonneg (x-g*y)) (Ne.symm hn)
    let n := (intNorm (x-g*y)).natAbs
    have hnval : (n : ℤ) = intNorm (x-g*y) := Int.natAbs_of_nonneg (le_of_lt hnp)
    have hnpos : 0 < n := Int.natAbs_pos.mpr hn
    have hmin : Nat.find hex ≤ n := Nat.find_min' hex ⟨_, hm, hnval.symm, hnpos⟩
    have hl : ((Nat.find hex : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmin
    rw [← hgn, hnval] at hl
    exact (not_lt_of_ge hl) hy
  have hzero := intNorm_zero hn
  refine ⟨y, Eisenstein.ext ?_ ?_⟩
  · have hre := congrArg Eisenstein.re hzero
    simp only [sub_re, scalar] at hre
    omega
  · have him := congrArg Eisenstein.im hzero
    simp only [sub_im, scalar] at him
    omega

private def det (x y : Eisenstein ℤ) : ℤ := x.re*y.im-x.im*y.re

private theorem det_mul (g x y : Eisenstein ℤ) :
    det (g*x) (g*y) = intNorm g * det x y := by
  simp only [det, intNorm, mul_re, mul_im]
  ring

private theorem kernel_generator_norm {d z : ℤ} (hd : 0 < d) (hz : d ∣ z^2+z+1) :
    ∃ g : Eisenstein ℤ, inKernel d z g ∧ intNorm g = d ∧ IsCoprime d (-g.im) := by
  obtain ⟨g,hg,hn,hgen⟩ := exists_kernel_generator hd hz
  let u : Eisenstein ℤ := scalar d
  let v : Eisenstein ℤ := ⟨-z,1⟩
  have hu : inKernel d z u := by simp [u, inKernel, scalar]
  have hv : inKernel d z v := by simp [v, inKernel]
  obtain ⟨x,hx⟩ := hgen u hu
  obtain ⟨y,hy⟩ := hgen v hv
  have hdet : d = intNorm g * det x y := by
    calc
      d = det u v := by simp [det,u,v,scalar]
      _ = det (g*x) (g*y) := by rw [hx,hy]
      _ = _ := det_mul g x y
  have hN := Int.dvd_antisymm (le_of_lt hn) (le_of_lt hd) ⟨_,hdet⟩
    (inKernel_dvd_norm hz hg)
  refine ⟨g,hg,hN,?_⟩
  apply coprime_of_no_common_prime
  intro l hl hld hli
  have hi : (l : ℤ) ∣ g.im := Int.dvd_neg.mp hli
  have hr : (l : ℤ) ∣ g.re := by
    have hh := dvd_sub (hld.trans hg) (dvd_mul_of_dvd_right hi z)
    simpa only [inKernel, add_sub_cancel_right] using hh
  have hout : (l : ℤ) ∣ (g*y).im := by
    simp only [mul_im]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_left hi _))
      (dvd_mul_of_dvd_left hi _)
  rw [← hy] at hout
  exact prime_cannot_dvd_one hl hout

private theorem norm_input_coprime {d m n : ℤ} (hprim : igcd3 d m n = 1)
    (hdiv : d ∣ norm m n) : IsCoprime d n := by
  apply coprime_of_no_common_prime
  intro l hl hd hn
  have hm2 : (l : ℤ) ∣ m^2 := by
    have h := dvd_sub (hd.trans hdiv)
      (dvd_add (dvd_mul_of_dvd_right hn m) (dvd_mul_of_dvd_left hn n))
    have he : norm m n - (m*n + n*n) = m^2 := by unfold norm; ring
    rwa [he] at h
  have hn' : (l : ℤ) ∣ m := by
    have hh : (l : ℤ) ∣ m*m := by simpa [pow_two] using hm2
    exact ((Nat.prime_iff_prime_int.mp hl).dvd_mul.mp hh).elim id id
  exact no_common_prime_of_primitive hl hprim hd hn' hn

/-- The norm lemma of the preprint, for every positive modulus, including
composite moduli and prime powers. Congruences are oriented as divisibilities
to allow their direct use in integer reconstruction. -/
theorem exists_norm_direction {d m n : ℤ} (hd : 0 < d)
    (hdiv : d ∣ norm m n) (hprim : igcd3 d m n = 1) :
    ∃ r s t : ℤ, norm r s = d ∧ d ∣ m-t*r ∧ d ∣ n-t*s ∧ IsCoprime d s := by
  have hco := norm_input_coprime hprim hdiv
  have hzco := hco
  obtain ⟨a,b,hab⟩ := hzco
  let z := m*b
  have hmz : d ∣ m-z*n := by
    refine ⟨m*a, ?_⟩
    dsimp [z]
    linear_combination -m * hab
  have hz : d ∣ z^2+z+1 := by
    apply hco.pow_right.dvd_of_dvd_mul_right (z := n^2)
    have hh := dvd_sub hdiv (dvd_mul_of_dvd_left hmz (m+z*n+n))
    convert hh using 1
    unfold norm
    ring
  obtain ⟨g,hg,hN,hgco⟩ := kernel_generator_norm hd hz
  have hgco' := hgco
  obtain ⟨c,e,hce⟩ := hgco'
  let r := g.re
  let s := -g.im
  let t := n*e
  have hrs : d ∣ r-z*s := by
    unfold inKernel at hg
    convert hg using 1
    dsimp [r,s]
    ring
  have hns : d ∣ n-t*s := by
    refine ⟨n*c, ?_⟩
    dsimp [t,s]
    linear_combination -n * hce
  refine ⟨r,s,t,?_,?_,hns,hgco⟩
  · convert hN using 1
    unfold norm intNorm r s
    ring
  · have H := dvd_sub (dvd_add hmz (dvd_mul_of_dvd_right hns z))
      (dvd_mul_of_dvd_right hrs t)
    rw [show m-t*r = (m-z*n) + z*(n-t*s) - t*(r-z*s) by ring]
    exact H

end Eisenstein
end FourCubes
