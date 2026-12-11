import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A constructive proof of adjacent-capacity interpolation over the real numbers.
Each time coordinate is split by the same pair of monotone piecewise-linear
functions. The proof does not use LP duality or enumerate bases.
-/

namespace StorageTrajectory

noncomputable section

/-- End-of-period inventories at full charging power one, starting empty. -/
def knot (g : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + g * knot g n

/-- A slice of width w, starting at offset a, in each of the first k layers.
    The affine change of variables strips off the first unit layer. -/
def slice (g a w : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun x =>
      min w (max (x - a) 0) + g * slice g a w k ((x - 1) / g)

private theorem slice_nonneg {g a w : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w)
    (k : ℕ) (x : ℝ) : 0 ≤ slice g a w k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    exact add_nonneg (le_min hw (le_max_right _ _)) (mul_nonneg hg (ih _))

private theorem slice_of_nonpos {g a w : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a)
    (hw : 0 ≤ w) (k : ℕ) {x : ℝ} (hx : x ≤ 0) : slice g a w k x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h : (x - 1) / g ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hg
    simp [slice, max_eq_right (show x - a ≤ 0 by linarith), min_eq_right hw, ih h]

private theorem slice_mono {g a w : ℝ} (hg : 0 ≤ g) (k : ℕ) :
    Monotone (slice g a w k) := by
  induction k with
  | zero => exact fun _ _ _ => le_rfl
  | succ k ih =>
    intro x y hxy
    exact add_le_add
      (min_le_min_left _ (max_le_max_right _ (sub_le_sub_right hxy _)))
      (mul_le_mul_of_nonneg_left (ih (div_le_div_of_nonneg_right
        (sub_le_sub_right hxy _) hg)) hg)

private theorem slice_add_layer {g a w : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w)
    (k : ℕ) (x : ℝ) : slice g a w k x ≤ slice g a w (k + 1) x := by
  induction k generalizing x with
  | zero => exact slice_nonneg hg hw 1 x
  | succ k ih =>
    exact add_le_add_left (mul_le_mul_of_nonneg_left (ih _) hg) _

private theorem slice_cap {g a w : ℝ} (hg : 0 ≤ g) (k : ℕ) (x : ℝ) :
    slice g a w k x ≤ w * knot g k := by
  induction k generalizing x with
  | zero => simp [slice, knot]
  | succ k ih =>
    calc
      slice g a w (k+1) x ≤ w + g * (w * knot g k) :=
        add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left (ih _) hg)
      _ = w * knot g (k+1) := by simp only [knot]; ring

private theorem slice_rate {g a w : ℝ} (hg : 0 < g) (hw : 0 ≤ w)
    (k : ℕ) (x : ℝ) :
    slice g a w k (1 + g * x) ≤ w + g * slice g a w k x := by
  cases k with
  | zero => simpa [slice] using hw
  | succ k =>
    have he : (1 + g*x - 1) / g = x := by
      apply (div_eq_iff (ne_of_gt hg)).2
      ring
    simp only [slice, he]
    exact add_le_add (min_le_left _ _)
      (mul_le_mul_of_nonneg_left (slice_add_layer hg.le hw k x) hg.le)

/-- Capacity on the line segment between successive knots. -/
def mix (g r : ℝ) (j : ℕ) : ℝ := (1-r)*knot g j + r*knot g (j+1)

private theorem mix_succ (g r : ℝ) (j : ℕ) :
    mix g r (j+1) = 1 + g * mix g r j := by
  simp only [mix, knot]
  ring

private theorem split_first {r x : ℝ} (hr' : r ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    min (1-r) (max (x-r) 0) + min r (max (x-0) 0) = x := by
  rw [sub_zero, max_eq_left hx]
  by_cases h : x ≤ r
  · rw [max_eq_right (by linarith : x-r ≤ 0), min_eq_right (by linarith : 0 ≤ 1-r),
      min_eq_right h, zero_add]
  · have hh := le_of_not_ge h
    rw [max_eq_left (by linarith : 0 ≤ x-r), min_eq_right (by linarith : x-r ≤ 1-r),
      min_eq_left hh]
    ring

/-- Pointwise decomposition into inventories for the two virtual devices. -/
theorem split_inventory {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (j : ℕ) {x : ℝ} (hx : 0 ≤ x) (he : x ≤ mix g r j) :
    slice g r (1-r) j x + slice g 0 r (j+1) x = x := by
  have hw : 0 ≤ 1-r := by linarith
  induction j generalizing x with
  | zero =>
    simp [mix, knot] at he
    simp [slice, max_eq_left hx, min_eq_right he]
  | succ j ih =>
    let y := (x-1) / g
    change (min (1-r) (max (x-r) 0) + g * slice g r (1-r) j y) +
      (min r (max (x-0) 0) + g * slice g 0 r (j+1) y) = x
    by_cases h : x ≤ 1
    · have hy : y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le
      rw [slice_of_nonpos hg.le hr hw _ hy, slice_of_nonpos hg.le le_rfl hr _ hy]
      simpa using split_first hr' hx h
    · have hy : 0 ≤ y := div_nonneg (by linarith) hg.le
      have hy' : y ≤ mix g r j := by
        apply (div_le_iff hg).2
        rw [mix_succ] at he
        nlinarith only [he]
      have sum_y := ih hy hy'
      have id_y : y * g = x-1 := div_mul_cancel₀ _ (ne_of_gt hg)
      have hx1 : 1 ≤ x := le_of_not_ge h
      have hxw : 1-r ≤ max (x-r) 0 := (sub_le_sub_right hx1 r).trans (le_max_left _ _)
      have hxr : r ≤ max (x-0) 0 := by
        rw [sub_zero]
        exact (hr'.trans hx1).trans (le_max_left _ _)
      rw [min_eq_left hxw, min_eq_left hxr]
      nlinarith only [congrArg (fun z : ℝ => g*z) sum_y, id_y]

private theorem knot_le_two {g : ℝ} (hg : 0 ≤ g) (hh : g ≤ 1/2)
    (k : ℕ) : knot g k ≤ 2 := by
  induction k with
  | zero => norm_num [knot]
  | succ k ih =>
    change 1 + g * knot g k ≤ 2
    linarith [mul_le_mul_of_nonneg_left ih hg]

/-- A state trajectory through period T. Power and capacity are in physical
    units, so zero-power or zero-capacity endpoint terms are allowed. -/
def feasible (g : ℝ) (T : ℕ) (power cap : ℝ) (x : ℕ → ℝ) : Prop :=
  x 0 = 0 ∧ (∀ t, t ≤ T → 0 ≤ x t ∧ x t ≤ cap) ∧
  (∀ t, t < T → -power ≤ x (t+1) - g*x t ∧ x (t+1) - g*x t ≤ power)

private theorem slice_feasible {g r a w : ℝ} {T : ℕ} {x : ℕ → ℝ}
    (hg : 0 < g) (hh : g ≤ 1/2) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (j k : ℕ) (h : feasible g T 1 (mix g r j) x) :
    feasible g T w (w * knot g k) (fun t => slice g a w k (x t)) := by
  refine ⟨?_, fun t _ => ⟨slice_nonneg hg.le hw _ _, slice_cap hg.le _ _⟩, ?_⟩
  · change slice g a w k (x 0) = 0
    rw [h.1]
    exact slice_of_nonpos hg.le ha hw _ le_rfl
  · intro t ht
    have hp := (h.2.2 t ht).2
    have hus := (slice_mono (a := a) (w := w) hg.le k)
      (show x (t+1) ≤ 1 + g*x t by linarith)
    have hus' := slice_rate (a := a) hg hw k (x t)
    have hcap := slice_cap (a := a) (w := w) hg.le k (x t)
    have hgk : g * knot g k ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left (knot_le_two hg.le hh k) hg.le]
    have hdis : g * slice g a w k (x t) ≤ w := calc
      g * slice g a w k (x t) ≤ g * (w * knot g k) :=
        mul_le_mul_of_nonneg_left hcap hg.le
      _ = w * (g * knot g k) := by ring
      _ ≤ w := by simpa using mul_le_mul_of_nonneg_left hgk hw
    dsimp only
    exact ⟨by linarith [slice_nonneg (a := a) hg.le hw k (x (t+1))], by linarith⟩

/-- Exact equality of the entire finite-horizon feasible trajectory sets for
    adjacent normalized capacities, expressed by componentwise addition. -/
theorem adjacent_trajectory_iff {g r : ℝ} (hg : 0 < g) (hh : g ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (T j : ℕ) (x : ℕ → ℝ) :
    feasible g T 1 (mix g r j) x ↔
      ∃ y z : ℕ → ℝ, feasible g T (1-r) ((1-r) * knot g j) y ∧
        feasible g T r (r * knot g (j+1)) z ∧
        ∀ t, t ≤ T → x t = y t + z t := by
  constructor
  · intro h
    refine ⟨_, _, slice_feasible hg hh hr (by linarith) j j h,
      slice_feasible hg hh le_rfl hr j (j+1) h, ?_⟩
    intro t ht
    exact (split_inventory hg hr hr' j (h.2.1 t ht).1 (h.2.1 t ht).2).symm
  · rintro ⟨y,z,hy,hz,hxz⟩
    refine ⟨by rw [hxz 0 (Nat.zero_le T), hy.1, hz.1, add_zero], ?_, ?_⟩
    · intro t ht
      rw [hxz t ht]
      exact ⟨add_nonneg (hy.2.1 t ht).1 (hz.2.1 t ht).1,
        add_le_add (hy.2.1 t ht).2 (hz.2.1 t ht).2⟩
    · intro t ht
      rw [hxz t (Nat.le_of_lt ht), hxz (t+1) ht]
      have a := hy.2.2 t ht
      have b := hz.2.2 t ht
      constructor <;> nlinarith only [a.1,a.2,b.1,b.2]

/-- Multiplying power, capacity, and the state path by the same factor. -/
theorem scale_feasible {g p c s : ℝ} {T : ℕ} {x : ℕ → ℝ}
    (hs : 0 ≤ s) (h : feasible g T p c x) :
    feasible g T (s*p) (s*c) (fun t => s*x t) := by
  refine ⟨by simp [h.1], fun t ht =>
    ⟨mul_nonneg hs (h.2.1 t ht).1, mul_le_mul_of_nonneg_left (h.2.1 t ht).2 hs⟩, ?_⟩
  intro t ht
  have hlo := mul_le_mul_of_nonneg_left (h.2.2 t ht).1 hs
  have hhi := mul_le_mul_of_nonneg_left (h.2.2 t ht).2 hs
  dsimp only
  constructor <;> nlinarith only [hlo, hhi]

/-- Summing independent feasible state paths sums their power and capacity. -/
theorem add_feasible {g p q c d : ℝ} {T : ℕ} {x y : ℕ → ℝ}
    (hx : feasible g T p c x) (hy : feasible g T q d y) :
    feasible g T (p+q) (c+d) (fun t => x t + y t) := by
  refine ⟨by simp [hx.1, hy.1], fun t ht =>
    ⟨add_nonneg (hx.2.1 t ht).1 (hy.2.1 t ht).1,
      add_le_add (hx.2.1 t ht).2 (hy.2.1 t ht).2⟩, ?_⟩
  intro t ht
  have a := hx.2.2 t ht
  have b := hy.2.2 t ht
  dsimp only
  constructor <;> nlinarith only [a.1,a.2,b.1,b.2]

/-- The merger used by the compression algorithm, with physical port weights.
    It covers unequal positive weights as well as a zero weight at either end. -/
theorem merge_adjacent_iff {g a b : ℝ} (hg : 0 < g) (hh : g ≤ 1/2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a+b) (T j : ℕ) (x : ℕ → ℝ) :
    feasible g T (a+b) (a*knot g j + b*knot g (j+1)) x ↔
      ∃ y z, feasible g T a (a*knot g j) y ∧ feasible g T b (b*knot g (j+1)) z ∧
        ∀ t, t ≤ T → x t = y t + z t := by
  let s := a+b
  let r := b/s
  have hs' : 0 < s := hs
  have hr : 0 ≤ r := div_nonneg hb hs'.le
  have hr' : r ≤ 1 := (div_le_iff hs').2 (by dsimp [s]; linarith)
  have hsr : s*r = b := mul_div_cancel₀ b hs'.ne'
  have hsl : s*(1-r) = a := by rw [mul_sub, mul_one, hsr]; dsimp [s]; ring
  have hcap : s * mix g r j = a*knot g j + b*knot g (j+1) := by
    simp only [mix, mul_add, ← mul_assoc, hsl, hsr]
  constructor
  · intro h
    have hdown : feasible g T (s*1) (s*mix g r j) x := by
      simpa only [mul_one, hcap] using h
    have h1 := scale_feasible (inv_nonneg.mpr hs'.le) hdown
    simp only [← mul_assoc, inv_mul_cancel hs'.ne', one_mul] at h1
    obtain ⟨y,z,hy,hz,heq⟩ := (adjacent_trajectory_iff hg hh hr hr' T j _).1 h1
    have hy' := scale_feasible hs'.le hy
    have hz' := scale_feasible hs'.le hz
    simp only [← mul_assoc, hsl] at hy'
    simp only [← mul_assoc, hsr] at hz'
    refine ⟨_,_,hy',hz',?_⟩
    intro t ht
    have he := congrArg (fun v : ℝ => s*v) (heq t ht)
    simpa only [← mul_assoc, mul_inv_cancel hs'.ne', one_mul, mul_add] using he
  · rintro ⟨y,z,hy,hz,heq⟩
    have h := add_feasible hy hz
    refine ⟨?_, ?_, ?_⟩
    · rw [heq 0 (Nat.zero_le T), hy.1, hz.1, add_zero]
    · intro t ht
      rw [heq t ht]
      exact h.2.1 t ht
    · intro t ht
      rw [heq t (Nat.le_of_lt ht), heq (t+1) ht]
      exact h.2.2 t ht

/-- Nondecreasing knot sequence and its exact increments. -/
theorem knot_increment (g : ℝ) (k : ℕ) : knot g (k+1) - knot g k = g^k := by
  induction k with
  | zero => simp [knot]
  | succ k ih =>
    change (1+g*knot g (k+1)) - (1+g*knot g k) = g^(k+1)
    rw [pow_succ, ← ih]
    ring

theorem knot_mono {g : ℝ} (hg : 0 ≤ g) : Monotone (knot g) := by
  apply monotone_nat_of_le_succ
  intro k
  have h := pow_nonneg hg k
  linarith [knot_increment g k]

/-- A rate limit bounds each individual inventory for an empty device. -/
theorem stock_le_knot {g p c : ℝ} {T : ℕ} {x : ℕ → ℝ} (hg : 0 ≤ g)
    (h : feasible g T p c x) {t : ℕ} (ht : t ≤ T) : x t ≤ p * knot g t := by
  induction t with
  | zero => simp [h.1, knot]
  | succ t ih =>
    have ht' : t ≤ T := Nat.le_of_succ_le ht
    have a := mul_le_mul_of_nonneg_left (ih ht') hg
    have b := (h.2.2 t ht).2
    change x (t+1) ≤ p * (1+g*knot g t)
    nlinarith only [a,b]

/-- Truncation at the Tth knot leaves the finite-horizon trajectory set intact. -/
theorem clip_capacity_iff {g p c : ℝ} {T : ℕ} (x : ℕ → ℝ) (hg : 0 ≤ g)
    (hp : 0 ≤ p) :
    feasible g T p c x ↔ feasible g T p (min c (p*knot g T)) x := by
  constructor
  · intro h
    refine ⟨h.1, ?_, h.2.2⟩
    intro t ht
    exact ⟨(h.2.1 t ht).1, le_min (h.2.1 t ht).2
      ((stock_le_knot hg h ht).trans (mul_le_mul_of_nonneg_left (knot_mono hg ht) hp))⟩
  · intro h
    exact ⟨h.1, fun t ht => ⟨(h.2.1 t ht).1, (h.2.1 t ht).2.trans (min_le_left _ _)⟩,
      h.2.2⟩

/-- Net exchange is measured for each of the T transitions, starting at t=0. -/
def exchange (g : ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ := x (t+1) - g*x t

theorem adjacent_exchange_iff {g r : ℝ} (hg : 0 < g) (hh : g ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (T j : ℕ) (u : ℕ → ℝ) :
    (∃ x, feasible g T 1 (mix g r j) x ∧ ∀ t, t < T → u t = exchange g x t) ↔
    ∃ y z, feasible g T (1-r) ((1-r)*knot g j) y ∧
      feasible g T r (r*knot g (j+1)) z ∧
      ∀ t, t < T → u t = exchange g y t + exchange g z t := by
  constructor
  · rintro ⟨x, hx, hu⟩
    obtain ⟨y,z,hy,hz,hs⟩ := (adjacent_trajectory_iff hg hh hr hr' T j x).1 hx
    refine ⟨y,z,hy,hz,?_⟩
    intro t ht
    rw [hu t ht]
    simp only [exchange, hs _ ht, hs _ (Nat.le_of_lt ht)]
    ring
  · rintro ⟨y,z,hy,hz,hu⟩
    refine ⟨fun t => y t+z t, (adjacent_trajectory_iff hg hh hr hr' T j _).2
      ⟨y,z,hy,hz,fun _ _ => rfl⟩, ?_⟩
    intro t ht
    rw [hu t ht]
    simp only [exchange]
    ring

#print axioms split_inventory
#print axioms adjacent_trajectory_iff
#print axioms adjacent_exchange_iff
#print axioms clip_capacity_iff
#print axioms merge_adjacent_iff

end
end StorageTrajectory
