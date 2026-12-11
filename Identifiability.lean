import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.PushNeg
import Mathlib.Tactic.Choose

/-! Observable inventories and identification of the critical-capacity weights.

Physical time is 1,...,T. A net input U k is the exchange during period k+1.
All input-set conditions concern only k<T, so unused coordinates beyond T are
free. Slot i : Fin T corresponds to the positive knot b_(i+1). -/
namespace StorageIdentification
noncomputable section
open scoped BigOperators

def knot (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 1 + γ * knot γ k

theorem knot_strict {γ : ℝ} (hg : 0 < γ) : StrictMono (knot γ) := by
  apply strictMono_nat_of_lt_succ
  intro k
  induction k with
  | zero => simp [knot]
  | succ k ih =>
    change 1 + γ * knot γ k < 1 + γ * knot γ (k+1)
    exact add_lt_add_left (mul_lt_mul_of_pos_left ih hg) 1

theorem knot_nonneg {γ : ℝ} (hg : 0 < γ) (k : ℕ) : 0 ≤ knot γ k :=
  (knot_strict hg).monotone (Nat.zero_le k)

theorem knot_le_fixed {γ : ℝ} (hg : 0 ≤ γ) (k : ℕ) :
    (1 - γ) * knot γ k ≤ 1 := by
  induction k with
  | zero => simp [knot]
  | succ k ih =>
    rw [knot]
    nlinarith [mul_le_mul_of_nonneg_left ih hg]

structure Device where
  capacity : ℝ
  charge : ℝ
  discharge : ℝ
  capacity_nonneg : 0 ≤ capacity
  charge_nonneg : 0 ≤ charge
  discharge_nonneg : 0 ≤ discharge

def Valid (γ : ℝ) (T : ℕ) (d : Device) (x : ℕ → ℝ) : Prop :=
  x 0 = 0 ∧ ∀ k, k < T →
    0 ≤ x (k+1) ∧ x (k+1) ≤ d.capacity ∧
    -d.discharge ≤ x (k+1) - γ*x k ∧ x (k+1) - γ*x k ≤ d.charge

def peak (γ : ℝ) (d : Device) (k : ℕ) : ℝ :=
  min d.capacity (d.charge * knot γ k)

theorem state_le_peak {γ : ℝ} (hg : 0 ≤ γ) {T : ℕ} {d : Device}
    {x : ℕ → ℝ} (hx : Valid γ T d x) {k : ℕ} (hk : k ≤ T) :
    x k ≤ peak γ d k := by
  induction k with
  | zero => simp [peak, knot, hx.1, d.capacity_nonneg]
  | succ k ih =>
    have hp := hx.2 k (by omega)
    have hi := (le_min_iff.mp (ih (by omega))).2
    apply le_min hp.2.1
    change x (k+1) ≤ d.charge * (1 + γ*knot γ k)
    nlinarith [mul_le_mul_of_nonneg_left hi hg, hp.2.2.2]

theorem peak_valid {γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1)
    (d : Device) (T : ℕ) : Valid γ T d (peak γ d) := by
  constructor
  · simp [peak, knot, d.capacity_nonneg]
  intro k _
  have nonneg (j : ℕ) : 0 ≤ peak γ d j :=
    le_min d.capacity_nonneg (mul_nonneg d.charge_nonneg (knot_nonneg hg j))
  have mono : peak γ d k ≤ peak γ d (k+1) :=
    min_le_min_left _ (mul_le_mul_of_nonneg_left
      ((knot_strict hg).monotone (Nat.le_succ k)) d.charge_nonneg)
  refine ⟨nonneg _, min_le_left _ _, ?_, ?_⟩
  · have hret := mul_le_mul_of_nonneg_right hg1 (nonneg k)
    linarith [d.discharge_nonneg]
  · by_cases h : d.capacity ≤ d.charge * knot γ k
    · have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hg1)
      have h2 := mul_le_mul_of_nonneg_left (knot_le_fixed hg.le k) d.charge_nonneg
      have h3 : peak γ d (k+1) ≤ d.capacity := min_le_left _ _
      rw [show peak γ d k = d.capacity from min_eq_left h]
      nlinarith
    · have h3 := min_le_right d.capacity (d.charge * knot γ (k+1))
      change min d.capacity (d.charge * knot γ (k+1)) - γ*peak γ d k ≤ _
      rw [show peak γ d k = d.charge*knot γ k from min_eq_right (le_of_not_ge h)]
      rw [knot] at h3
      rw [knot]
      linarith only [show min d.capacity (d.charge * (1 + γ * knot γ k)) ≤
          d.charge + γ*(d.charge*knot γ k) by convert h3 using 1; ring]

def inputs {n : ℕ} (γ : ℝ) (T : ℕ) (fleet : Fin n → Device) : Set (ℕ → ℝ) :=
  {U | ∃ x : Fin n → ℕ → ℝ, (∀ i, Valid γ T (fleet i) (x i)) ∧
    ∀ k, k < T → U k = ∑ i, (x i (k+1) - γ*x i k)}

def inventory (γ : ℝ) (U : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => γ * inventory γ U k + U k

theorem inventory_of_witness {n T : ℕ} {γ : ℝ} {fleet : Fin n → Device}
    {U : ℕ → ℝ} {x : Fin n → ℕ → ℝ} (hx : ∀ i, Valid γ T (fleet i) (x i))
    (hU : ∀ k, k < T → U k = ∑ i, (x i (k+1) - γ*x i k))
    {k : ℕ} (hk : k ≤ T) : inventory γ U k = ∑ i, x i k := by
  induction k with
  | zero => simp [inventory, fun i => (hx i).1]
  | succ k ih =>
    rw [inventory, ih (by omega), hU k (by omega), Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring

theorem peak_isGreatest {n : ℕ} {γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1)
    (T : ℕ) (fleet : Fin n → Device) {k : ℕ} (hk : k ≤ T) :
    IsGreatest ((fun U => inventory γ U k) '' inputs γ T fleet)
      (∑ i, peak γ (fleet i) k) := by
  constructor
  · let x := fun (i : Fin n) => peak γ (fleet i)
    let U := fun j : ℕ => ∑ i, (x i (j+1) - γ*x i j)
    have hx : ∀ i, Valid γ T (fleet i) (x i) := fun i => peak_valid hg hg1 (fleet i) T
    exact ⟨U, ⟨x, hx, fun _ _ => rfl⟩, inventory_of_witness hx (fun _ _ => rfl) hk⟩
  · rintro _ ⟨U, ⟨x, hx, hU⟩, rfl⟩
    change inventory γ U k ≤ _
    rw [inventory_of_witness hx hU hk]
    exact Finset.sum_le_sum (fun i _ => state_le_peak hg.le (hx i) hk)

/-- Sampled maxima for a fleet at the critical capacities. -/
def samples (T : ℕ) (b : ℕ → ℝ) (W : Fin T → ℝ) (k : ℕ) : ℝ :=
  ∑ j, W j * min (b k) (b (j.val+1))

def tail (T : ℕ) (W : Fin T → ℝ) (k : ℕ) : ℝ :=
  ∑ j, if k ≤ j.val then W j else 0

theorem sample_difference {T : ℕ} {b : ℕ → ℝ} (hb : Monotone b)
    (W : Fin T → ℝ) (k : ℕ) :
    samples T b W (k+1) - samples T b W k =
      (b (k+1) - b k) * tail T W k := by
  simp only [samples, tail, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : k ≤ j.val
  · simp only [if_pos h, min_eq_left (hb (by omega : k+1 ≤ j.val+1)),
      min_eq_left (hb (by omega : k ≤ j.val+1))]
    ring
  · simp [h, min_eq_right (hb (by omega : j.val+1 ≤ k+1)),
      min_eq_right (hb (by omega : j.val+1 ≤ k))]

theorem tail_difference {T : ℕ} (W : Fin T → ℝ) (i : Fin T) :
    tail T W i.val - tail T W (i.val+1) = W i := by
  simp only [tail, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin T, if j = i then W i else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j; simp
      · have hn : j.val ≠ i.val := fun e => hj (Fin.ext e)
        by_cases le : i.val ≤ j.val
        · simp [hj, le, show i.val+1 ≤ j.val by omega]
        · simp [hj, le, show ¬ i.val+1 ≤ j.val by omega]
    _ = _ := by simp

theorem samples_identify_weights {T : ℕ} {b : ℕ → ℝ} (hb : StrictMono b)
    {W V : Fin T → ℝ} (h : ∀ k, k ≤ T → samples T b W k = samples T b V k) :
    W = V := by
  have tails (k : ℕ) (hk : k ≤ T) : tail T W k = tail T V k := by
    by_cases hend : k = T
    · subst k
      have none (j : Fin T) : ¬ T ≤ j.val := Nat.not_le_of_lt j.isLt
      simp [tail, none]
    · have hdiff := congrArg₂ (· - ·) (h (k+1) (by omega)) (h k hk)
      dsimp only at hdiff
      rw [sample_difference hb.monotone, sample_difference hb.monotone] at hdiff
      exact mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt (hb (Nat.lt_succ_self k)))) hdiff
  funext i
  rw [← tail_difference W i, ← tail_difference V i, tails i.val (by omega),
      tails (i.val+1) (by omega)]

/-- A slot with port W and capacity W*b_(i+1).  Zero slots are inert. -/
def canonical {T : ℕ} (γ : ℝ) (hg : 0 < γ) (W : Fin T → ℝ)
    (hw : ∀ i, 0 ≤ W i) (i : Fin T) : Device where
  capacity := W i * knot γ (i.val+1)
  charge := W i
  discharge := W i
  capacity_nonneg := mul_nonneg (hw i) (knot_nonneg hg _)
  charge_nonneg := hw i
  discharge_nonneg := hw i

theorem canonical_peak {T : ℕ} {γ : ℝ} (hg : 0 < γ) (W : Fin T → ℝ)
    (hw : ∀ i, 0 ≤ W i) (k : ℕ) :
    (∑ i, peak γ (canonical γ hg W hw i) k) = samples T (knot γ) W k := by
  apply Finset.sum_congr rfl
  intro i _
  change min (W i * knot γ (i.val+1)) (W i * knot γ k) = _
  rw [min_comm, mul_min_of_nonneg _ _ (hw i)]

/-- On canonical fleets, equality of all feasible aggregate input trajectories
    forces equality of every critical weight, including boundary slots. -/
theorem equal_inputs_identify_weights {T : ℕ} {γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1)
    {W V : Fin T → ℝ} (hw : ∀ i, 0 ≤ W i) (hv : ∀ i, 0 ≤ V i)
    (eqv : inputs γ T (canonical γ hg W hw) = inputs γ T (canonical γ hg V hv)) :
    W = V := by
  apply samples_identify_weights (knot_strict hg)
  intro k hk
  have hW := peak_isGreatest hg hg1 T (canonical γ hg W hw) hk
  have hV := peak_isGreatest hg hg1 T (canonical γ hg V hv) hk
  rw [eqv, canonical_peak] at hW
  rw [canonical_peak] at hV
  exact hW.unique hV

/-- Between adjacent knots a single device's sampled maximum can only use its
    two neighbors. This holds even for asymmetric discharge limits. -/
theorem adjacent_peak_combine {a b z u v : ℝ} (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : z ≤ a ∨ b ≤ z) :
    min (u*a+v*b) ((u+v)*z) = u*min z a + v*min z b := by
  rcases hz with hz | hz
  · rw [min_eq_left hz, min_eq_left (hz.trans hab)]
    have h1 := mul_le_mul_of_nonneg_left hz hu
    have h2 := mul_le_mul_of_nonneg_left (hz.trans hab) hv
    rw [min_eq_right (by nlinarith : (u+v)*z ≤ u*a+v*b)]
    ring
  · rw [min_eq_right (hab.trans hz), min_eq_right hz]
    have h1 := mul_le_mul_of_nonneg_left (hab.trans hz) hu
    have h2 := mul_le_mul_of_nonneg_left hz hv
    rw [min_eq_left (by nlinarith : u*a+v*b ≤ (u+v)*z)]

private theorem bracket_or_top (γ : ℝ) (d : Device) (T : ℕ) :
    (∃ j, j < T ∧ d.charge * knot γ j ≤ d.capacity ∧
      d.capacity ≤ d.charge * knot γ (j+1)) ∨ d.charge * knot γ T ≤ d.capacity := by
  induction T with
  | zero => right; simpa [knot] using d.capacity_nonneg
  | succ T ih =>
    rcases ih with ⟨j, hj, lo, hi⟩ | hlo
    · exact Or.inl ⟨j, by omega, lo, hi⟩
    · rcases le_total d.capacity (d.charge * knot γ (T+1)) with hi | hi
      · exact Or.inl ⟨T, by omega, hlo, hi⟩
      · exact Or.inr hi

theorem one_device_adjacent_samples {T : ℕ} (hT : 0 < T)
    {γ : ℝ} (hg : 0 < γ) (d : Device) :
    ∃ j, j < T ∧ ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ ∀ k, k ≤ T →
      peak γ d k = u*min (knot γ k) (knot γ j) + v*min (knot γ k) (knot γ (j+1)) := by
  have hm := (knot_strict hg).monotone
  rcases bracket_or_top γ d T with ⟨j, hj, lo, hi⟩ | htop
  · let a := knot γ j
    let b := knot γ (j+1)
    have hba : a < b := knot_strict hg (Nat.lt_succ_self j)
    have gap : 0 < b-a := sub_pos.mpr hba
    let u := (d.charge*b-d.capacity)/(b-a)
    let v := (d.capacity-d.charge*a)/(b-a)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hi) gap.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr lo) gap.le
    have hsum : u+v = d.charge := by
      dsimp [u,v]; field_simp [ne_of_gt gap]; ring
    have hcap : u*a+v*b = d.capacity := by
      dsimp [u,v]; field_simp [ne_of_gt gap]; ring
    refine ⟨j, hj, u, v, hu, hv, ?_⟩
    intro k _
    change min d.capacity (d.charge * knot γ k) = u*min (knot γ k) a + v*min (knot γ k) b
    rw [←hsum, ←hcap]
    apply adjacent_peak_combine hba.le hu hv
    by_cases hkj : k ≤ j
    · exact Or.inl (hm hkj)
    · exact Or.inr (hm (by omega : j+1 ≤ k))
  · refine ⟨T-1, by omega, 0, d.charge, le_rfl, d.charge_nonneg, ?_⟩
    intro k hk
    have hkT := hm hk
    have hcap := (mul_le_mul_of_nonneg_left hkT d.charge_nonneg).trans htop
    simp [peak, min_eq_right hcap, show T-1+1 = T by omega, min_eq_left hkT]

def atom (T j : ℕ) (a : ℝ) (i : Fin T) : ℝ :=
  if i.val+1 = j then a else 0

theorem atom_samples {T j : ℕ} (hj : j ≤ T) {γ : ℝ} (hg : 0 < γ) (a : ℝ) (k : ℕ) :
    samples T (knot γ) (atom T j a) k = a * min (knot γ k) (knot γ j) := by
  cases j with
  | zero => simp [samples, atom, knot, min_eq_right (knot_nonneg hg k)]
  | succ j =>
    let j' : Fin T := ⟨j, by omega⟩
    calc
      _ = ∑ i : Fin T, if i = j' then a*min (knot γ k) (knot γ (j+1)) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases he : i = j'
        · subst i; simp [atom, j']
        · have hn : i.val ≠ j := fun eq => he (Fin.ext eq)
          simp [atom, hn, he]
      _ = _ := by simp

theorem samples_add {T : ℕ} (b : ℕ → ℝ) (P Q : Fin T → ℝ) (k : ℕ) :
    samples T b (fun j => P j + Q j) k = samples T b P k + samples T b Q k := by
  simp [samples, add_mul, Finset.sum_add_distrib]

theorem one_device_weights {T : ℕ} (hT : 0 < T) {γ : ℝ} (hg : 0 < γ) (d : Device) :
    ∃ P : Fin T → ℝ, (∀ i, 0 ≤ P i) ∧
      (∃ j, j < T ∧ ∀ i : Fin T, P i ≠ 0 → i.val+1 = j ∨ i.val+1 = j+1) ∧
      ∀ k, k ≤ T → peak γ d k = samples T (knot γ) P k := by
  obtain ⟨j, hj, u, v, hu, hv, hs⟩ := one_device_adjacent_samples hT hg d
  let P := fun i : Fin T => atom T j u i + atom T (j+1) v i
  refine ⟨P, ?_, ⟨j, hj, ?_⟩, ?_⟩
  · intro i
    dsimp [P, atom]
    split_ifs <;> linarith
  · intro i hn
    by_contra h
    push_neg at h
    exact hn (by simp only [P, atom, if_neg h.1, if_neg h.2, add_zero])
  · intro k hk
    rw [hs k hk]
    dsimp only [P]
    rw [samples_add, atom_samples (by omega) hg, atom_samples (by omega) hg]

theorem samples_sum {n T : ℕ} (b : ℕ → ℝ) (P : Fin n → Fin T → ℝ) (k : ℕ) :
    samples T b (fun j => ∑ i, P i j) k = ∑ i, samples T b (P i) k := by
  simp only [samples, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- A trajectory-equivalent fleet with n arbitrary asymmetric, initially empty
    devices supplies an n-piece decomposition of the same identifiable weights.
    Piece i is nonnegative and supported at one knot or two consecutive knots. -/
theorem equivalent_fleet_decomposes_weights {n T : ℕ} (hT : 0 < T) {γ : ℝ}
    (hg : 0 < γ) (hg1 : γ ≤ 1) (W : Fin T → ℝ) (hw : ∀ j, 0 ≤ W j)
    (fleet : Fin n → Device)
    (eqv : inputs γ T (canonical γ hg W hw) = inputs γ T fleet) :
    ∃ P : Fin n → Fin T → ℝ, (∀ i j, 0 ≤ P i j) ∧
      (∀ i, ∃ j, j < T ∧ ∀ s : Fin T, P i s ≠ 0 → s.val+1 = j ∨ s.val+1 = j+1) ∧
      ∀ s, W s = ∑ i, P i s := by
  classical
  choose P hpos hlocal hpeak using fun i => one_device_weights hT hg (fleet i)
  refine ⟨P, hpos, hlocal, ?_⟩
  have eq : W = fun s => ∑ i, P i s := by
    apply samples_identify_weights (knot_strict hg)
    intro k hk
    have hW := peak_isGreatest hg hg1 T (canonical γ hg W hw) hk
    rw [eqv, canonical_peak] at hW
    have hF := peak_isGreatest hg hg1 T fleet hk
    rw [samples_sum]
    exact (hW.unique hF).trans (Finset.sum_congr rfl (fun i _ => hpeak i k hk))
  exact fun s => congrFun eq s

/-- Closed recovery formula. The slot s is zero-based, and H k is the
    fleet's maximum inventory after k periods. At the last slot the second
    slope is zero. No sample beyond T is read. -/
def recover (T : ℕ) (b H : ℕ → ℝ) (s : Fin T) : ℝ :=
  (H (s.val+1)-H s.val)/(b (s.val+1)-b s.val) -
    (if s.val+1 < T then
       (H (s.val+2)-H (s.val+1))/(b (s.val+2)-b (s.val+1))
     else 0)

theorem recover_of_samples {T : ℕ} {b : ℕ → ℝ} (hb : StrictMono b)
    {W : Fin T → ℝ} {H : ℕ → ℝ} (hH : ∀ k, k ≤ T → H k = samples T b W k)
    (s : Fin T) : recover T b H s = W s := by
  have slope (k : ℕ) (hk : k < T) :
      (H (k+1)-H k)/(b (k+1)-b k) = tail T W k := by
    rw [hH (k+1) hk, hH k hk.le, sample_difference hb.monotone]
    exact (mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ne_of_gt (hb (Nat.lt_succ_self k)))))
  unfold recover
  rw [slope s.val s.isLt]
  rw [← tail_difference W s]
  by_cases hk : s.val+1 < T
  · simp only [if_pos hk, slope (s.val+1) hk]
  · have eq : s.val+1 = T := by omega
    have hzero : tail T W T = 0 := by
      simp [tail, fun j : Fin T => Nat.not_le_of_lt j.isLt]
    simp [hk, eq, hzero]

/-- In particular, compute H directly from capacities and charge ports of any
    equivalent fleet, even when its discharge ports differ from its charge ports.
    The formula uniquely returns the canonical weights. -/
theorem recover_fleet_weights {n T : ℕ} {γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1)
    (fleet : Fin n → Device) (W : Fin T → ℝ) (hw : ∀ s, 0 ≤ W s)
    (eqv : inputs γ T fleet = inputs γ T (canonical γ hg W hw)) (s : Fin T) :
    recover T (knot γ) (fun k => ∑ i, min (fleet i).capacity
      ((fleet i).charge * knot γ k)) s = W s := by
  apply recover_of_samples (knot_strict hg)
  intro k hk
  have h := peak_isGreatest hg hg1 T fleet hk
  rw [eqv] at h
  have hcanonical := peak_isGreatest hg hg1 T (canonical γ hg W hw) hk
  rw [canonical_peak] at hcanonical
  exact h.unique hcanonical

#print axioms recover_fleet_weights
#print axioms equivalent_fleet_decomposes_weights
#print axioms one_device_adjacent_samples
#print axioms peak_valid
#print axioms peak_isGreatest
#print axioms sample_difference
#print axioms tail_difference
#print axioms equal_inputs_identify_weights

end
end StorageIdentification
