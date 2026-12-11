import Identifiability
import Search

/-! The two contributions computed by binary location + barycentric interpolation
    coincide exactly with the weights recovered from the physical inventory peaks.
    Positive slots are represented by Fin T, with val+1 their knot index. -/
namespace StorageFast
open StorageIdentification StorageSearch
open scoped BigOperators
noncomputable section

def duration (g : ℝ) (T : ℕ) (d : Device) : ℝ :=
  min (d.capacity / d.charge) (knot g T)

def below (g e : ℝ) (j : ℕ) : Bool := decide (knot g j < e)

/-- The same search range as bisect_left on [b₀,...,b_T] with lo=1. -/
def locate (g e : ℝ) (T : ℕ) : ℕ × ℕ := bisectLeft (below g e) 1 T

theorem locate_spec {g e : ℝ} (hg : 0 < g) (he : 0 ≤ e) {T : ℕ} (hT : 0 < T)
    (hTop : e ≤ knot g T) :
    let j := (locate g e T).1
    1 ≤ j ∧ j ≤ T ∧ knot g (j-1) ≤ e ∧ e ≤ knot g j := by
  let j := (locate g e T).1
  have mono : Downward (below g e) := by
    intro x y hxy hy
    simp only [below, decide_eq_true_eq] at hy ⊢
    exact lt_of_le_of_lt ((knot_strict hg).monotone hxy) hy
  obtain ⟨lo, _, left, right⟩ := bisect_correct (below g e) mono 1 T
  change 1 ≤ j at lo
  change ∀ i, 1 ≤ i → i < j → below g e i = true at left
  change ∀ i, j ≤ i → i < 1+T → below g e i = false at right
  have upper : j ≤ T := by
    by_contra! h
    have hz := left T hT h
    simp [below] at hz
    exact (not_lt_of_ge hTop) hz
  refine ⟨lo, upper, ?_, ?_⟩
  · by_cases hj : j = 1
    · change knot g (j-1) ≤ e
      simpa [hj, knot] using he
    · have hl := left (j-1) (by omega) (by omega)
      exact le_of_lt (of_decide_eq_true hl)
  · have hr := right j le_rfl (by omega)
    exact le_of_not_gt (of_decide_eq_false hr)

theorem locate_comparisons (g e : ℝ) (T : ℕ) :
    (locate g e T).2 ≤ Nat.log2 T + 1 := bisect_comparisons _ _ _

/-- The two (at most) positive-index updates of the fast algorithm. -/
def row (g : ℝ) (T : ℕ) (d : Device) (i : Fin T) : ℝ :=
  if d.capacity = 0 ∨ d.charge = 0 then 0 else
    let e := duration g T d
    let j := (locate g e T).1
    let share := (e-knot g (j-1))/(knot g j-knot g (j-1))
    atom T (j-1) (d.charge*(1-share)) i + atom T j (d.charge*share) i

def weights {n T : ℕ} (g : ℝ) (fleet : Fin n → Device) (i : Fin T) : ℝ :=
  ∑ j, row g T (fleet j) i

theorem fast_row_correct {g : ℝ} (hg : 0 < g) {T : ℕ} (hT : 0 < T) (d : Device) :
    (∀ i, 0 ≤ row g T d i) ∧
    ∀ k, k ≤ T → samples T (knot g) (row g T d) k = peak g d k := by
  by_cases inactive : d.capacity = 0 ∨ d.charge = 0
  · constructor
    · intro i; simp [row, inactive]
    · intro k _
      simp only [row, if_pos inactive, samples, zero_mul, Finset.sum_const_zero]
      rcases inactive with h | h
      · simp [peak, h, mul_nonneg d.charge_nonneg (knot_nonneg hg k)]
      · simp [peak, h, d.capacity_nonneg]
  let e := duration g T d
  let j := (locate g e T).1
  let l := knot g (j-1)
  let r := knot g j
  let a := (e-l)/(r-l)
  let u := d.charge*(1-a)
  let v := d.charge*a
  have hp : 0 < d.charge := lt_of_le_of_ne d.charge_nonneg (Ne.symm (fun z => inactive (Or.inr z)))
  have he : 0 ≤ e := le_min (div_nonneg d.capacity_nonneg hp.le) (knot_nonneg hg T)
  obtain ⟨jlo,jhi,elo,ehi⟩ := locate_spec hg he hT (min_le_right _ _)
  change 1 ≤ j at jlo
  change j ≤ T at jhi
  change l ≤ e at elo
  change e ≤ r at ehi
  have gap : 0 < r-l := sub_pos.mpr (knot_strict hg (by omega : j-1 < j))
  have hn : 0 ≤ a := div_nonneg (sub_nonneg.mpr elo) gap.le
  have ha : a ≤ 1 := (div_le_one gap).mpr (by linarith)
  have hu : 0 ≤ u := mul_nonneg hp.le (sub_nonneg.mpr ha)
  have hv : 0 ≤ v := mul_nonneg hp.le hn
  have hrow : row g T d = fun i => atom T (j-1) u i + atom T j v i := by
    funext i
    simp only [row, if_neg inactive]
  rw [hrow]
  constructor
  · intro i; dsimp only [atom]; split_ifs <;> linarith
  intro k hk
  rw [samples_add, atom_samples (by omega) hg, atom_samples jhi hg]
  have mass : u+v = d.charge := by dsimp [u,v]; ring
  have bary : u*l+v*r = d.charge*e := by
    dsimp only [u,v,a]
    field_simp [ne_of_gt gap]; ring
  have cap : d.charge*e = min d.capacity (d.charge*knot g T) := by
    dsimp only [e, duration]
    rw [mul_min_of_nonneg _ _ hp.le, mul_div_cancel₀ _ hp.ne']
  have hclip : min (d.charge*e) (d.charge*knot g k) = peak g d k := by
    rw [cap, min_assoc, min_eq_right (mul_le_mul_of_nonneg_left ((knot_strict hg).monotone hk) hp.le)]
    rfl
  change u*min (knot g k) l + v*min (knot g k) r = _
  rw [← hclip, ← bary]
  conv_rhs => rw [← mass]
  apply (adjacent_peak_combine (sub_pos.mp gap).le hu hv _).symm
  by_cases h : k < j
  · exact Or.inl ((knot_strict hg).monotone (by omega : k ≤ j-1))
  · exact Or.inr ((knot_strict hg).monotone (by omega : j ≤ k))

theorem weights_recover {n T : ℕ} (hT : 0 < T) {g : ℝ} (hg : 0 < g)
    (f : Fin n → Device) (s : Fin T) :
    weights g f s = recover T (knot g) (fun k => ∑ i, peak g (f i) k) s := by
  symm
  apply recover_of_samples (knot_strict hg)
  intro k hk
  change (∑ i, peak g (f i) k) = samples T (knot g) (fun s => ∑ i, row g T (f i) s) k
  rw [samples_sum]
  exact Finset.sum_congr rfl (fun i _ => ((fast_row_correct hg hT (f i)).2 k hk).symm)

#print axioms locate_spec
#print axioms locate_comparisons
#print axioms fast_row_correct
#print axioms weights_recover
end
end StorageFast
