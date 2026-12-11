import Minimum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.OfFn

/-! Translate the explicit greedy list into the finite matrix of weights
    used by the real-valued fleet construction. -/
namespace StorageMinimum
open scoped BigOperators
noncomputable section

private theorem sum_successor {n : ℕ} (f : Fin (n+1) → ℝ) :
    (∑ i, f i) = f 0 + ∑ i : Fin n, f i.succ := by
  rw [Fin.univ_succAbove n 0, Finset.sum_cons, Finset.sum_map]
  rfl

private theorem sum_entries (ds : List (Contribution ℝ)) (s : ℕ) :
    (∑ i : Fin ds.length, (ds.get i).weight s) = aggregate ds s := by
  induction ds with
  | nil => simp [aggregate]
  | cons d ds ih =>
    change (∑ i : Fin (ds.length+1), _) = _
    rw [sum_successor]
    exact congrArg (d.weight s + ·) ih

/-- The tile list is obtained by scanning the support from left to right.
    Its rows carry precisely the input weight at every slot a tile covers. -/
def greedyRows {T : ℕ} (W : Fin T → ℝ) : List (Contribution ℝ) :=
  (greedy 0 (finMask W)).map (restrictWeight (fun k =>
    if h : k < T then W ⟨k,h⟩ else 0))

theorem greedyRows_length {T : ℕ} (W : Fin T → ℝ) :
    (greedyRows W).length = runCost 0 (finMask W) := by
  simp [greedyRows,greedy_run_formula]

def RowSpec {T n : ℕ} (W : Fin T → ℝ) (P : Fin n → Fin T → ℝ) : Prop :=
  (∀ i s, 0 ≤ P i s) ∧
  (∀ i, ∃ j : ℕ, j ≤ T ∧ ∀ s : Fin T, P i s ≠ 0 →
    s.val+1 = j ∨ s.val+1 = j+1) ∧ ∀ s, (∑ i, P i s) = W s

private def rawWeights {T : ℕ} (W : Fin T → ℝ) (i : Fin (greedyRows W).length)
    (s : Fin T) : ℝ := ((greedyRows W).get i).weight s.val

private theorem raw_spec {T : ℕ} (W : Fin T → ℝ) (hW : ∀ s, 0 ≤ W s) :
    RowSpec W (rawWeights W) := by
  let w := fun (k : ℕ) => if h : k < T then W ⟨k,h⟩ else 0
  let tiles := greedy 0 (finMask W)
  let ds := tiles.map (restrictWeight w)
  let P := fun (i : Fin ds.length) (s : Fin T) => (ds.get i).weight s.val
  change RowSpec W P
  refine ⟨?_, ?_, ?_⟩
  · intro i s
    have member : ds.get i ∈ tiles.map (restrictWeight w) := List.get_mem ds i.val i.isLt
    obtain ⟨tile, _, ht⟩ := List.mem_map.mp member
    change 0 ≤ (ds.get i).weight s.val
    rw [← ht]
    simp only [restrictWeight]
    split_ifs
    · simpa [w] using hW s
    · exact le_rfl
  · intro i
    let t := (ds.get i).window
    refine ⟨min (t.start+1) T, Nat.min_le_right _ _, ?_⟩
    intro s hs
    have hit : t.Hits s.val := (ds.get i).support s.val hs
    have hb := s.isLt
    rcases hit with h | ⟨_, h⟩
    · rw [Nat.min_eq_left (by omega : t.start+1 ≤ T)]
      exact Or.inl (by omega)
    · rw [Nat.min_eq_left (by omega : t.start+1 ≤ T)]
      exact Or.inr (by omega)
  · intro s
    change (∑ i : Fin ds.length, (ds.get i).weight s.val) = W s
    rw [sum_entries]
    change aggregate ((greedy 0 (finMask W)).map (restrictWeight w)) s.val = W s
    rw [greedy_magnitudes (fun x : ℝ => zero_add x) (fun x : ℝ => add_zero x)]
    by_cases hs : W s = 0
    · simp [w, hs]
    · have hm : Positive 0 (finMask W) s.val := (finMask_spec W s.val).mpr ⟨s.isLt, hs⟩
      simp [hm, w]

private def resize {T n m : ℕ} (h : n = m) (P : Fin n → Fin T → ℝ) : Fin m → Fin T → ℝ :=
  fun i => P (Fin.cast h.symm i)

private theorem resize_spec {T n m : ℕ} (h : n = m) (W : Fin T → ℝ)
    (P : Fin n → Fin T → ℝ) (hs : RowSpec W P) : RowSpec W (resize h P) := by
  cases h
  exact hs

/-- Explicit weights of the ith greedy tile, numbered up to the run formula. -/
def greedyWeights {T : ℕ} (W : Fin T → ℝ) :
    Fin (runCost 0 (finMask W)) → Fin T → ℝ :=
  resize (greedyRows_length W) (rawWeights W)

theorem greedyWeights_spec {T : ℕ} (W : Fin T → ℝ) (hW : ∀ s, 0 ≤ W s) :
    RowSpec W (greedyWeights W) :=
  resize_spec _ W _ (raw_spec W hW)

/-- Every generated tile covers its own first slot, whose weight is positive. -/
theorem greedyWeights_positive {T : ℕ} (W : Fin T → ℝ) (hW : ∀ s, 0 ≤ W s)
    (i : Fin (runCost 0 (finMask W))) : ∃ s, 0 < greedyWeights W i s := by
  let w := fun (k : ℕ) => if h : k < T then W ⟨k,h⟩ else 0
  let ds := greedyRows W
  let idx : Fin ds.length := Fin.cast (greedyRows_length W).symm i
  have mem : ds.get idx ∈ (greedy 0 (finMask W)).map (restrictWeight w) :=
    List.get_mem ds idx.val idx.isLt
  obtain ⟨t,ht,et⟩ := List.mem_map.mp mem
  have hit : t.Hits t.start := Or.inl rfl
  have support := (greedy_exact 0 (finMask W) t.start).mpr ⟨t,ht,hit⟩
  obtain ⟨hs,hn⟩ := (finMask_spec W t.start).mp support
  refine ⟨⟨t.start,hs⟩,?_⟩
  change 0 < (ds.get idx).weight t.start
  rw [← et]
  simpa [restrictWeight,hit,w,hs] using lt_of_le_of_ne (hW ⟨t.start,hs⟩) (Ne.symm hn)

theorem greedy_matrix {T : ℕ} (W : Fin T → ℝ) (hW : ∀ s, 0 ≤ W s) :
    ∃ P : Fin (runCost 0 (finMask W)) → Fin T → ℝ,
      (∀ i s, 0 ≤ P i s) ∧
      (∀ i, ∃ j : ℕ, j ≤ T ∧ ∀ s : Fin T, P i s ≠ 0 →
        s.val+1 = j ∨ s.val+1 = j+1) ∧ ∀ s, (∑ i, P i s) = W s :=
  ⟨greedyWeights W,greedyWeights_spec W hW⟩

#print axioms greedyWeights_spec
#print axioms greedy_matrix
end
end StorageMinimum
