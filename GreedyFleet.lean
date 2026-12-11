import Fleet
import GreedyMatrix

/-! Applying physical device parameters to every explicitly computed greedy tile. -/
namespace StorageFleet
open StorageIdentification StorageMinimum
open scoped BigOperators
noncomputable section

/-- Device number i of the greedy fleet; immediately usable by `inputs`. -/
def compiledFleet (g : ℝ) (T : ℕ) (W : Fin T → ℝ) (hg : 0 < g) (hW : ∀ s, 0 ≤ W s) :
    Fin (runCost 0 (finMask W)) → Device :=
  fun i => compiledRow hg (greedyWeights W i) ((greedyWeights_spec W hW).1 i)

/-- The produced device list has one element per greedy tile. -/
theorem compiledFleet_length (g : ℝ) (T : ℕ) (W : Fin T → ℝ) (hg : 0 < g)
    (hW : ∀ s, 0 ≤ W s) :
    (List.ofFn (compiledFleet g T W hg hW)).length = runCost 0 (finMask W) := by
  simp

theorem compiledFleet_parameters {g : ℝ} {T : ℕ} (W : Fin T → ℝ) (hg : 0 < g)
    (hW : ∀ s, 0 ≤ W s) (i : Fin (runCost 0 (finMask W))) :
    (compiledFleet g T W hg hW i).charge = ∑ s, greedyWeights W i s ∧
    (compiledFleet g T W hg hW i).discharge = ∑ s, greedyWeights W i s ∧
    (compiledFleet g T W hg hW i).capacity = ∑ s, greedyWeights W i s * knot g (s.val+1) :=
  ⟨rfl,rfl,rfl⟩

/-- Each output device has strictly positive effective power and energy capacity. -/
theorem compiledFleet_positive {g : ℝ} {T : ℕ} (W : Fin T → ℝ) (hg : 0 < g)
    (hw : ∀ s, 0 ≤ W s) (i : Fin (runCost 0 (finMask W))) :
    0 < (compiledFleet g T W hg hw i).charge ∧ 0 < (compiledFleet g T W hg hw i).capacity := by
  obtain ⟨s,hs⟩ := greedyWeights_positive W hw i
  have hk : 0 < knot g (s.val+1) := (knot_strict hg) (Nat.zero_lt_succ s.val)
  have hp := (greedyWeights_spec W hw).1 i
  have e := compiledFleet_parameters W hg hw i
  rw [e.1,e.2.2]
  exact ⟨hs.trans_le (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ s)),
    (mul_pos hs hk).trans_le (Finset.single_le_sum (fun j _ =>
      mul_nonneg (hp j) (knot_nonneg hg (j.val+1))) (Finset.mem_univ s))⟩

/-- The actual greedy fleet, with its explicit port and energy parameters,
    admits exactly the same exchange trajectories as the canonical fleet. -/
theorem compiledFleet_inputs {g : ℝ} {T : ℕ} (hT : 0 < T) (hg : 0 < g) (hh : g ≤ 1/2)
    (W : Fin T → ℝ) (hw : ∀ s, 0 ≤ W s) :
    inputs g T (compiledFleet g T W hg hw) = inputs g T (canonical g hg W hw) := by
  have h := greedyWeights_spec W hw
  apply compiled_inputs_eq hT hg hh (greedyWeights W) h.1 _ W hw (fun s => (h.2.2 s).symm)
  intro i
  obtain ⟨j,_,hj⟩ := h.2.1 i
  exact ⟨j,hj⟩

#print axioms compiledFleet_length
#print axioms compiledFleet_positive
#print axioms compiledFleet_inputs
end
end StorageFleet
