import Identifiability
import Minimum
import Reset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Card

/-! Lower bounds against all initially empty competitors in the device model.
    Count indices start at zero, so isolated indices 0,2,4,... are knots 1,3,5,... . -/
namespace StorageLowerBound
open StorageIdentification StorageMinimum
open scoped BigOperators
noncomputable section

theorem decomposition_of_observations {n T : ℕ} (hT : 0 < T) {γ : ℝ} (hg : 0 < γ)
    (W : Fin T → ℝ) (fleet : Fin n → Device)
    (h : ∀ k, k ≤ T → samples T (knot γ) W k = ∑ i, peak γ (fleet i) k) :
    ∃ P : Fin n → Fin T → ℝ,
      (∀ i, ∃ j, j < T ∧ ∀ s : Fin T, P i s ≠ 0 → s.val+1 = j ∨ s.val+1 = j+1) ∧
      ∀ s, W s = ∑ i, P i s := by
  classical
  choose P _ hlocal hpeak using fun i => one_device_weights hT hg (fleet i)
  refine ⟨P, hlocal, ?_⟩
  have eq : W = fun s => ∑ i, P i s := by
    apply samples_identify_weights (knot_strict hg)
    intro k hk
    rw [h k hk, samples_sum]
    exact Finset.sum_congr rfl (fun i _ => hpeak i k hk)
  exact fun s => congrFun eq s

theorem observations_of_equivalence {m n T : ℕ} {γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1)
    (src : Fin m → Device) (fleet : Fin n → Device)
    (eqv : inputs γ T src = inputs γ T fleet) {k : ℕ} (hk : k ≤ T) :
    (∑ i, peak γ (src i) k) = ∑ i, peak γ (fleet i) k := by
  have hs := peak_isGreatest hg hg1 T src hk
  rw [eqv] at hs
  exact hs.unique (peak_isGreatest hg hg1 T fleet hk)

private theorem hits_piece {n T : ℕ} {P : Fin n → Fin T → ℝ} {W : Fin T → ℝ}
    (total : ∀ s, W s = ∑ i, P i s) (s : Fin T) (hs : W s ≠ 0) :
    ∃ i, P i s ≠ 0 := by
  by_contra! hz
  exact hs (by simp [total s, hz])

/-- The run formula bounds every trajectory-equivalent replacement fleet. -/
theorem trajectory_run_lower {m n T : ℕ} (hT : 0 < T) {γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1)
    (src : Fin m → Device) (W : Fin T → ℝ)
    (hp : ∀ k, k ≤ T → samples T (knot γ) W k = ∑ i, peak γ (src i) k)
    (fleet : Fin n → Device) (eqv : inputs γ T src = inputs γ T fleet) :
    runCost 0 (finMask W) ≤ n := by
  classical
  obtain ⟨P, hlocal, htotal⟩ := decomposition_of_observations hT hg W fleet
    (fun k hk => (hp k hk).trans (observations_of_equivalence hg hg1 src fleet eqv hk))
  choose j _ hj using hlocal
  let tile := fun i : Fin n => (⟨j i - 1, true⟩ : Tile)
  let ds := List.ofFn tile
  have cover : ∀ s, Positive 0 (finMask W) s → Covered ds s := by
    intro s hs
    obtain ⟨hsT, hw⟩ := (finMask_spec W s).mp hs
    obtain ⟨i, hi⟩ := hits_piece htotal ⟨s, hsT⟩ hw
    have h := hj i ⟨s, hsT⟩ hi
    change s+1 = j i ∨ s+1 = j i + 1 at h
    refine ⟨tile i, (List.mem_ofFn _ _).mpr ⟨i, rfl⟩, ?_⟩
    change s = j i - 1 ∨ true = true ∧ s = j i - 1 + 1
    rcases h with ha | hb
    · exact Or.inl (by omega)
    · by_cases hz : j i = 0
      · exact Or.inl (by omega)
      · exact Or.inr ⟨rfl, by omega⟩
  rw [← greedy_run_formula 0 (finMask W)]
  simpa only [ds, List.length_ofFn] using greedy_lower 0 (finMask W) ds cover

/-- Populate the first m separated slots, and place every extra original device
    at the first slot. Every device has port one and positive capacity. -/
private def slot {n T m : ℕ} (hT : 0 < T) (hm : m ≤ (T+1)/2) (i : Fin n) : Fin T :=
  if h : i.val < m then ⟨2*i.val, by omega⟩ else ⟨0, hT⟩

private def one (γ : ℝ) (hg : 0 < γ) {T : ℕ} (s : Fin T) : Device where
  capacity := knot γ (s.val+1)
  charge := 1
  discharge := 1
  capacity_nonneg := knot_nonneg hg _
  charge_nonneg := zero_le_one
  discharge_nonneg := zero_le_one

/-- An explicit real fleet of exactly n positive, symmetric devices attaining
    the worst-case lower bound against arbitrary empty asymmetric competitors. -/
theorem sharp_fleet {T : ℕ} (hT : 0 < T) (n : ℕ) {γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1) :
    ∃ src : Fin n → Device,
      (∀ i, (src i).charge = 1 ∧ (src i).discharge = 1 ∧ 0 < (src i).capacity) ∧
      ∀ {c : ℕ} (competitor : Fin c → Device),
        inputs γ T src = inputs γ T competitor → min n ((T+1)/2) ≤ c := by
  classical
  let m := min n ((T+1)/2)
  have hmn : m ≤ n := Nat.min_le_left _ _
  have hmt : m ≤ (T+1)/2 := Nat.min_le_right _ _
  let s := fun (i : Fin n) => slot (m:=m) hT hmt i
  let src := fun i => one γ hg (s i)
  let W := fun (t : Fin T) => ∑ i : Fin n, atom T ((s i).val+1) 1 t
  have observation (k : ℕ) :
      samples T (knot γ) W k = ∑ i, peak γ (src i) k := by
    change samples T (knot γ) (fun t => ∑ i, atom T ((s i).val+1) 1 t) k = _
    rw [samples_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [atom_samples (Nat.succ_le.mpr (s i).isLt) hg]
    simp [src, one, peak, min_comm]
  refine ⟨src, ?_, ?_⟩
  · intro i
    exact ⟨rfl, rfl, knot_strict hg (Nat.zero_lt_succ (s i).val)⟩
  intro c competitor eqv
  obtain ⟨P, hlocal, htotal⟩ := decomposition_of_observations hT hg W competitor
    (fun k hk => (observation k).trans (observations_of_equivalence hg hg1 src competitor eqv hk))
  let t := fun a : Fin m => (⟨2*a.val, by have := a.isLt; omega⟩ : Fin T)
  have nonzero (a : Fin m) : W (t a) ≠ 0 := by
    let i : Fin n := ⟨a.val, a.isLt.trans_le hmn⟩
    have hsi : s i = t a := by
      apply Fin.ext
      simp [s, i, t, slot, a.isLt]
    have hn (j : Fin n) : 0 ≤ atom T ((s j).val+1) 1 (t a) := by
      unfold atom; split_ifs <;> norm_num
    have hle := Finset.single_le_sum (s := Finset.univ)
      (fun (j : Fin n) _ => hn j) (Finset.mem_univ i)
    have h1 : (1 : ℝ) ≤ W (t a) := by
      simpa only [hsi, atom, if_pos rfl] using hle
    linarith
  choose pick hhit using fun a : Fin m => hits_piece htotal (t a) (nonzero a)
  have inj : Function.Injective pick := by
    intro a b hab
    obtain ⟨j, _, hj⟩ := hlocal (pick a)
    have ha := hj (t a) (hhit a)
    have hb := hj (t b) (hab.symm ▸ hhit b)
    change 2*a.val+1 = j ∨ 2*a.val+1 = j+1 at ha
    change 2*b.val+1 = j ∨ 2*b.val+1 = j+1 at hb
    exact Fin.ext (by rcases ha with h | h <;> rcases hb with g | g <;> omega)
  simpa [m] using Fintype.card_le_of_injective pick inj

/-- Extends the per-fleet lower bound to arbitrary feasible initial stocks.
    When T=1 a nonempty candidate already has at least the horizon bound. -/
theorem arbitrary_initial_run_lower {m n T : ℕ} (hT : 0 < T) {γ : ℝ}
    (hg : 0 < γ) (hg1 : γ < 1) (src : Fin m → Device)
    (sym : ∀ i, (src i).discharge = (src i).charge) (W : Fin T → ℝ)
    (hp : ∀ k, k ≤ T → samples T (knot γ) W k = ∑ i, peak γ (src i) k)
    (fleet : Fin n → Device) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (fleet i).capacity)
    (eqv : StorageReset.inputsFrom γ T fleet s = inputs γ T src) :
    runCost 0 (finMask W) ≤ n := by
  by_cases two : 2 ≤ T
  · have erase := StorageReset.erase_initial_inventory hg hg1 two src sym fleet s hs eqv
    exact trajectory_run_lower hT hg hg1.le src W hp fleet (eqv.symm.trans erase)
  by_cases hn : 0 < n
  · have hb := greedy_horizon_bound 0 (finMask W)
    rw [greedy_run_formula, finMask_length] at hb
    omega
  · have zero : s = fun _ => 0 := by
      funext i; have := i.isLt; omega
    rw [zero] at eqv
    exact trajectory_run_lower hT hg hg1.le src W hp fleet eqv.symm

theorem sharp_arbitrary_initial {T : ℕ} (hT : 0 < T) (n : ℕ) {γ : ℝ}
    (hg : 0 < γ) (hg1 : γ < 1) :
    ∃ src : Fin n → Device,
      (∀ i, (src i).charge = 1 ∧ (src i).discharge = 1 ∧ 0 < (src i).capacity) ∧
      ∀ {c : ℕ} (fleet : Fin c → Device) (s : Fin c → ℝ),
        (∀ i, 0 ≤ s i ∧ s i ≤ (fleet i).capacity) →
        StorageReset.inputsFrom γ T fleet s = inputs γ T src → min n ((T+1)/2) ≤ c := by
  obtain ⟨src, hsrc, hl⟩ := sharp_fleet hT n hg hg1.le
  refine ⟨src, hsrc, ?_⟩
  intro c fleet s hs eqv
  by_cases two : 2 ≤ T
  · have sym (i) := (hsrc i).2.1.trans (hsrc i).1.symm
    have erase := StorageReset.erase_initial_inventory hg hg1 two src sym fleet s hs eqv
    exact hl fleet (eqv.symm.trans erase)
  by_cases hc : 0 < c
  · omega
  · have zero : s = fun _ => 0 := by
      funext i; have := i.isLt; omega
    rw [zero] at eqv
    exact hl fleet eqv.symm

#print axioms arbitrary_initial_run_lower
#print axioms sharp_arbitrary_initial
#print axioms trajectory_run_lower
#print axioms sharp_fleet
end
end StorageLowerBound

