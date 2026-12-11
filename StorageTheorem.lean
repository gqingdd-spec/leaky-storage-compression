import Critical
import GreedyFleet
import FastWeights
import LowerBound

/-! The exact minimum for each symmetric source fleet, and the sharp maximum
of that minimum at fixed fleet size and horizon. All models below expose their
actual feasible net-input trajectories; competitors may start charged. -/
namespace StorageTheorem
open StorageIdentification StorageMinimum
open scoped BigOperators
noncomputable section

abbrev Symmetric {n : ℕ} (f : Fin n → Device) : Prop :=
  ∀ i, (f i).discharge = (f i).charge

/-- Counts attainable by equivalent fleets with independent, constant, possibly
    asymmetric ports and arbitrary admissible initial inventory. -/
def counts {n : ℕ} (g : ℝ) (T : ℕ) (src : Fin n → Device) : Set ℕ :=
  {m | ∃ (d : Fin m → Device) (s : Fin m → ℝ),
    (∀ i, 0 ≤ s i ∧ s i ≤ (d i).capacity) ∧
    StorageReset.inputsFrom g T d s = inputs g T src}

private theorem empty_mem {m n T : ℕ} {g : ℝ} {src : Fin n → Device}
    {d : Fin m → Device} (he : inputs g T d = inputs g T src) :
    m ∈ counts g T src :=
  ⟨d,fun _ => 0,fun i => ⟨le_rfl,(d i).capacity_nonneg⟩,he⟩

/-- Every concrete fleet has identifiable canonical weights. Pairing its
    positive runs gives the least possible count, realized by an empty
    symmetric fleet even when the minimum ranges over charged competitors. -/
theorem instance_minimum {T n : ℕ} {g : ℝ} (hT : 0 < T) (hg : 0 < g)
    (hh : g ≤ 1/2) (src : Fin n → Device) (hs : Symmetric src) :
    ∃ W : Fin T → ℝ, ∃ hw : ∀ i, 0 ≤ W i,
      inputs g T src = inputs g T (canonical g hg W hw) ∧
      IsLeast (counts g T src) (runCost 0 (finMask W)) ∧
      ∃ d : Fin (runCost 0 (finMask W)) → Device, Symmetric d ∧
        inputs g T d = inputs g T src := by
  have hg1 : g < 1 := by linarith
  obtain ⟨W, hw, hcan⟩ := StorageFleet.source_canonical hT hg hh src hs
  obtain ⟨P,hp,hl,htotal⟩ := greedy_matrix W hw
  obtain ⟨d,hd,hre⟩ := StorageFleet.realize_local_decomposition hT hg hh P hp
    (fun i => ⟨_,(hl i).choose_spec.2⟩) W hw (fun s => (htotal s).symm)
  have he := hre.trans hcan.symm
  refine ⟨W,hw,hcan,⟨empty_mem he,?_⟩,d,hd,he⟩
  have sample (k : ℕ) (hk : k ≤ T) : samples T (knot g) W k = ∑ i, peak g (src i) k :=
    (canonical_peak hg W hw k).symm.trans
      (StorageLowerBound.observations_of_equivalence hg hg1.le _ _ hcan.symm hk)
  rintro m ⟨f,s,hs0,eqv⟩
  exact StorageLowerBound.arbitrary_initial_run_lower hT hg hg1 src hs W sample f s hs0 eqv

def minima (g : ℝ) (T n : ℕ) : Set ℕ :=
  {k | ∃ src : Fin n → Device, Symmetric src ∧
    (∀ i, 0 < (src i).charge ∧ 0 < (src i).capacity) ∧ IsLeast (counts g T src) k}

/-- A direct formula in the original real capacities and charging powers,
    using the sampled stock maxima. The implementation can compute the same
    weights more economically by locating each individual capacity. -/
def weights {n : ℕ} (g : ℝ) (T : ℕ) (src : Fin n → Device) : Fin T → ℝ :=
  recover T (knot g) (fun k => ∑ i, min (src i).capacity ((src i).charge * knot g k))

theorem minimum_formula {T n : ℕ} {g : ℝ} (hT : 0 < T) (hg : 0 < g)
    (hh : g ≤ 1/2) (src : Fin n → Device) (hs : Symmetric src) :
    IsLeast (counts g T src) (runCost 0 (finMask (weights g T src))) ∧
    ∃ d : Fin (runCost 0 (finMask (weights g T src))) → Device,
      Symmetric d ∧ inputs g T d = inputs g T src := by
  obtain ⟨W, hw, he, hm, hd⟩ := instance_minimum hT hg hh src hs
  have eq : weights g T src = W := funext
    (recover_fleet_weights hg (by linarith) src W hw he)
  rw [eq]
  exact ⟨hm,hd⟩

def number {n : ℕ} (g : ℝ) (T : ℕ) (src : Fin n → Device) : ℕ :=
  runCost 0 (finMask (StorageFast.weights (T := T) g src))

private theorem fast_nonneg {T n : ℕ} {g : ℝ} (hT : 0 < T) (hg : 0 < g)
    (src : Fin n → Device) (s : Fin T) : 0 ≤ StorageFast.weights g src s :=
  Finset.sum_nonneg (fun i _ => (StorageFast.fast_row_correct hg hT (src i)).1 s)

/-- Concrete virtual device parameters from binary location, adjacent
    interpolation, and left-to-right greedy pairing. -/
def compress {T n : ℕ} {g : ℝ} (hT : 0 < T) (hg : 0 < g) (src : Fin n → Device) :
    Fin (number g T src) → Device :=
  StorageFleet.compiledFleet g T (StorageFast.weights g src) hg (fast_nonneg hT hg src)

/-- End-to-end correctness and optimality of the explicit constructor. -/
theorem compress_correct {T n : ℕ} {g : ℝ} (hT : 0 < T) (hg : 0 < g)
    (hh : g ≤ 1/2) (src : Fin n → Device) (hs : Symmetric src) :
    Symmetric (compress hT hg src) ∧
    (∀ i, 0 < (compress hT hg src i).charge ∧ 0 < (compress hT hg src i).capacity) ∧
    inputs g T (compress hT hg src) = inputs g T src ∧
    IsLeast (counts g T src) (number g T src) := by
  obtain ⟨W,hw,hcan,hmin,_⟩ := instance_minimum hT hg hh src hs
  have hW : StorageFast.weights (T := T) g src = W := funext fun s =>
    (StorageFast.weights_recover hT hg src s).trans
      (recover_fleet_weights hg (by linarith) src W hw hcan s)
  refine ⟨fun _ => rfl, StorageFleet.compiledFleet_positive _ hg (fast_nonneg hT hg src), ?_, ?_⟩
  · apply (StorageFleet.compiledFleet_inputs hT hg hh _ (fast_nonneg hT hg src)).trans
    subst W
    exact hcan.symm
  · simpa only [number,hW] using hmin

/-- The exact worst-case minimum, with n fixed in advance. Source devices in
    the extremizing example all have strictly positive power and capacity. -/
theorem sharp_worst_case {T : ℕ} (n : ℕ) {g : ℝ} (hT : 0 < T)
    (hg : 0 < g) (hh : g ≤ 1/2) :
    IsGreatest (minima g T n) (min n ((T+1)/2)) := by
  have bound {k : ℕ} {src : Fin n → Device} (hs : Symmetric src)
      (hk : IsLeast (counts g T src) k) : k ≤ min n ((T+1)/2) := by
    apply Nat.le_min.mpr
    refine ⟨hk.2 (empty_mem (d := src) rfl),?_⟩
    obtain ⟨W,_,_,hmin,_⟩ := instance_minimum hT hg hh src hs
    have eq := hk.unique hmin
    have h := greedy_horizon_bound 0 (finMask W)
    rwa [greedy_run_formula,finMask_length,← eq] at h
  constructor
  · obtain ⟨src,hsrc,hsharp⟩ := StorageLowerBound.sharp_arbitrary_initial hT n hg (by linarith)
    have hs : Symmetric src := fun i => (hsrc i).2.1.trans (hsrc i).1.symm
    obtain ⟨W,_,_,hmin,_⟩ := instance_minimum hT hg hh src hs
    have hle := bound hs hmin
    obtain ⟨d,s,h0,he⟩ := hmin.1
    have eq := Nat.le_antisymm hle (hsharp d s h0 he)
    exact ⟨src,hs,fun i => ⟨by rw [(hsrc i).1]; norm_num,(hsrc i).2.2⟩,eq ▸ hmin⟩
  · rintro k ⟨src,hs,_,hk⟩
    exact bound hs hk

/-- Projection of external dispatch decisions, with all storage dependence
    expressed through the aggregate exchange U. -/
def dispatch {X U : Type*} (P : Set U) (sys : X → U → Prop) : Set X :=
  {x | ∃ u ∈ P, sys x u}

def costs {X U V : Type*} (P : Set U) (sys : X → U → Prop) (f : X → U → V) : Set V :=
  {v | ∃ x u, u ∈ P ∧ sys x u ∧ v = f x u}

theorem dispatch_preserved {X U : Type*} {P Q : Set U} (eqv : P = Q)
    (sys : X → U → Prop) (f : X → U → ℝ) :
    dispatch P sys = dispatch Q sys ∧ costs P sys f = costs Q sys f ∧
      ∀ v, IsLeast (costs P sys f) v ↔ IsLeast (costs Q sys f) v := by
  subst Q; exact ⟨rfl,rfl,fun _ => Iff.rfl⟩

#print axioms instance_minimum
#print axioms minimum_formula
#print axioms compress_correct
#print axioms sharp_worst_case
#print axioms dispatch_preserved
end
end StorageTheorem
