import Lean

/-!
  Minimum device count on the ordered critical capacities.
  A Boolean list records which canonical weights are positive. A nonempty
  device support is one slot or two consecutive slots. Competing supports may
  overlap. Slot indices in this file start at zero.
-/
namespace StorageMinimum

structure Tile where
  start : Nat
  pair : Bool
  deriving DecidableEq, Repr

def Tile.Hits (d : Tile) (i : Nat) : Prop :=
  i = d.start ∨ d.pair = true ∧ i = d.start + 1

def Covered (ds : List Tile) (i : Nat) : Prop :=
  ∃ d, d ∈ ds ∧ d.Hits i

def Positive (start : Nat) : List Bool → Nat → Prop
  | [], _ => False
  | b :: bs, i => (b = true ∧ i = start) ∨ Positive (start+1) bs i

def Exact (start : Nat) (bs : List Bool) (ds : List Tile) : Prop :=
  ∀ i, Positive start bs i ↔ Covered ds i

def maskFrom (bit : Nat → Bool) (s : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => bit s :: maskFrom bit (s+1) n

private theorem maskFrom_spec (bit : Nat → Bool) (s n i : Nat) :
    Positive s (maskFrom bit s n) i ↔ s ≤ i ∧ i < s+n ∧ bit i = true := by
  induction n generalizing s with
  | zero =>
    simp only [maskFrom, Positive, Nat.add_zero]
    constructor
    · intro h; cases h
    · rintro ⟨ha, hb, _⟩; omega
  | succ n ih =>
    simp only [maskFrom, Positive, ih]
    constructor
    · rintro (⟨hb, rfl⟩ | ⟨ha, hh, hb⟩)
      · exact ⟨Nat.le_refl _, by omega, hb⟩
      · exact ⟨by omega, by omega, hb⟩
    · rintro ⟨ha, hh, hb⟩
      by_cases e : i = s
      · subst i
        exact Or.inl ⟨hb, rfl⟩
      · exact Or.inr ⟨by omega, by omega, hb⟩

def finMask {T : Nat} {α : Type} [OfNat α 0] [DecidableEq α] (w : Fin T → α) :
    List Bool :=
  maskFrom (fun i => if hi : i < T then decide (w ⟨i, hi⟩ ≠ 0) else false) 0 T

theorem finMask_spec {T : Nat} {α : Type} [OfNat α 0] [DecidableEq α]
    (w : Fin T → α) (i : Nat) :
    Positive 0 (finMask w) i ↔ ∃ hi : i < T, w ⟨i, hi⟩ ≠ 0 := by
  rw [finMask, maskFrom_spec]
  by_cases hi : i < T
  · simp only [Nat.zero_le, Nat.zero_add, hi, dite_true, decide_eq_true_eq, true_and]
    exact ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩
  · constructor
    · rintro ⟨_, h, _⟩
      exact False.elim (hi (by simpa using h))
    · rintro ⟨h, _⟩
      exact False.elim (hi h)

private theorem maskFrom_length (bit : Nat → Bool) (s n : Nat) :
    (maskFrom bit s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [maskFrom, ih]

theorem finMask_length {T : Nat} {α : Type} [OfNat α 0] [DecidableEq α]
    (w : Fin T → α) : (finMask w).length = T := maskFrom_length _ _ _

/-- A positive slot consumes the next slot precisely when it too is positive. -/
def greedy (start : Nat) : List Bool → List Tile
  | [] => []
  | false :: bs => greedy (start+1) bs
  | [true] => [⟨start, false⟩]
  | true :: b :: bs => ⟨start, b⟩ :: greedy (start+2) bs

private theorem covered_cons (d : Tile) (ds : List Tile) (i : Nat) :
    Covered (d :: ds) i ↔ d.Hits i ∨ Covered ds i := by
  simp [Covered, List.mem_cons, or_and_right, exists_or]

private theorem positive_ge (s : Nat) (bs : List Bool) (i : Nat)
    (hi : Positive s bs i) : s ≤ i := by
  induction bs generalizing s with
  | nil => cases hi
  | cons b bs ih =>
    rcases hi with ⟨_, rfl⟩ | h
    · exact Nat.le_refl _
    · have := ih (s+1) h
      omega

theorem greedy_exact (s : Nat) (bs : List Bool) : Exact s bs (greedy s bs) := by
  match bs with
  | [] => simp [Exact, Positive, Covered, greedy]
  | false :: bs => simpa [Exact, Positive, greedy] using greedy_exact (s+1) bs
  | [true] => simp [Exact, Positive, Covered, greedy, Tile.Hits]
  | true :: b :: bs =>
    intro i
    rw [greedy, covered_cons, ← greedy_exact (s+2) bs i]
    simp [Positive, Tile.Hits, or_assoc, Nat.add_assoc]

private theorem mem_append_iff {α : Type} (e : α) (xs ys : List α) :
    e ∈ xs ++ ys ↔ e ∈ xs ∨ e ∈ ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.mem_cons, ih, or_assoc]

private theorem split_at_member {α : Type} (d : α) (ds : List α)
    (hd : d ∈ ds) : ∃ xs ys, ds = xs ++ d :: ys := by
  induction ds with
  | nil => cases hd
  | cons e es ih =>
    rcases List.mem_cons.mp hd with h | h
    · subst e
      exact ⟨[], es, rfl⟩
    · obtain ⟨xs, ys, rfl⟩ := ih h
      exact ⟨e::xs, ys, rfl⟩

/-- A covering tile can be removed from the competition once its two possible
    positions have been left behind. The remaining tiles can still overlap. -/
private theorem drop_one (ds : List Tile) (s : Nat) (hc : Covered ds s) :
    ∃ rest : List Tile, ds.length = rest.length + 1 ∧
      ∀ i, s+2 ≤ i → Covered ds i → Covered rest i := by
  obtain ⟨d, hd, hds⟩ := hc
  obtain ⟨xs, ys, rfl⟩ := split_at_member d ds hd
  refine ⟨xs ++ ys, by simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm], ?_⟩
  intro i hi cover
  obtain ⟨e, he, hei⟩ := cover
  refine ⟨e, ?_, hei⟩
  simp only [mem_append_iff, List.mem_cons] at he ⊢
  rcases he with h | rfl | h
  · exact Or.inl h
  · rcases hds with h | ⟨_, h⟩ <;> rcases hei with g | ⟨_, g⟩ <;> omega
  · exact Or.inr h

/-- Even a competing cover allowed to include unused slots cannot be shorter. -/
theorem greedy_lower (s : Nat) (bs : List Bool) (ds : List Tile)
    (hc : ∀ i, Positive s bs i → Covered ds i) :
    (greedy s bs).length ≤ ds.length := by
  match bs with
  | [] => simp [greedy]
  | false :: bs =>
    exact greedy_lower (s+1) bs ds (fun i h => hc i (Or.inr h))
  | [true] =>
    obtain ⟨rest, hlen, _⟩ := drop_one ds s (hc s (Or.inl ⟨rfl, rfl⟩))
    simp [greedy, hlen]
  | true :: b :: bs =>
    obtain ⟨rest, hlen, keep⟩ := drop_one ds s (hc s (Or.inl ⟨rfl, rfl⟩))
    have bound := greedy_lower (s+2) bs rest (fun i h =>
      keep i (positive_ge _ _ _ h) (hc i (Or.inr (Or.inr h))))
    simpa [greedy, hlen] using Nat.succ_le_succ bound

/-- Close each maximal positive run, contributing the ceiling of half its length. -/
def runCost (openLength : Nat) : List Bool → Nat
  | [] => (openLength+1)/2
  | true :: bs => runCost (openLength+1) bs
  | false :: bs => (openLength+1)/2 + runCost 0 bs

private theorem runCost_add_two (a : Nat) (bs : List Bool) :
    runCost (a+2) bs = runCost a bs + 1 := by
  induction bs generalizing a with
  | nil => simp only [runCost]; omega
  | cons b bs ih =>
    cases b with
    | false => simp only [runCost]; omega
    | true => exact ih (a+1)

theorem greedy_run_formula (s : Nat) (bs : List Bool) :
    (greedy s bs).length = runCost 0 bs := by
  match bs with
  | [] => rfl
  | false :: bs => simpa [greedy, runCost] using greedy_run_formula (s+1) bs
  | [true] => rfl
  | true :: b :: bs =>
    cases b <;> simp [greedy, runCost, greedy_run_formula (s+2) bs, runCost_add_two,
      Nat.add_comm]

theorem minimum_run_formula (s : Nat) (bs : List Bool) :
    (∃ ds : List Tile, Exact s bs ds ∧ ds.length = runCost 0 bs) ∧
    ∀ ds : List Tile, Exact s bs ds → runCost 0 bs ≤ ds.length := by
  constructor
  · exact ⟨greedy s bs, greedy_exact s bs, greedy_run_formula s bs⟩
  · intro ds h
    rw [← greedy_run_formula s bs]
    exact greedy_lower s bs ds (fun i => (h i).mp)

theorem greedy_horizon_bound (s : Nat) (bs : List Bool) :
    (greedy s bs).length ≤ (bs.length+1)/2 := by
  match bs with
  | [] => simp [greedy]
  | false :: bs =>
    have h := greedy_horizon_bound (s+1) bs
    simp only [greedy, List.length_cons]
    omega
  | [true] => simp [greedy]
  | true :: b :: bs =>
    have h := greedy_horizon_bound (s+2) bs
    simp only [greedy, List.length_cons]
    omega

theorem fixed_fleet_upper (s : Nat) (bs : List Bool) (original : List Tile)
    (h : Exact s bs original) :
    (greedy s bs).length ≤ min original.length ((bs.length+1)/2) :=
  Nat.le_min.mpr ⟨greedy_lower s bs original (fun i => (h i).mp),
    greedy_horizon_bound s bs⟩

/-- k isolated positive slots followed by z unused slots. -/
def spikes : Nat → Nat → List Bool
  | 0, z => List.replicate z false
  | 1, z => true :: List.replicate z false
  | k+2, z => true :: false :: spikes (k+1) z

theorem spikes_length (k z : Nat) :
    (spikes k z).length = 2*k - 1 + z := by
  match k with
  | 0 => simp [spikes]
  | 1 => simp [spikes, Nat.add_comm]
  | k+2 =>
    simp only [spikes, List.length_cons, spikes_length (k+1) z]
    omega

private theorem greedy_zeros (s z : Nat) :
    greedy s (List.replicate z false) = [] := by
  induction z generalizing s with
  | zero => rfl
  | succ _ ih => exact ih (s+1)

theorem spikes_cost (s k z : Nat) : (greedy s (spikes k z)).length = k := by
  match k with
  | 0 => simp [spikes, greedy_zeros]
  | 1 =>
    cases z with
    | zero => rfl
    | succ z => simp [spikes, List.replicate, greedy, greedy_zeros]
  | k+2 =>
    simp [spikes, greedy, spikes_cost (s+2) (k+1) z]

private theorem repeat_existing (d : Tile) (ds : List Tile) (z : Nat)
    (hd : d ∈ ds) (i : Nat) :
    Covered (List.replicate z d ++ ds) i ↔ Covered ds i := by
  induction z with
  | zero => rfl
  | succ z ih =>
    change Covered (d :: (List.replicate z d ++ ds)) i ↔ _
    rw [covered_cons, ih]
    exact ⟨fun h => h.elim (fun hi => ⟨d, hd, hi⟩) id, Or.inr⟩

/-- For positive n,T the stated worst-case bound is attained by an actual
    support pattern with exactly n original supports. Extra originals may be
    positive copies at an existing slot; the support is then unchanged. -/
theorem fixed_fleet_sharp (n T : Nat) (hn : 0 < n) (hT : 0 < T) :
    ∃ (bs : List Bool) (original : List Tile),
      bs.length = T ∧ original.length = n ∧ Exact 0 bs original ∧
      (greedy 0 bs).length = min n ((T+1)/2) := by
  let k := min n ((T+1)/2)
  have hk : 0 < k := Nat.lt_min.mpr ⟨hn, by omega⟩
  have hkn : k ≤ n := Nat.min_le_left _ _
  have hkT : k ≤ (T+1)/2 := Nat.min_le_right _ _
  let z := T - (2*k - 1)
  let bs := spikes k z
  let ds := greedy 0 bs
  have hlen : bs.length = T := by
    change (spikes k z).length = T
    rw [spikes_length]
    dsimp [z]
    omega
  have hds : ds.length = k := spikes_cost _ _ _
  have hex : ∃ d, d ∈ ds := by
    cases eq : ds with
    | nil => rw [eq] at hds; simp at hds; omega
    | cons d rest => exact ⟨d, by simp⟩
  obtain ⟨d, hd⟩ := hex
  refine ⟨bs, List.replicate (n-k) d ++ ds, hlen, ?_, ?_, hds⟩
  · simp only [List.length_append, List.length_replicate, hds]
    omega
  · intro i
    exact (greedy_exact 0 bs i).trans (repeat_existing d ds (n-k) hd i).symm

/-- A candidate contributes arbitrary magnitudes inside its window, with zero
    outside it. The lower bound only needs this necessary condition. -/
structure Contribution (α : Type) [OfNat α 0] where
  window : Tile
  weight : Nat → α
  support : ∀ i, weight i ≠ 0 → window.Hits i

def aggregate {α : Type} [OfNat α 0] [Add α] :
    List (Contribution α) → Nat → α
  | [], _ => 0
  | d :: ds, i => d.weight i + aggregate ds i

private instance (d : Tile) (i : Nat) : Decidable (d.Hits i) := by
  unfold Tile.Hits
  infer_instance

private instance positiveDecidable (s : Nat) (bs : List Bool) (i : Nat) :
    Decidable (Positive s bs i) := by
  match bs with
  | [] => exact isFalse id
  | b :: bs =>
    change Decidable ((b = true ∧ i = s) ∨ Positive (s+1) bs i)
    let _ := positiveDecidable (s+1) bs i
    infer_instance

def restrictWeight {α : Type} [OfNat α 0] (w : Nat → α) (d : Tile) : Contribution α where
  window := d
  weight := fun i => if d.Hits i then w i else 0
  support := by
    intro i h
    by_cases hi : d.Hits i
    · exact hi
    · simp [hi] at h

private theorem split_weight {α : Type} [OfNat α 0] [Add α]
    (leftId : ∀ x : α, 0+x=x) (rightId : ∀ x : α, x+0=x)
    (x : α) (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    (hr : r ↔ p ∨ q) (disjoint : p → q → False) :
    (if p then x else 0) + (if q then x else 0) = (if r then x else 0) := by
  by_cases hp : p
  · have hq : ¬ q := disjoint hp
    simp [hp, hq, hr.mpr (.inl hp), rightId]
  · by_cases hq : q
    · simp [hp, hq, hr.mpr (.inr hq), leftId]
    · have hh : ¬ r := fun h => (hr.mp h).elim hp hq
      simp [hp, hq, hh, leftId]

theorem greedy_magnitudes {α : Type} [OfNat α 0] [Add α]
    (leftId : ∀ x : α, 0+x=x) (rightId : ∀ x : α, x+0=x)
    (w : Nat → α) (s : Nat) (bs : List Bool) (i : Nat) :
    aggregate ((greedy s bs).map (restrictWeight w)) i =
      if Positive s bs i then w i else 0 := by
  match bs with
  | [] => simp [greedy, aggregate, Positive]
  | false :: bs =>
    simpa [greedy, Positive] using greedy_magnitudes leftId rightId w (s+1) bs i
  | [true] => simp [greedy, aggregate, restrictWeight, Tile.Hits, Positive, rightId]
  | true :: b :: bs =>
    simp only [greedy, List.map_cons, aggregate, restrictWeight,
      greedy_magnitudes leftId rightId w (s+2) bs i]
    apply split_weight leftId rightId
    · simp [Tile.Hits, Positive, or_assoc, Nat.add_assoc]
    · intro h htail
      have hge := positive_ge _ _ _ htail
      rcases h with ha | ⟨_, ha⟩ <;> simp only at ha <;> omega

private theorem covered_of_weight {α : Type} [OfNat α 0] [Add α]
    (hzero : (0 : α)+0=0) (ds : List (Contribution α)) (i : Nat) :
    aggregate ds i ≠ 0 → Covered (ds.map Contribution.window) i := by
  induction ds with
  | nil => simp [aggregate]
  | cons d ds ih =>
    intro h
    rw [List.map_cons, covered_cons]
    by_cases hd : d.weight i = 0
    · apply Or.inr
      apply ih
      intro hz
      exact h (by simp [aggregate, hd, hz, hzero])
    · exact Or.inl (d.support i hd)

/-- Minimum for the magnitudes themselves. The witness gives each of its tiles
    the original weights on its own slots. This theorem applies, for example,
    with nonnegative real weights and their ordinary addition. -/
theorem weighted_minimum {α : Type} [OfNat α 0] [Add α]
    (leftId : ∀ x : α, 0+x=x) (rightId : ∀ x : α, x+0=x)
    (w : Nat → α) (s : Nat) (bs : List Bool)
    (mask : ∀ i, Positive s bs i ↔ w i ≠ 0) :
    (∃ ds : List (Contribution α), aggregate ds = w ∧ ds.length = runCost 0 bs) ∧
    ∀ ds : List (Contribution α), aggregate ds = w → runCost 0 bs ≤ ds.length := by
  constructor
  · refine ⟨(greedy s bs).map (restrictWeight w), ?_, ?_⟩
    · funext i
      rw [greedy_magnitudes leftId rightId w]
      by_cases hi : w i = 0
      · simp [hi]
      · simp [(mask i).mpr hi]
    · simp [greedy_run_formula]
  · intro ds h
    rw [← greedy_run_formula s bs]
    have cover : ∀ i, Positive s bs i → Covered (ds.map Contribution.window) i := by
      intro i hi
      apply covered_of_weight (leftId 0)
      rw [h]
      exact (mask i).mp hi
    simpa using greedy_lower s bs _ cover

#print axioms greedy_exact
#print axioms minimum_run_formula
#print axioms fixed_fleet_upper
#print axioms fixed_fleet_sharp
#print axioms weighted_minimum
end StorageMinimum
