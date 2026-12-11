import Identifiability

/-! Initially nonempty competitors with independent charging and discharging ports.
    Period 1 corresponds to input index 0. -/
namespace StorageReset
open StorageIdentification
open scoped BigOperators
noncomputable section

def Allowed (g : ℝ) (d : Device) (s u : ℝ) : Prop :=
  0 ≤ g*s+u ∧ g*s+u ≤ d.capacity ∧ -d.discharge ≤ u ∧ u ≤ d.charge

def ValidFrom (g : ℝ) (T : ℕ) (d : Device) (s : ℝ) (x : ℕ → ℝ) : Prop :=
  x 0 = s ∧ ∀ k, k < T →
    0 ≤ x (k+1) ∧ x (k+1) ≤ d.capacity ∧
    -d.discharge ≤ x (k+1) - g*x k ∧ x (k+1) - g*x k ≤ d.charge

def inputsFrom {n : ℕ} (g : ℝ) (T : ℕ) (f : Fin n → Device) (s : Fin n → ℝ) :
    Set (ℕ → ℝ) :=
  {U | ∃ x : Fin n → ℕ → ℝ, (∀ i, ValidFrom g T (f i) (s i) (x i)) ∧
    ∀ k, k < T → U k = ∑ i, (x i (k+1) - g*x i k)}

def pairs {n : ℕ} (g : ℝ) (f : Fin n → Device) (s : Fin n → ℝ) :
    Set (ℝ × ℝ) :=
  {P | ∃ u v : Fin n → ℝ, (∀ i, Allowed g (f i) (s i) (u i) ∧
    Allowed g (f i) (g*s i+u i) (v i)) ∧ P.1 = ∑ i, u i ∧ P.2 = ∑ i, v i}

def decay (g s : ℝ) : ℕ → ℝ
  | 0 => s
  | k+1 => g * decay g s k

private theorem decay_bounds {g s E : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hs : 0 ≤ s) (hE : s ≤ E) (k : ℕ) :
    0 ≤ decay g s k ∧ decay g s k ≤ E := by
  induction k with
  | zero => exact ⟨hs, hE⟩
  | succ k ih =>
    exact ⟨mul_nonneg hg ih.1, (mul_le_of_le_one_left ih.1 hg1).trans ih.2⟩

private def extend (g s u v : ℝ) : ℕ → ℝ
  | 0 => s
  | 1 => g*s+u
  | k+2 => decay g (g*(g*s+u)+v) k

private theorem extend_valid {g s u v : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (d : Device) (T : ℕ) (a : Allowed g d s u) (b : Allowed g d (g*s+u) v) :
    ValidFrom g T d s (extend g s u v) := by
  refine ⟨rfl, ?_⟩
  intro k _
  match k with
  | 0 => simpa [extend, Allowed] using a
  | 1 => simpa [extend, decay, Allowed] using b
  | k+2 =>
    have bound := decay_bounds hg hg1 b.1 b.2.1 (k+1)
    exact ⟨bound.1, bound.2, by simp [extend, decay, d.discharge_nonneg],
      by simp [extend, decay, d.charge_nonneg]⟩

/-- Feasible prefixes are exactly the two-coordinate projection of full
    feasible trajectories. An admissible prefix can always be extended by idling. -/
theorem pairs_iff {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) {T : ℕ} (hT : 2 ≤ T)
    {n : ℕ} (f : Fin n → Device) (s : Fin n → ℝ) (P : ℝ × ℝ) :
    P ∈ pairs g f s ↔ ∃ U ∈ inputsFrom g T f s, U 0 = P.1 ∧ U 1 = P.2 := by
  constructor
  · rintro ⟨u, v, h, hu, hv⟩
    let x := fun (i : Fin n) => extend g (s i) (u i) (v i)
    let U := fun k : ℕ => ∑ i, (x i (k+1) - g*x i k)
    refine ⟨U, ⟨x, fun i => extend_valid hg hg1 _ _ (h i).1 (h i).2, fun _ _ => rfl⟩,
      ?_, ?_⟩
    · rw [hu]
      apply Finset.sum_congr rfl
      intro i _
      change g*s i+u i-g*s i = u i
      ring
    · rw [hv]
      apply Finset.sum_congr rfl
      intro i _
      change g*(g*s i+u i)+v i-g*(g*s i+u i) = v i
      ring
  · rintro ⟨U, ⟨x, hx, hU⟩, h0, h1⟩
    let u := fun i => x i 1 - g*x i 0
    let v := fun i => x i 2 - g*x i 1
    refine ⟨u, v, ?_, h0.symm.trans (hU 0 (by omega)), h1.symm.trans (hU 1 (by omega))⟩
    intro i
    have e : g*s i + u i = x i 1 := by simp [u, (hx i).1]
    constructor
    · simpa only [Allowed, e] using (hx i).2 0 (by omega)
    · simpa [Allowed, e, v] using (hx i).2 1 (by omega)

private def high (g : ℝ) (d : Device) (s : ℝ) := min d.charge (d.capacity-g*s)

private theorem high_ok {g s : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) (d : Device)
    (hs : 0 ≤ s) (hE : s ≤ d.capacity) :
    0 ≤ high g d s ∧ Allowed g d s (high g d s) := by
  have hgs := mul_le_of_le_one_left hs hg1
  have hh : 0 ≤ high g d s := le_min d.charge_nonneg (by linarith)
  have cap := min_le_right d.charge (d.capacity-g*s)
  exact ⟨hh, add_nonneg (mul_nonneg hg hs) hh, by dsimp [high]; linarith,
    by linarith [d.discharge_nonneg], min_le_left _ _⟩

private theorem idle_ok {g s : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (d : Device) (hs : 0 ≤ s) (hE : s ≤ d.capacity) : Allowed g d s 0 := by
  simpa [Allowed, d.discharge_nonneg, d.charge_nonneg] using
    And.intro (mul_nonneg hg hs) ((mul_le_of_le_one_left hs hg1).trans hE)

private theorem first_le_high {g s u : ℝ} {d : Device} (a : Allowed g d s u) :
    u ≤ high g d s := le_min a.2.2.2 (by linarith [a.2.1])

private theorem empty_first_nonneg {n : ℕ} {g : ℝ} {f : Fin n → Device}
    {P : ℝ × ℝ} (h : P ∈ pairs g f (fun _ => 0)) : 0 ≤ P.1 := by
  obtain ⟨u, v, a, hu, _⟩ := h
  rw [hu]
  exact Finset.sum_nonneg (fun i _ => by simpa using (a i).1.1)

private theorem maximal_first {n : ℕ} {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (f : Fin n → Device) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (f i).capacity) :
    (∑ i, high g (f i) (s i), 0) ∈ pairs g f s := by
  refine ⟨_, fun _ => 0, ?_, rfl, by simp⟩
  intro i
  have a := (high_ok hg hg1 _ (hs i).1 (hs i).2).2
  exact ⟨a, idle_ok hg hg1 _ a.1 a.2.1⟩

private theorem sum_first_le {n : ℕ} {g : ℝ} {f : Fin n → Device} {s : Fin n → ℝ}
    {P : ℝ × ℝ} (h : P ∈ pairs g f s) : P.1 ≤ ∑ i, high g (f i) (s i) := by
  obtain ⟨u, v, a, hu, _⟩ := h
  rw [hu]
  exact Finset.sum_le_sum (fun i _ => first_le_high (a i).1)

private theorem empty_reset {n : ℕ} {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (f : Fin n → Device) (sym : ∀ i, (f i).discharge = (f i).charge) :
    (∑ i, high g (f i) 0, -(g * ∑ i, high g (f i) 0)) ∈ pairs g f (fun _ => 0) := by
  let u := fun i => high g (f i) 0
  refine ⟨u, fun i => -(g*u i), ?_, rfl, by simp [u, Finset.mul_sum]⟩
  intro i
  obtain ⟨hu, ha⟩ := high_ok hg hg1 (f i) (le_refl 0) (f i).capacity_nonneg
  have hu' : g*u i ≤ (f i).charge := (mul_le_of_le_one_left hu hg1).trans ha.2.2.2
  refine ⟨ha, ?_⟩
  simp only [Allowed, mul_zero, zero_add, add_right_neg, le_refl, true_and]
  exact ⟨(f i).capacity_nonneg, by linarith [sym i], by linarith [mul_nonneg hg hu, (f i).charge_nonneg]⟩

/-- If a nonempty candidate has a discharge port, it could discharge in the
    first period. This contradicts equality to an initially empty source. -/
private theorem no_discharge {n m : ℕ} {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (f : Fin n → Device) (d : Fin m → Device) (s : Fin m → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (d i).capacity)
    (eqv : pairs g d s = pairs g f (fun _ => 0)) :
    ∀ i, 0 < s i → (d i).discharge = 0 := by
  let lo := fun i => max (-(d i).discharge) (-(g*s i))
  have hn (i) : lo i ≤ 0 := max_le (neg_nonpos.mpr (d i).discharge_nonneg)
    (neg_nonpos.mpr (mul_nonneg hg.le (hs i).1))
  have ha (i) : Allowed g (d i) (s i) (lo i) := by
    have h1 := le_max_right (-(d i).discharge) (-(g*s i))
    have h2 := (mul_le_of_le_one_left (hs i).1 hg1).trans (hs i).2
    exact ⟨by dsimp [lo]; linarith, by linarith [hn i], le_max_left _ _, (hn i).trans (d i).charge_nonneg⟩
  have hp : (∑ i, lo i, 0) ∈ pairs g d s := by
    refine ⟨lo, fun _ => 0, ?_, rfl, by simp⟩
    exact fun i => ⟨ha i, idle_ok hg.le hg1 _ (ha i).1 (ha i).2.1⟩
  rw [eqv] at hp
  have hsum : (∑ i, lo i) = 0 :=
    le_antisymm (Finset.sum_nonpos fun i _ => hn i) (empty_first_nonneg hp)
  have allzero := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hn i).mp hsum
  intro i hi
  by_contra h
  have hh := lt_of_le_of_ne (d i).discharge_nonneg (Ne.symm h)
  have hl : lo i < 0 := max_lt (neg_lt_zero.mpr hh) (neg_lt_zero.mpr (mul_pos hg hi))
  exact (ne_of_lt hl) (allzero i (Finset.mem_univ _))

theorem positive_initial_ports_zero {n m T : ℕ} {g : ℝ}
    (hg : 0 < g) (hg1 : g < 1) (hT : 2 ≤ T)
    (f : Fin n → Device) (sym : ∀ i, (f i).discharge = (f i).charge)
    (d : Fin m → Device) (s : Fin m → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (d i).capacity)
    (eqv : inputsFrom g T d s = inputs g T f) :
    ∀ i, 0 < s i → (d i).charge = 0 ∧ (d i).discharge = 0 := by
  change inputsFrom g T d s = inputsFrom g T f (fun _ => 0) at eqv
  have same : pairs g d s = pairs g f (fun _ => 0) := by
    ext P
    rw [pairs_iff hg.le hg1.le hT, pairs_iff hg.le hg1.le hT, eqv]
  have nod := no_discharge hg hg1.le f d s hs same
  have reset := empty_reset hg.le hg1.le f sym
  rw [← same] at reset
  obtain ⟨u, v, a, hu, hv⟩ := reset
  change (∑ i, high g (f i) 0) = ∑ i, u i at hu
  change -(g * ∑ i, high g (f i) 0) = ∑ i, v i at hv
  have maxp := maximal_first hg.le hg1.le d s hs
  rw [same] at maxp
  have hmax := sum_first_le maxp
  have up (i) := first_le_high (a i).1
  have htotal : (∑ i, u i) = ∑ i, high g (d i) (s i) :=
    le_antisymm (Finset.sum_le_sum fun i _ => up i) (by simpa only [hu] using hmax)
  have allmax := (Finset.sum_eq_sum_iff_of_le fun i _ => up i).mp htotal
  have u_nonneg (i) : 0 ≤ u i := by
    rw [allmax i (Finset.mem_univ _)]
    exact (high_ok hg.le hg1.le _ (hs i).1 (hs i).2).1
  have balance (i) : 0 ≤ g*u i+v i := by
    by_cases hsi : s i = 0
    · simpa [hsi] using (a i).2.1
    · have hdis := nod i (lt_of_le_of_ne (hs i).1 (Ne.symm hsi))
      have hpos : 0 ≤ v i := by simpa [hdis] using (a i).2.2.2.1
      exact add_nonneg (mul_nonneg hg.le (u_nonneg i)) hpos
  have hzero : (∑ i, (g*u i + v i)) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hu, ← hv]
    simp
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => balance i).mp hzero
  intro i hi
  have hdis := nod i hi
  refine ⟨?_, hdis⟩
  by_contra hq
  have hpos : 0 < (d i).charge := lt_of_le_of_ne (d i).charge_nonneg (Ne.symm hq)
  have hroom := (mul_lt_of_lt_one_left hi hg1).trans_le (hs i).2
  have hcharge : 0 < u i := by
    rw [allmax i (Finset.mem_univ _)]
    exact lt_min hpos (sub_pos.mpr hroom)
  have hvpos : 0 ≤ v i := by simpa [hdis] using (a i).2.2.2.1
  linarith [mul_pos hg hcharge, each i (Finset.mem_univ _)]

private theorem change_dead_one_way {m T : ℕ} {g : ℝ}
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (d : Fin m → Device) (s z : Fin m → ℝ)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ (d i).capacity)
    (h : ∀ i, s i = z i ∨ (d i).charge = 0 ∧ (d i).discharge = 0) :
    inputsFrom g T d s ⊆ inputsFrom g T d z := by
  rintro U ⟨x, hx, hU⟩
  let y := fun i => if s i = z i then x i else decay g (z i)
  refine ⟨y, ?_, ?_⟩
  · intro i
    by_cases eqi : s i = z i
    · simpa [y, eqi] using hx i
    · have hd := (h i).resolve_left eqi
      have dy : y i = decay g (z i) := if_neg eqi
      rw [dy]
      refine ⟨rfl, ?_⟩
      intro k _
      obtain ⟨hn, hc⟩ := decay_bounds hg hg1 (hz i).1 (hz i).2 (k+1)
      exact ⟨hn, hc, by simp [decay, hd.2], by simp [decay, hd.1]⟩
  · intro k hk
    rw [hU k hk]
    apply Finset.sum_congr rfl
    intro i _
    by_cases eqi : s i = z i
    · simp [y, eqi]
    · obtain ⟨hc, hd⟩ := (h i).resolve_left eqi
      have bounds := (hx i).2 k hk
      have zero : x i (k+1) - g*x i k = 0 := by
        have lo := bounds.2.2.1
        have hi := bounds.2.2.2
        rw [hc] at hi
        rw [hd] at lo
        linarith
      simp [y, eqi, decay, zero]

/-- In an exactly equivalent competitor every positive start belongs to a
    device with both ports zero, so setting every start to zero preserves the
    *whole* set of aggregate exchanges, for all periods of the horizon. -/
theorem erase_initial_inventory {n m T : ℕ} {g : ℝ}
    (hg : 0 < g) (hg1 : g < 1) (hT : 2 ≤ T)
    (f : Fin n → Device) (sym : ∀ i, (f i).discharge = (f i).charge)
    (d : Fin m → Device) (s : Fin m → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (d i).capacity)
    (eqv : inputsFrom g T d s = inputs g T f) :
    inputsFrom g T d s = inputs g T d := by
  have inactive := positive_initial_ports_zero hg hg1 hT f sym d s hs eqv
  have h (i) : s i = 0 ∨ (d i).charge = 0 ∧ (d i).discharge = 0 := by
    by_cases he : s i = 0
    · exact Or.inl he
    · exact Or.inr (inactive i (lt_of_le_of_ne (hs i).1 (Ne.symm he)))
  change inputsFrom g T d s = inputsFrom g T d (fun _ => 0)
  apply Set.Subset.antisymm
  · exact change_dead_one_way hg.le hg1.le d _ _ (fun i => ⟨le_refl _, (d i).capacity_nonneg⟩) h
  · exact change_dead_one_way hg.le hg1.le d _ _ hs (fun i => (h i).imp Eq.symm id)

#print axioms pairs_iff
#print axioms positive_initial_ports_zero
#print axioms erase_initial_inventory
end
end StorageReset
