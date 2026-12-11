import Trajectory
import Identifiability

/-! Converting a finite fleet of actual storage devices to and from a matrix
of adjacent knot weights. All equivalences refer to aggregate input trajectories. -/
namespace StorageFleet
open StorageIdentification
open StorageTrajectory (feasible)
open scoped BigOperators
noncomputable section

private theorem knots (g : ℝ) (j : ℕ) : StorageTrajectory.knot g j = knot g j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [StorageTrajectory.knot, knot, ih]

def symmetric (p c : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ c) : Device :=
  ⟨c,p,p,hc,hp,hp⟩

theorem valid_iff {g : ℝ} {T : ℕ} {d : Device} (hs : d.discharge = d.charge)
    (x : ℕ → ℝ) : Valid g T d x ↔ feasible g T d.charge d.capacity x := by
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨h0, ?_, fun t ht => by simpa only [← hs] using (h t ht).2.2⟩
    intro t ht
    cases t with
    | zero => simpa only [h0] using And.intro (le_refl (0 : ℝ)) d.capacity_nonneg
    | succ t => exact ⟨(h t ht).1,(h t ht).2.1⟩
  · rintro ⟨h0,hc,hp⟩
    exact ⟨h0,fun t ht => ⟨(hc _ ht).1,(hc _ ht).2,hs ▸ (hp t ht).1,(hp t ht).2⟩⟩

private theorem congr_prefix {g p c : ℝ} {T : ℕ} {x y : ℕ → ℝ}
    (h : feasible g T p c y) (e : ∀ t, t ≤ T → x t = y t) :
    feasible g T p c x := by
  refine ⟨(e _ (Nat.zero_le _)).trans h.1, fun t ht => e t ht ▸ h.2.1 t ht, ?_⟩
  intro t ht
  rw [e _ ht,e _ ht.le]
  exact h.2.2 t ht

private theorem zero_path {g p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (T : ℕ) :
    feasible g T p c (fun _ => 0) := by
  simp [feasible,hp,hc]

private theorem weighted_iff {g p c : ℝ} {T : ℕ} {x : ℕ → ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) :
    feasible g T p (p*c) x ↔ ∃ y, feasible g T 1 c y ∧ ∀ t, t ≤ T → x t = p*y t := by
  constructor
  · intro h
    by_cases hz : p = 0
    · subst p
      refine ⟨_,zero_path zero_le_one hc T,?_⟩
      intro t ht
      rw [zero_mul]
      exact le_antisymm (by simpa using (h.2.1 t ht).2) (h.2.1 t ht).1
    · have h1 := StorageTrajectory.scale_feasible (inv_nonneg.mpr hp) h
      simp only [← mul_assoc, inv_mul_cancel hz, one_mul] at h1
      exact ⟨_,h1,fun t _ => by simp [← mul_assoc, mul_inv_cancel hz]⟩
  · rintro ⟨y,hy,e⟩
    apply congr_prefix _ e
    simpa only [mul_one] using StorageTrajectory.scale_feasible hp hy

def Represents {T : ℕ} (g : ℝ) (d : Device) (P : Fin T → ℝ) : Prop :=
  ∀ x, Valid g T d x ↔ ∃ y : Fin T → ℕ → ℝ,
    (∀ s, feasible g T 1 (knot g (s.val+1)) (y s)) ∧
    ∀ t, t ≤ T → x t = ∑ s, P s * y s t

private def atNode {T : ℕ} (y : Fin T → ℕ → ℝ) (j : ℕ) : ℕ → ℝ :=
  if h : 0 < j ∧ j ≤ T then y ⟨j-1, by omega⟩ else (fun _ => 0)

private theorem atom_dot {T : ℕ} (j : ℕ) (hj : j ≤ T) (a : ℝ)
    (y : Fin T → ℕ → ℝ) (t : ℕ) :
    (∑ s, atom T j a s * y s t) = a * atNode y j t := by
  cases j with
  | zero => simp [atom,atNode]
  | succ j =>
    let s : Fin T := ⟨j, by omega⟩
    calc
      _ = ∑ i : Fin T, if i = s then a*y s t else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = s
        · subst i; simp [atom,s]
        · have hn : i.val ≠ j := fun e => h (Fin.ext e)
          simp [atom,hn,h]
      _ = _ := by simp [atNode,hj,s]

private theorem read_valid {T : ℕ} {g : ℝ} (hg : 0 < g) {y : Fin T → ℕ → ℝ}
    (h : ∀ s, feasible g T 1 (knot g (s.val+1)) (y s)) (j : ℕ) (hj : j ≤ T) :
    feasible g T 1 (knot g j) (atNode y j) := by
  cases j with
  | zero => exact zero_path zero_le_one (knot_nonneg hg 0) T
  | succ j =>
    simpa [atNode,hj] using h ⟨j,by omega⟩

private theorem pair_iff {T j : ℕ} {g a b : ℝ} (hg : 0 < g) (hh : g ≤ 1/2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℕ → ℝ) :
    feasible g T (a+b) (a*knot g j + b*knot g (j+1)) x ↔
      ∃ y z, feasible g T 1 (knot g j) y ∧ feasible g T 1 (knot g (j+1)) z ∧
        ∀ t, t ≤ T → x t = a*y t + b*z t := by
  by_cases hs : 0 < a+b
  · have H := StorageTrajectory.merge_adjacent_iff hg hh ha hb hs T j x
    simp only [knots] at H
    rw [H]
    constructor
    · rintro ⟨Y,Z,hY,hZ,hx⟩
      obtain ⟨y,hy,ey⟩ := (weighted_iff ha (knot_nonneg hg j)).1 hY
      obtain ⟨z,hz,ez⟩ := (weighted_iff hb (knot_nonneg hg (j+1))).1 hZ
      exact ⟨y,z,hy,hz,fun t ht => by rw [hx _ ht,ey _ ht,ez _ ht]⟩
    · rintro ⟨y,z,hy,hz,hx⟩
      exact ⟨_,_,(weighted_iff ha (knot_nonneg hg _)).2 ⟨y,hy,fun _ _ => rfl⟩,
        (weighted_iff hb (knot_nonneg hg _)).2 ⟨z,hz,fun _ _ => rfl⟩,hx⟩
  · have ea : a = 0 := by linarith
    have eb : b = 0 := by linarith
    subst a; subst b
    simp only [zero_add,zero_mul,add_zero]
    constructor
    · intro h
      exact ⟨_,_,zero_path zero_le_one (knot_nonneg hg _) T,
        zero_path zero_le_one (knot_nonneg hg _) T,
        fun t ht => le_antisymm (h.2.1 t ht).2 (h.2.1 t ht).1⟩
    · rintro ⟨_,_,_,_,hx⟩
      exact congr_prefix (zero_path le_rfl le_rfl T) hx

private def blend {T : ℕ} (j : ℕ) (a b : ℝ) (s : Fin T) :=
  atom T j a s + atom T (j+1) b s

private theorem pair_represents {T j : ℕ} {g a b : ℝ} (hg : 0 < g) (hh : g ≤ 1/2)
    (hj : j < T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Represents g (symmetric (a+b) (a*knot g j + b*knot g (j+1)) (add_nonneg ha hb)
      (add_nonneg (mul_nonneg ha (knot_nonneg hg _)) (mul_nonneg hb (knot_nonneg hg _))))
      (blend j a b : Fin T → ℝ) := by
  intro x
  rw [valid_iff (d := symmetric _ _ _ _) rfl]
  change feasible g T (a+b) (a*knot g j+b*knot g (j+1)) x ↔ _
  rw [pair_iff hg hh ha hb]
  have dot (m : Fin T → ℕ → ℝ) (t : ℕ) :
      (∑ s, blend j a b s * m s t) = a*atNode m j t + b*atNode m (j+1) t := by
    simp only [blend,add_mul,Finset.sum_add_distrib,atom_dot _ hj.le,atom_dot _ hj]
  constructor
  · rintro ⟨y,z,hy,hz,e⟩
    let m (s : Fin T) := if s.val+1 = j then y else
      if s.val+1 = j+1 then z else (fun _ => 0)
    refine ⟨m,?_,?_⟩
    · intro s
      dsimp only [m]
      split_ifs with hl hh'
      · simpa [hl] using hy
      · simpa [hh'] using hz
      · exact zero_path zero_le_one (knot_nonneg hg _) T
    · intro t ht
      rw [dot,e _ ht]
      have hz' : atNode m (j+1) t = z t := by
        simp [atNode,m,show j+1 ≤ T from hj]
      rw [hz']
      cases j with
      | zero =>
        have h0 := le_antisymm (hy.2.1 t ht).2 (hy.2.1 t ht).1
        simpa [atNode,knot] using congrArg (fun v : ℝ => a*v+b*z t) h0
      | succ j => simp [atNode,m,hj.le]
  · rintro ⟨m,hm,e⟩
    exact ⟨_,_,read_valid hg hm j hj.le,read_valid hg hm (j+1) hj,
      fun t ht => (e t ht).trans (dot m t)⟩

private theorem bracket {g p c : ℝ} (hc : 0 ≤ c) {T : ℕ} (hT : 0 < T)
    (hi : c ≤ p*knot g T) :
    ∃ j, j < T ∧ p*knot g j ≤ c ∧ c ≤ p*knot g (j+1) := by
  induction T with
  | zero => omega
  | succ T ih =>
    by_cases h : c ≤ p*knot g T
    · cases T with
      | zero => exact ⟨0,by omega,by simpa [knot] using hc,hi⟩
      | succ T =>
        obtain ⟨j,hj,lo,up⟩ := ih (by omega) h
        exact ⟨j,by omega,lo,up⟩
    · exact ⟨T,by omega, le_of_not_ge h,hi⟩

/-- A source device, including a device of zero port or capacity, contributes
    its entire trajectory set to at most two adjacent normalized knot types. -/
theorem source_row {g : ℝ} {T : ℕ} (hT : 0 < T) (hg : 0 < g) (hh : g ≤ 1/2)
    (d : Device) (hsym : d.discharge = d.charge) :
    ∃ P : Fin T → ℝ, (∀ s, 0 ≤ P s) ∧ Represents g d P := by
  let p := d.charge
  let c := min d.capacity (p*knot g T)
  have hc : 0 ≤ c := le_min d.capacity_nonneg (mul_nonneg d.charge_nonneg (knot_nonneg hg _))
  obtain ⟨j,hj,lo,hi⟩ := bracket hc hT (min_le_right _ _)
  let l := knot g j
  let u := knot g (j+1)
  have gap : 0 < u-l := sub_pos.mpr (knot_strict hg (Nat.lt_succ_self j))
  let a := (p*u-c)/(u-l)
  let b := (c-p*l)/(u-l)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hi) gap.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr lo) gap.le
  have hp : a+b = p := by dsimp [a,b]; field_simp [gap.ne']; ring
  have he : a*l+b*u = c := by dsimp [a,b]; field_simp [gap.ne']; ring
  refine ⟨blend j a b,?_,?_⟩
  · intro s
    unfold blend atom
    split_ifs <;> linarith
  · intro x
    have H := pair_represents hg hh hj ha hb x
    rw [valid_iff (d := symmetric _ _ _ _) rfl] at H
    change feasible g T (a+b) (a*l+b*u) x ↔ _ at H
    rw [hp,he] at H
    rw [valid_iff hsym]
    have hc' := StorageTrajectory.clip_capacity_iff (T := T) (c := d.capacity) x hg.le d.charge_nonneg
    simp only [knots] at hc'
    exact hc'.trans H

private def valueAt {T : ℕ} (P : Fin T → ℝ) (j : ℕ) : ℝ :=
  if h : 0 < j ∧ j ≤ T then P ⟨j-1, by omega⟩ else 0

/-- The port rating is the row sum. The energy capacity is its knot-weighted sum. -/
def compiledRow {T : ℕ} {g : ℝ} (hg : 0 < g) (P : Fin T → ℝ) (hp : ∀ s, 0 ≤ P s) : Device :=
  symmetric (∑ s, P s) (∑ s, P s * knot g (s.val+1)) (Finset.sum_nonneg fun s _ => hp s)
    (Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (knot_nonneg hg _))

private theorem atom_linear {T j : ℕ} (hj : j ≤ T) (P : Fin T → ℝ) (f : ℕ → ℝ) :
    (∑ s, atom T j (valueAt P j) s * f (s.val+1)) = valueAt P j * f j := by
  rw [atom_dot j hj (valueAt P j) (fun s _ => f (s.val+1)) 0]
  cases j with
  | zero => simp [valueAt]
  | succ j => simp [atNode,hj]

theorem compiledRow_represents {g : ℝ} {T : ℕ} (hT : 0 < T) (hg : 0 < g) (hh : g ≤ 1/2)
    (P : Fin T → ℝ) (hp : ∀ s, 0 ≤ P s)
    (hl : ∃ j : ℕ, ∀ s : Fin T, P s ≠ 0 → s.val+1 = j ∨ s.val+1 = j+1) :
    Represents g (compiledRow hg P hp) P := by
  obtain ⟨j,hj⟩ := hl
  let i := min j (T-1)
  have hi : i < T := by dsimp [i]; omega
  have hl' (s : Fin T) (hn : P s ≠ 0) : s.val+1=i ∨ s.val+1=i+1 := by
    have hs := s.isLt
    have h := hj s hn
    dsimp [i]
    omega
  let a := valueAt P i
  let b := valueAt P (i+1)
  have nonneg (k : ℕ) : 0 ≤ valueAt P k := by
    unfold valueAt
    split <;> first | apply hp | exact le_rfl
  have eq : P = blend i a b := by
    funext s
    by_cases h1 : s.val+1 = i
    · have h2 : s.val+1 ≠ i+1 := by omega
      simp only [blend,atom,if_pos h1,if_neg h2,add_zero]
      dsimp only [a,valueAt]
      rw [dif_pos ⟨by omega,hi.le⟩]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · by_cases h2 : s.val+1 = i+1
      · simp only [blend,atom,if_neg h1,if_pos h2,zero_add]
        dsimp only [b,valueAt]
        rw [dif_pos ⟨by omega,hi⟩]
        congr 1
        apply Fin.ext
        dsimp only
        omega
      · have h0 : P s = 0 := by by_contra hn; exact (hl' s hn).elim h1 h2
        simp [blend,atom,h1,h2,h0]
  let d := symmetric (a+b) (a*knot g i+b*knot g (i+1)) (add_nonneg (nonneg i) (nonneg (i+1)))
    (add_nonneg (mul_nonneg (nonneg i) (knot_nonneg hg _))
      (mul_nonneg (nonneg (i+1)) (knot_nonneg hg _)))
  have weighted (f : ℕ → ℝ) : (∑ s, P s * f (s.val+1)) = a*f i+b*f (i+1) := by
    calc
      _ = ∑ s, blend i a b s * f (s.val+1) :=
        Finset.sum_congr rfl (fun s _ => by rw [congrFun eq s])
      _ = _ := by
        simp only [blend, add_mul, Finset.sum_add_distrib, a, b, atom_linear hi.le,
          atom_linear (show i+1 ≤ T from hi)]
  have power : (∑ s, P s) = a+b := by simpa only [mul_one] using weighted (fun _ => 1)
  have energy := weighted (knot g)
  have ed : compiledRow hg P hp = d := by
    dsimp only [compiledRow,d,symmetric]
    congr 1
  rw [ed]
  exact (congrArg (Represents g d) eq).mpr (pair_represents hg hh hi
    (nonneg i) (nonneg (i+1)))

theorem realize_row {g : ℝ} {T : ℕ} (hT : 0 < T) (hg : 0 < g) (hh : g ≤ 1/2)
    (P : Fin T → ℝ) (hp : ∀ s, 0 ≤ P s)
    (hl : ∃ j : ℕ, ∀ s : Fin T, P s ≠ 0 → s.val+1 = j ∨ s.val+1 = j+1) :
    ∃ d : Device, d.discharge = d.charge ∧ Represents g d P :=
  ⟨compiledRow hg P hp, rfl, compiledRow_represents hT hg hh P hp hl⟩

private theorem sum_feasible {g : ℝ} {T n : ℕ} {p c : Fin n → ℝ} {x : Fin n → ℕ → ℝ}
    (h : ∀ i, feasible g T (p i) (c i) (x i)) :
    feasible g T (∑ i, p i) (∑ i, c i) (fun t => ∑ i, x i t) := by
  refine ⟨by simp [fun i => (h i).1], ?_, ?_⟩
  · intro t ht
    exact ⟨Finset.sum_nonneg (fun i _ => ((h i).2.1 t ht).1),
      Finset.sum_le_sum (fun i _ => ((h i).2.1 t ht).2)⟩
  · intro t ht
    have lo := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ((h i).2.2 t ht).1)
    have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ((h i).2.2 t ht).2)
    simpa only [Finset.sum_neg_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] using And.intro lo hi

private theorem exchange_sum_eq {g : ℝ} {T n m : ℕ} {x : Fin n → ℕ → ℝ} {y : Fin m → ℕ → ℝ}
    (e : ∀ t, t ≤ T → (∑ i, x i t) = ∑ s, y s t) (t : ℕ) (ht : t < T) :
    (∑ i, (x i (t+1)-g*x i t)) = ∑ s, (y s (t+1)-g*y s t) := by
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,e _ ht,e _ ht.le]

/-- Summing the rows' weights is exact at the level of actual feasible net inputs:
    independent trajectories at the same knot can be combined and split at will. -/
theorem collation {T n : ℕ} {g : ℝ} (hg : 0 < g)
    (d : Fin n → Device) (P : Fin n → Fin T → ℝ) (hp : ∀ i s, 0 ≤ P i s)
    (rows : ∀ i, Represents g (d i) (P i)) :
    inputs g T d = inputs g T (canonical g hg (fun s => ∑ i, P i s)
      (fun s => Finset.sum_nonneg (fun i _ => hp i s))) := by
  classical
  let W := fun s => ∑ i, P i s
  have hw (s) : 0 ≤ W s := Finset.sum_nonneg (fun i _ => hp i s)
  let C := canonical g hg W hw
  have hc (s) (X : ℕ → ℝ) : Valid g T (C s) X ↔ feasible g T (W s) (W s*knot g (s.val+1)) X :=
    valid_iff (d := C s) rfl X
  ext U
  constructor
  · rintro ⟨x,hx,hu⟩
    choose y hy he using fun i => (rows i (x i)).1 (hx i)
    let z := fun s t => ∑ i, P i s * y i s t
    refine ⟨z,?_,?_⟩
    · intro s
      apply (hc s _).2
      have f (i) := StorageTrajectory.scale_feasible (hp i s) (hy i s)
      have f' := sum_feasible f
      simpa only [mul_one,← Finset.sum_mul] using f'
    · intro t ht
      apply (hu t ht).trans (exchange_sum_eq ?_ t ht)
      intro k hk
      calc
        _ = ∑ i, ∑ s, P i s*y i s k := Finset.sum_congr rfl (fun i _ => he i k hk)
        _ = ∑ s, z s k := Finset.sum_comm
  · rintro ⟨z,hz,hu⟩
    choose y hy he using fun s =>
      (weighted_iff (hw s) (knot_nonneg hg _)).1 ((hc s _).1 (hz s))
    let x := fun i t => ∑ s, P i s * y s t
    refine ⟨x,fun i => (rows i _).2 ⟨y,hy,fun _ _ => rfl⟩,?_⟩
    intro t ht
    apply (hu t ht).trans (exchange_sum_eq ?_ t ht)
    intro k hk
    calc
      _ = ∑ s, W s*y s k := Finset.sum_congr rfl (fun s _ => he s k hk)
      _ = ∑ s, ∑ i, P i s*y s k := by simp only [W,Finset.sum_mul]
      _ = ∑ i, x i k := Finset.sum_comm

theorem source_canonical {T n : ℕ} {g : ℝ} (hT : 0 < T) (hg : 0 < g) (hh : g ≤ 1/2)
    (d : Fin n → Device) (hs : ∀ i, (d i).discharge = (d i).charge) :
    ∃ W : Fin T → ℝ, ∃ hw : ∀ s, 0 ≤ W s,
      inputs g T d = inputs g T (canonical g hg W hw) := by
  choose P hp rows using fun i => source_row hT hg hh (d i) (hs i)
  exact ⟨_,_,collation hg d P hp rows⟩

/-- Each nonnegative local row is realized by one symmetric physical device. -/
theorem compiled_inputs_eq {T n : ℕ} {g : ℝ}
    (hT : 0 < T) (hg : 0 < g) (hh : g ≤ 1/2)
    (P : Fin n → Fin T → ℝ) (hp : ∀ i s, 0 ≤ P i s)
    (hl : ∀ i, ∃ j : ℕ, ∀ s : Fin T, P i s ≠ 0 → s.val+1 = j ∨ s.val+1 = j+1)
    (W : Fin T → ℝ) (hw : ∀ s, 0 ≤ W s) (hW : ∀ s, W s = ∑ i, P i s) :
    inputs g T (fun i => compiledRow hg (P i) (hp i)) = inputs g T (canonical g hg W hw) := by
  have e : W = fun s => ∑ i, P i s := funext hW
  subst W
  exact collation hg _ P hp (fun i => compiledRow_represents hT hg hh (P i) (hp i) (hl i))

theorem realize_local_decomposition {T n : ℕ} {g : ℝ}
    (hT : 0 < T) (hg : 0 < g) (hh : g ≤ 1/2)
    (P : Fin n → Fin T → ℝ) (hp : ∀ i s, 0 ≤ P i s)
    (hl : ∀ i, ∃ j : ℕ, ∀ s : Fin T, P i s ≠ 0 → s.val+1 = j ∨ s.val+1 = j+1)
    (W : Fin T → ℝ) (hw : ∀ s, 0 ≤ W s) (hW : ∀ s, W s = ∑ i, P i s) :
    ∃ d : Fin n → Device, (∀ i, (d i).discharge = (d i).charge) ∧
      inputs g T d = inputs g T (canonical g hg W hw) := by
  exact ⟨(fun i => compiledRow hg (P i) (hp i)), fun _ => rfl,
    compiled_inputs_eq hT hg hh P hp hl W hw hW⟩

#print axioms source_canonical
#print axioms compiled_inputs_eq
#print axioms realize_local_decomposition

end
end StorageFleet
