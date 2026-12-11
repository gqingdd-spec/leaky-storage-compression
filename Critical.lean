import Trajectory
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Bounds.Basic

/-! Conjecture 7, using the original four inequalities in each period.
    A square choice of rows is a basis when its homogeneous kernel is zero.
    Initial coordinates are pinned to zero and coordinates after T are ignored. -/
namespace StorageCritical
open StorageTrajectory

inductive Kind | lower | upper | discharge | charge
abbrev Row (T : ℕ) := Fin T × Kind

def lhs {T : ℕ} (g : ℝ) (x : ℕ → ℝ) (s : Row T) : ℝ :=
  match s.2 with
  | .lower => -x (s.1.val+1)
  | .upper => x (s.1.val+1)
  | .discharge => g*x s.1.val - x (s.1.val+1)
  | .charge => x (s.1.val+1) - g*x s.1.val

def rhs (p e : ℝ) : Kind → ℝ
  | .lower => 0
  | .upper => e
  | .discharge | .charge => p

def Basis {T : ℕ} (g : ℝ) (B : Fin T → Row T) : Prop :=
  ∀ x : ℕ → ℝ, x 0 = 0 → (∀ i, lhs g x (B i) = 0) → ∀ t ≤ T, x t = 0

def active {T : ℕ} (g p e : ℝ) (B : Fin T → Row T) (x : ℕ → ℝ) : Prop :=
  feasible g T p e x ∧ ∀ i, lhs g x (B i) = rhs p e (B i).2

def interval {T : ℕ} (g : ℝ) (B : Fin T → Row T) : Set ℝ :=
  { e | ∃ x, active g 1 e B x }

def Critical (T : ℕ) (g e : ℝ) : Prop :=
  0 < e ∧ e < knot g T ∧ ∃ B : Fin T → Row T, Basis g B ∧
    (IsLeast (interval g B) e ∨ IsGreatest (interval g B) e)

private theorem row_le {g p e : ℝ} {T : ℕ} {x : ℕ → ℝ}
    (h : feasible g T p e x) (s : Row T) : lhs g x s ≤ rhs p e s.2 := by
  rcases s with ⟨i,k⟩
  have a := h.2.1 (i.val+1) i.isLt
  have b := h.2.2 i.val i.isLt
  cases k <;> simp only [lhs, rhs] <;> linarith

private theorem active_scale {g p e a : ℝ} {T : ℕ} {x : ℕ → ℝ}
    {B : Fin T → Row T} (h : active g p e B x) (ha : 0 ≤ a) :
    active g (a*p) (a*e) B (fun t => a*x t) := by
  refine ⟨scale_feasible ha h.1, ?_⟩
  intro i
  have hi := congrArg (fun v : ℝ => a*v) (h.2 i)
  cases hk : (B i).2 <;> simp only [lhs,rhs,hk] at hi ⊢ <;> linarith only [hi]

private theorem normalize {g p e : ℝ} {T : ℕ} {x : ℕ → ℝ}
    {B : Fin T → Row T} (h : active g p (p*e) B x) (hp : 0 < p) :
    e ∈ interval g B := by
  refine ⟨fun t => p⁻¹*x t, ?_⟩
  simpa [← mul_assoc, ne_of_gt hp] using active_scale h (inv_nonneg.mpr hp.le)

/-- An interior feasible active pattern survives at both neighboring knots.
    This applies even to dependent or degenerate choices of rows. -/
theorem active_at_knots {T j : ℕ} {g r : ℝ} (hg : 0 < g) (hh : g ≤ 1/2)
    (hr : 0 < r) (hr' : r < 1) (B : Fin T → Row T)
    (h : mix g r j ∈ interval g B) :
    knot g j ∈ interval g B ∧ knot g (j+1) ∈ interval g B := by
  obtain ⟨x,hx,hB⟩ := h
  obtain ⟨y,z,hy,hz,he⟩ :=
    (adjacent_trajectory_iff hg hh hr.le hr'.le T j x).mp hx
  have tight (i : Fin T) :
      lhs g y (B i) = rhs (1-r) ((1-r)*knot g j) (B i).2 ∧
      lhs g z (B i) = rhs r (r*knot g (j+1)) (B i).2 := by
    have h1 := row_le hy (B i)
    have h2 := row_le hz (B i)
    have h3 := hB i
    have sum1 := he (B i).1.val (Nat.le_of_lt (B i).1.isLt)
    have sum2 := he ((B i).1.val+1) (B i).1.isLt
    cases hk : (B i).2 <;> simp only [lhs,rhs,hk,mix,sum1,sum2] at * <;>
      constructor <;> nlinarith only [h1,h2,h3]
  exact ⟨normalize ⟨hy, fun i => (tight i).1⟩ (by linarith),
    normalize ⟨hz, fun i => (tight i).2⟩ hr⟩

private theorem increasing {g : ℝ} (hg : 0 < g) : StrictMono (knot g) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => simp [knot]
  | succ n ih => exact add_lt_add_left (mul_lt_mul_of_pos_left ih hg) 1

private theorem knot_two {g : ℝ} (hg : 0 < g) (hh : g ≤ 1/2) (n : ℕ) :
    knot g n ≤ 2 := by
  induction n with
  | zero => norm_num [knot]
  | succ n ih =>
    change 1 + g * knot g n ≤ 2
    linarith [mul_le_mul_of_nonneg_left ih hg.le]

/-- First j rows are full-rate transitions; all later rows pin a state to zero. -/
def prefixRows (T j : ℕ) : Fin T → Row T := fun i =>
  (i, if i.val < j then .charge else .lower)

private theorem prefix_basis (T j : ℕ) (g : ℝ) : Basis g (prefixRows T j) := by
  intro x hx he t ht
  induction t with
  | zero => exact hx
  | succ t ih =>
    have row := he ⟨t,ht⟩
    by_cases hj : t < j
    · simp [prefixRows, hj, lhs, ih (by omega)] at row
      exact row
    · simpa [prefixRows,hj,lhs] using row

private theorem prefix_floor {T j : ℕ} {g e : ℝ} (hj : j ≤ T)
    (h : e ∈ interval g (prefixRows T j)) : knot g j ≤ e := by
  obtain ⟨x,hx,he⟩ := h
  have vals (t : ℕ) (ht : t ≤ j) : x t = knot g t := by
    induction t with
    | zero => exact hx.1
    | succ t ih =>
      have hj' : t < j := by omega
      have hr := he ⟨t,by omega⟩
      simp only [prefixRows, hj', if_pos, lhs, rhs] at hr
      rw [ih (by omega)] at hr
      change x (t+1) = 1 + g*knot g t
      linarith
  rw [← vals j le_rfl]
  exact (hx.2.1 j hj).2

private theorem prefix_attains {T j : ℕ} {g : ℝ} (hg : 0 < g) (hh : g ≤ 1/2) :
    knot g j ∈ interval g (prefixRows T j) := by
  let x := fun t => if t ≤ j then knot g t else 0
  have hpos (n : ℕ) : 0 ≤ knot g n := (increasing hg).monotone (Nat.zero_le n)
  refine ⟨x, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [x,knot]
  · intro t _
    by_cases h : t ≤ j
    · simpa [x,h] using And.intro (hpos t) ((increasing hg).monotone h)
    · simp [x,h,hpos j]
  · intro t _
    by_cases h : t < j
    · have h' : t+1 ≤ j := h
      simp [x,h.le,h',knot]
    · by_cases he : t = j
      · subst t
        have hbound := mul_le_mul_of_nonneg_left (knot_two hg hh j) hg.le
        have hlo := mul_nonneg hg.le (hpos j)
        simp [x]; constructor <;> linarith
      · have ha : ¬t ≤ j := by omega
        have hb : ¬t+1 ≤ j := by omega
        simp [x,ha,hb]
  · intro i
    by_cases h : i.val < j
    · have h' : i.val+1 ≤ j := h
      simp [prefixRows,h,lhs,rhs,x,h.le,h',knot]
    · have h' : ¬i.val+1 ≤ j := by omega
      simp [prefixRows,h,lhs,rhs,x,h']

/-- Exact set of interior endpoints in Conjecture 7, for the real model. -/
theorem conjectureSeven {g e : ℝ} {T : ℕ} (hg : 0 < g) (hh : g ≤ 1/2) :
    Critical T g e ↔ ∃ j : ℕ, 0 < j ∧ j < T ∧ e = knot g j := by
  classical
  constructor
  · rintro ⟨he0,heT,B,_,hend⟩
    have hE : ∃ j : ℕ, e ≤ knot g j := ⟨T,heT.le⟩
    let k := Nat.find hE
    have hk : e ≤ knot g k := Nat.find_spec hE
    have hkT : k ≤ T := Nat.find_min' hE heT.le
    have hkpos : 0 < k := by
      by_contra! h
      have heq : k = 0 := by omega
      simp [heq,knot] at hk
      linarith
    by_cases eq : e = knot g k
    · refine ⟨k,hkpos,?_,eq⟩
      by_contra! h
      have : k = T := by omega
      rw [eq,this] at heT
      exact (lt_irrefl _ heT)
    · let j := k-1
      have hsucc : j+1 = k := by dsimp [j]; omega
      have hjk : j < k := by omega
      have lo : knot g j < e := lt_of_not_ge (Nat.find_min hE hjk)
      have hi : e < knot g (j+1) := by rw [hsucc]; exact lt_of_le_of_ne hk eq
      let r := (e - knot g j) / (knot g (j+1) - knot g j)
      have hd : 0 < knot g (j+1) - knot g j := by linarith
      have hr : 0 < r := div_pos (by linarith) hd
      have hr' : r < 1 := (div_lt_one hd).2 (by linarith)
      have hre : mix g r j = e := by
        dsimp only [mix, r]
        field_simp [ne_of_gt hd]; ring
      have hemem : e ∈ interval g B := hend.elim (·.1) (·.1)
      have both := active_at_knots hg hh hr hr' B (hre.symm ▸ hemem)
      rcases hend with hmin | hmax
      · exact False.elim ((not_le_of_gt lo) (hmin.2 both.1))
      · exact False.elim ((not_le_of_gt hi) (hmax.2 both.2))
  · rintro ⟨j,hj,hT,rfl⟩
    exact ⟨(increasing hg) hj,(increasing hg) hT, prefixRows T j, prefix_basis T j g,
      Or.inl ⟨prefix_attains hg hh, fun _ he => prefix_floor hT.le he⟩⟩

#print axioms active_at_knots
#print axioms conjectureSeven
end StorageCritical
