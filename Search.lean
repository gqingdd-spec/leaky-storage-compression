import Identifiability

/-! Executable lower-bound search. The callback reports whether the key at an
    index is strictly below the queried value. The result records the first
    index with a key greater than or equal to the query (the end if none),
    and the number of comparisons of a key with that query. -/
namespace StorageSearch

private def search (below : Nat → Bool) (lo len : Nat) : Nat × Nat :=
  if hz : len = 0 then (lo, 0) else
    let half := len / 2
    let mid := lo + half
    let next := if below mid then search below (mid+1) (len-half-1)
                else search below lo half
    (next.1, next.2+1)
termination_by len
decreasing_by
  · change len-len/2-1 < len
    omega
  · change len/2 < len
    omega

def bisectLeft (below : Nat → Bool) (lo len : Nat) : Nat × Nat :=
  search below lo len

def Downward (below : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → below j = true → below i = true

def Partition (below : Nat → Bool) (lo len result : Nat) : Prop :=
  lo ≤ result ∧ result ≤ lo+len ∧
  (∀ i, lo ≤ i → i < result → below i = true) ∧
  ∀ i, result ≤ i → i < lo+len → below i = false

private theorem search_partition (below : Nat → Bool) (h : Downward below) (lo len : Nat) :
    Partition below lo len (search below lo len).1 := by
  rw [search]
  split
  · rename_i hz
    subst len
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_⟩ <;> intro i hi hi' <;> exfalso <;> omega
  · rename_i hz
    dsimp only
    cases e : below (lo + len/2) with
    | false =>
      simp only [e, Bool.false_eq_true, if_false]
      obtain ⟨hl,hu,left,right⟩ := search_partition below h lo (len/2)
      refine ⟨hl, by omega, left, ?_⟩
      intro i hi _
      by_cases hb : i < lo + len/2
      · exact right i hi hb
      · cases ei : below i with
        | false => rfl
        | true => have := h (lo+len/2) i (by omega) ei; simp_all
    | true =>
      simp only [e, if_true]
      obtain ⟨hl,hu,left,right⟩ := search_partition below h (lo+len/2+1) (len-len/2-1)
      refine ⟨by omega, by omega, ?_, fun i hi hi' => right i hi (by omega)⟩
      intro i _ hi'
      by_cases hb : i ≤ lo+len/2
      · exact h i _ hb e
      · exact left i (by omega) hi'
termination_by len
decreasing_by
  · change len/2 < len
    omega
  · change len-len/2-1 < len
    omega

private theorem search_cost (below : Nat → Bool) (lo len k : Nat) (bound : len < 2^k) :
    (search below lo len).2 ≤ k := by
  induction k generalizing lo len with
  | zero =>
    have hlen : len = 0 := by simp only [Nat.pow_zero] at bound; omega
    subst len
    simp [search]
  | succ k ih =>
    rw [search]
    split
    · simp
    · rename_i hpos
      dsimp only
      rw [Nat.pow_succ] at bound
      cases e : below (lo+len/2)
      · simp only [e, Bool.false_eq_true, if_false, Nat.succ_le_succ_iff]
        exact ih lo (len/2) (by omega)
      · simp only [e, if_true, Nat.succ_le_succ_iff]
        exact ih (lo+len/2+1) (len-len/2-1) (by omega)

theorem bisect_correct (below : Nat → Bool) (h : Downward below) (lo len : Nat) :
    Partition below lo len (bisectLeft below lo len).1 :=
  search_partition below h lo len

/-- At most floor(log₂ len)+1 key comparisons. The stronger parameterized
    bound search_cost also gives zero comparisons for an empty range. -/
theorem bisect_comparisons (below : Nat → Bool) (lo len : Nat) :
    (bisectLeft below lo len).2 ≤ Nat.log2 len + 1 :=
  search_cost _ _ _ _ Nat.lt_log2_self

/-- The actual period-one-to-T knot table queried by the compression
    algorithm. A positive clipped duration lies in the indicated adjacent
    bracket, including the case in which the query is exactly a knot. -/
theorem storage_bracket {g e : ℝ} {T : ℕ} (hg : 0 < g) (he : 0 < e)
    (htop : e ≤ StorageIdentification.knot g T) :
    let answer := bisectLeft (fun j => decide (StorageIdentification.knot g j < e)) 1 T
    1 ≤ answer.1 ∧ answer.1 ≤ T ∧
      StorageIdentification.knot g (answer.1-1) < e ∧
      e ≤ StorageIdentification.knot g answer.1 ∧ answer.2 ≤ Nat.log2 T + 1 := by
  let b := StorageIdentification.knot g
  let below := fun j => decide (b j < e)
  let ans := bisectLeft below 1 T
  change 1 ≤ ans.1 ∧ ans.1 ≤ T ∧ b (ans.1-1) < e ∧ e ≤ b ans.1 ∧ ans.2 ≤ _
  have mono := (StorageIdentification.knot_strict hg).monotone
  have hd : Downward below := by
    intro i j hij h
    apply decide_eq_true
    exact lt_of_le_of_lt (mono hij) (of_decide_eq_true h)
  obtain ⟨hl, hu, left, right⟩ := bisect_correct below hd 1 T
  change 1 ≤ ans.1 at hl
  change ∀ i, 1 ≤ i → i < ans.1 → below i = true at left
  change ∀ i, ans.1 ≤ i → i < 1+T → below i = false at right
  have hT : 1 ≤ T := by
    by_contra! h
    have : T=0 := by omega
    subst T
    change e ≤ 0 at htop
    linarith
  have hbound : ans.1 ≤ T := by
    by_contra! h
    exact (not_lt_of_ge htop) (of_decide_eq_true (left T hT h))
  refine ⟨hl,hbound,?_,?_,bisect_comparisons _ _ _⟩
  · by_cases hz : ans.1 = 1
    · simpa [hz, b, StorageIdentification.knot] using he
    · exact of_decide_eq_true (left (ans.1-1) (by omega) (by omega))
  · have hh := right ans.1 le_rfl (by omega)
    simpa [below] using hh

#print axioms bisect_correct
#print axioms bisect_comparisons
#print axioms storage_bracket
end StorageSearch
