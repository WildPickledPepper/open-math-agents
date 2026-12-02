import OMAStatements.S_oeis_a399721
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.ByContra

/-!
# A399721: descent reduces to two low-digit cases

Uses the small-basin checks and mod-5 argument of R1 (credit: @rickyrobinett).
A legal shift strictly descends above 1. After an initial double, two shifts
strictly descend above 5 unless a low digit prevents one of the shifts.
Only indices 0 or 1, or the pair 4 and 2, in the doubled input remain.
-/

namespace OMA.R_oeis_a399721_R3

open OMA.S_oeis_a399721

/-- A decreasing list with gaps at least two, excluding the pair 2 and 0. -/
private def Admissible (l : List ℕ) : Prop :=
  l.Pairwise (fun i j => j + 2 ≤ i) ∧ ¬ (2 ∈ l ∧ 0 ∈ l)

private def weight (l : List ℕ) : ℕ := (l.map lucas).sum

private def shiftDigits (l : List ℕ) : List ℕ := l.map (· - 1)

private def CanShift (n : ℕ) : Prop :=
  0 ∉ indices n ∧ ¬ (3 ∈ indices n ∧ 1 ∈ indices n)

private theorem lucas_rec (k : ℕ) : lucas (k + 2) = lucas k + lucas (k + 1) := by
  cases h : lucasPair k with
  | mk a b => simp [lucas, lucasPair, h]

private theorem lucas_pos (k : ℕ) : 0 < lucas k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h₀ h₁ => rw [lucas_rec]; omega

private theorem lucas_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : lucas i ≤ lucas j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j + 1
    · simp [h]
    · have h' := ih (by omega)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      change lucas i ≤ lucas (k + 2)
      change lucas i ≤ lucas (k + 1) at h'
      rw [lucas_rec]
      omega

private theorem lucas_power_bound (k : ℕ) : 2 ^ (k / 2) ≤ lucas k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h₀ h₁ =>
    have hh : (k + 2) / 2 = k / 2 + 1 := by omega
    rw [hh, pow_succ, lucas_rec]
    by_cases hk : k = 0
    · subst k; decide
    · have hm : lucas k ≤ lucas (k + 1) :=
        lucas_mono (show 1 ≤ k by omega) (Nat.le_succ k)
      omega

private theorem eligible_bound {m k : ℕ} (hm : 0 < m) (hk : lucas k ≤ m) :
    k ≤ 2 * m.log2 + 1 := by
  have h := (Nat.le_log2 hm.ne').2 ((lucas_power_bound k).trans hk)
  omega

private def pick (m : ℕ) : ℕ :=
  Nat.findGreatest (fun i => lucas i ≤ m) (2 * m.log2 + 1)

private theorem pick_spec {m : ℕ} (hm : 3 ≤ m) :
    2 ≤ pick m ∧ lucas (pick m) ≤ m ∧ ∀ j, lucas j ≤ m → j ≤ pick m := by
  have h2 : lucas 2 ≤ m := hm
  have hm0 : 0 < m := by omega
  have hb := eligible_bound hm0 h2
  exact ⟨Nat.le_findGreatest hb h2, Nat.findGreatest_spec (P := fun i => lucas i ≤ m) hb h2,
    fun _ hj => Nat.le_findGreatest (eligible_bound hm0 hj) hj⟩

private theorem greedy_cons (f m : ℕ) (hm : 3 ≤ m) :
    greedyIndices (f + 1) m = pick m :: greedyIndices f (m - lucas (pick m)) := by
  obtain ⟨z, rfl⟩ : ∃ z, m = z + 3 := ⟨m - 3, by omega⟩
  rfl

private theorem weight_cons (k : ℕ) (l : List ℕ) : weight (k :: l) = lucas k + weight l :=
  rfl

private theorem weight_mem_le {k : ℕ} {l : List ℕ} (hk : k ∈ l) : lucas k ≤ weight l := by
  induction l with
  | nil => simp at hk
  | cons j l ih =>
    rw [weight_cons]
    rcases List.mem_cons.mp hk with rfl | h
    · omega
    · have := ih h
      omega

private theorem greedy_sound (f m : ℕ) (hf : m ≤ f) :
    weight (greedyIndices f m) = m ∧ Admissible (greedyIndices f m) := by
  induction f generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact ⟨rfl, by simp [greedyIndices, Admissible]⟩
  | succ f ih =>
    by_cases hm : 3 ≤ m
    · rw [greedy_cons f m hm]
      obtain ⟨hk, hkm, hmax⟩ := pick_spec hm
      let k := pick m
      change 2 ≤ k at hk
      change lucas k ≤ m at hkm
      change ∀ j, lucas j ≤ m → j ≤ k at hmax
      have hnext : m < lucas (k + 1) := by
        by_contra! h
        have := hmax _ h
        omega
      have hrec : lucas (k + 1) = lucas (k - 1) + lucas k := by
        simpa only [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega]
          using lucas_rec (k - 1)
      have hpos := lucas_pos k
      have hr : m - lucas k < lucas (k - 1) := by omega
      let l := greedyIndices f (m - lucas k)
      obtain ⟨hsum, hgap, hbad⟩ := ih (m - lucas k) (by omega)
      change weight l = m - lucas k at hsum
      change l.Pairwise _ at hgap
      change ¬ (2 ∈ l ∧ 0 ∈ l) at hbad
      have hj (j : ℕ) (hj : j ∈ l) : j + 2 ≤ k := by
        by_contra! h
        have hmon := lucas_mono (i := k - 1) (j := j) (by omega) (by omega)
        have hw := weight_mem_le hj
        omega
      have hnone : k = 2 → 0 ∉ l := by
        intro he h0
        have hw := weight_mem_le h0
        change 2 ≤ weight l at hw
        have hv : lucas (k - 1) = 1 := by rw [he]; decide
        omega
      change weight (k :: l) = m ∧ Admissible (k :: l)
      refine ⟨by rw [weight_cons, hsum]; omega, List.pairwise_cons.mpr ⟨hj, hgap⟩, ?_⟩
      simp only [List.mem_cons]
      rintro ⟨h2, h0⟩
      rcases h0 with h0 | h0
      · omega
      · exact h2.elim (fun he => hnone he.symm h0) (fun h2 => hbad ⟨h2, h0⟩)
    · have he : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases he with rfl | rfl | rfl <;>
        exact ⟨rfl, by simp [greedyIndices, Admissible]⟩

theorem indices_weight (n : ℕ) : weight (indices n) = n := (greedy_sound n n le_rfl).1

theorem indices_admissible (n : ℕ) : Admissible (indices n) := (greedy_sound n n le_rfl).2

private theorem admissible_tail {k : ℕ} {l : List ℕ} (h : Admissible (k :: l)) :
    Admissible l :=
  ⟨(List.pairwise_cons.mp h.1).2,
    fun ⟨h₂, h₀⟩ => h.2 ⟨List.mem_cons_of_mem _ h₂, List.mem_cons_of_mem _ h₀⟩⟩

private theorem tail_empty_small {k : ℕ} {l : List ℕ} (h : Admissible (k :: l))
    (hk : k ≤ 2) : l = [] := by
  cases l with
  | nil => rfl
  | cons j l =>
    have hj := (List.pairwise_cons.mp h.1).1 j (by simp)
    have h' : j = 0 ∧ k = 2 := by omega
    rcases h' with ⟨rfl, rfl⟩
    exact (h.2 (by simp)).elim

private theorem admissible_head_bound (k : ℕ) (l : List ℕ)
    (h : Admissible (k :: l)) (hk : 2 ≤ k) :
    weight (k :: l) < lucas (k + 1) := by
  induction l generalizing k with
  | nil =>
    change lucas k + 0 < lucas (k + 1)
    have hrec : lucas (k + 1) = lucas (k - 1) + lucas k := by
      simpa only [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega]
        using lucas_rec (k - 1)
    have := lucas_pos (k - 1)
    omega
  | cons j l ih =>
    have hj := (List.pairwise_cons.mp h.1).1 j (by simp)
    have htail := admissible_tail h
    have hk3 : 3 ≤ k := by
      by_contra! hc
      have := tail_empty_small h (by omega)
      simp at this
    have hr : weight (j :: l) < lucas (k - 1) := by
      by_cases hj2 : 2 ≤ j
      · exact (ih j htail hj2).trans_le (lucas_mono (by omega) (by omega))
      · obtain rfl := tail_empty_small htail (by omega)
        have hval : weight [j] ≤ 2 := by
          have hsmall : j = 0 ∨ j = 1 := by omega
          rcases hsmall with rfl | rfl <;> decide
        have hmon := lucas_mono (i := 2) (j := k - 1) (by decide) (by omega)
        have h3 : lucas 2 = 3 := rfl
        omega
    rw [weight_cons]
    have hrec : lucas (k + 1) = lucas (k - 1) + lucas k := by
      simpa only [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega]
        using lucas_rec (k - 1)
    omega

private theorem greedy_complete (l : List ℕ) (h : Admissible l) :
    ∀ f, weight l ≤ f → greedyIndices f (weight l) = l := by
  induction l with
  | nil =>
    intro f _
    cases f <;> rfl
  | cons k l ih =>
    intro f hf
    have hp := lucas_pos k
    have hs : 0 < weight (k :: l) := by rw [weight_cons]; omega
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
    by_cases hk : 2 ≤ k
    · let m := weight (k :: l)
      have hm' : lucas k ≤ m := by change lucas k ≤ lucas k + weight l; omega
      have h3 : lucas 2 = 3 := rfl
      have hm : 3 ≤ m := by
        have := lucas_mono (i := 2) (j := k) (by decide) hk
        omega
      have hb : m < lucas (k + 1) := admissible_head_bound k l h hk
      obtain ⟨_, hpick, hmax⟩ := pick_spec hm
      have hpk : pick m = k := by
        have hkle := hmax k hm'
        by_contra hn
        have hmon := lucas_mono (i := k + 1) (j := pick m) (by omega) (by omega)
        omega
      change greedyIndices (f + 1) m = k :: l
      rw [greedy_cons f m hm, hpk]
      have hrem : m - lucas k = weight l := by simp [m, weight_cons]
      rw [hrem, ih (admissible_tail h) f (by rw [weight_cons] at hf; omega)]
    · obtain rfl := tail_empty_small h (by omega)
      have h01 : k = 0 ∨ k = 1 := by omega
      rcases h01 with rfl | rfl <;> rfl

theorem indices_eq_iff (n : ℕ) (l : List ℕ) :
    indices n = l ↔ Admissible l ∧ weight l = n := by
  constructor
  · rintro rfl
    exact ⟨indices_admissible n, indices_weight n⟩
  · rintro ⟨h, rfl⟩
    exact greedy_complete l h _ le_rfl

theorem shifted_canonical_iff {n : ℕ} (h0 : 0 ∉ indices n) :
    indices (weight (shiftDigits (indices n))) = shiftDigits (indices n) ↔
      ¬ (3 ∈ indices n ∧ 1 ∈ indices n) := by
  have hn := indices_admissible n
  simp only [indices_eq_iff, and_true]
  have hg : (shiftDigits (indices n)).Pairwise (fun i j => j + 2 ≤ i) := by
    unfold shiftDigits
    rw [List.pairwise_map]
    refine hn.1.imp_of_mem (fun {i j} _ hj (h : j + 2 ≤ i) => ?_)
    have hj0 : j ≠ 0 := fun he => h0 (he ▸ hj)
    show j - 1 + 2 ≤ i - 1
    omega
  have h2 : 2 ∈ shiftDigits (indices n) ↔ 3 ∈ indices n := by
    simp only [shiftDigits, List.mem_map]
    exact ⟨fun ⟨j, hj, he⟩ => (show j = 3 by omega) ▸ hj, fun h => ⟨3, h, rfl⟩⟩
  have h1 : 0 ∈ shiftDigits (indices n) ↔ 1 ∈ indices n := by
    simp only [shiftDigits, List.mem_map]
    refine ⟨fun ⟨j, hj, he⟩ => ?_, fun h => ⟨1, h, rfl⟩⟩
    have hj0 : j ≠ 0 := fun he => h0 (he ▸ hj)
    exact (show j = 1 by omega) ▸ hj
  simp [Admissible, hg, h2, h1]

theorem step_of_canShift {n : ℕ} (h : CanShift n) :
    step n = weight (shiftDigits (indices n)) := by
  unfold step
  rw [if_neg h.1]
  exact if_pos ((shifted_canonical_iff h.1).2 h.2)

theorem step_of_not_canShift {n : ℕ} (h : ¬ CanShift n) : step n = 2 * n := by
  by_cases h0 : 0 ∈ indices n
  · exact if_pos h0
  · have hc : ¬ indices (weight (shiftDigits (indices n))) = shiftDigits (indices n) :=
      fun he => h ⟨h0, (shifted_canonical_iff h0).1 he⟩
    unfold step
    rw [if_neg h0]
    exact if_neg hc

private theorem lucas_pred_add {k : ℕ} (hk : 2 ≤ k) :
    lucas k = lucas (k - 2) + lucas (k - 1) := by
  simpa only [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega]
    using lucas_rec (k - 2)

private theorem shift_weight_bounds (l : List ℕ)
    (hg : l.Pairwise (fun i j => j + 2 ≤ i)) (h0 : 0 ∉ l) :
    weight (shiftDigits l) ≤ weight l + 1 ∧
      (1 ∉ l → weight (shiftDigits l) ≤ weight l) := by
  induction l with
  | nil => simp [weight, shiftDigits]
  | cons k l ih =>
    obtain ⟨hk, hl⟩ := List.pairwise_cons.mp hg
    have hk0 : k ≠ 0 := fun he => h0 (he ▸ List.mem_cons_self ..)
    have ht0 : 0 ∉ l := fun h => h0 (List.mem_cons_of_mem _ h)
    by_cases hk1 : k = 1
    · have ht : l = [] := by
        cases l with
        | nil => rfl
        | cons j l => have := hk j (by simp); omega
      subst k
      subst l
      exact ⟨by decide, fun h => (h (by simp)).elim⟩
    · have hrec := lucas_pred_add (k := k) (by omega)
      have hpos := lucas_pos (k - 2)
      have hbound := (ih hl ht0).1
      have hstrong := (ih hl ht0).2
      change lucas (k - 1) + weight (shiftDigits l) ≤ lucas k + weight l + 1 ∧
        (1 ∉ k :: l → lucas (k - 1) + weight (shiftDigits l) ≤ lucas k + weight l)
      refine ⟨by omega, fun h1 => ?_⟩
      have := hstrong (fun h => h1 (List.mem_cons_of_mem _ h))
      omega

/-- Apart from `1`, a legal right shift is itself strict descent. -/
theorem step_lt_self_of_canShift {n : ℕ} (hn : 1 < n) (hc : CanShift n) :
    step n < n := by
  rw [step_of_canShift hc]
  conv_rhs => rw [← indices_weight n]
  have hs := indices_weight n
  have ha := indices_admissible n
  have h0 := hc.1
  have h31 := hc.2
  cases he : indices n with
  | nil => rw [he] at hs; change 0 = n at hs; omega
  | cons k l =>
    rw [he] at hs ha h0 h31
    obtain ⟨hk, hl⟩ := List.pairwise_cons.mp ha.1
    have hk2 : 2 ≤ k := by
      by_contra! hn2
      have hk0 : k ≠ 0 := fun he => h0 (he ▸ List.mem_cons_self ..)
      have hk1 : k = 1 := by omega
      rw [tail_empty_small ha (by omega), hk1] at hs
      change 1 = n at hs
      omega
    have hh := shift_weight_bounds l hl (fun h => h0 (List.mem_cons_of_mem _ h))
    have hrec := lucas_pred_add hk2
    have hpos := lucas_pos (k - 2)
    change lucas (k - 1) + weight (shiftDigits l) < lucas k + weight l
    by_cases h1 : 1 ∈ l
    · have hgap := hk 1 h1
      have hne : k ≠ 3 := fun he => h31
        ⟨he ▸ List.mem_cons_self .., List.mem_cons_of_mem _ h1⟩
      have hmon := lucas_mono (i := 2) (j := k - 2) (by decide) (by omega)
      change 3 ≤ lucas (k - 2) at hmon
      have := hh.1
      omega
    · have := hh.2 h1
      omega

private theorem twice_shift_weight_bound (l : List ℕ)
    (hg : l.Pairwise (fun i j => j + 2 ≤ i)) (hmin : ∀ k ∈ l, 2 ≤ k) :
    2 * weight (shiftDigits (shiftDigits l)) ≤ weight l + 1 := by
  induction l with
  | nil => decide
  | cons k l ih =>
    obtain ⟨hk, hl⟩ := List.pairwise_cons.mp hg
    have hk2 := hmin k (by simp)
    by_cases hk3 : 3 ≤ k
    · have ht := ih hl (fun j hj => hmin j (List.mem_cons_of_mem _ hj))
      have hrec := lucas_pred_add hk2
      have hprev := lucas_pred_add (k := k - 1) (by omega)
      have he : k - 1 - 1 = k - 2 := by omega
      rw [he] at hprev
      change 2 * (lucas (k - 1 - 1) + weight (shiftDigits (shiftDigits l))) ≤
        lucas k + weight l + 1
      rw [he]
      omega
    · have ht : l = [] := by
        cases l with
        | nil => rfl
        | cons j l =>
          have hj := hk j (by simp)
          have hj2 := hmin j (by simp)
          omega
      have he : k = 2 := by omega
      subst k
      subst l
      decide

/-- Above 5, two shifts after a double descend even if index 2 is occupied,
provided the pair 4 and 2 does not prevent the second shift. -/
theorem local_three_step_descent_min_two {n : ℕ} (hn : 5 < n) (hstep : step n = 2 * n)
    (hmin : ∀ k ∈ indices (2 * n), 2 ≤ k)
    (h42 : ¬ (4 ∈ indices (2 * n) ∧ 2 ∈ indices (2 * n))) :
    step (step (step n)) < n := by
  rw [hstep]
  let l := indices (2 * n)
  have hc : CanShift (2 * n) :=
    ⟨fun h => by have := hmin 0 h; omega, fun h => by have := hmin 1 h.2; omega⟩
  have hcanon : indices (weight (shiftDigits l)) = shiftDigits l :=
    (shifted_canonical_iff hc.1).2 hc.2
  have hc' : CanShift (weight (shiftDigits l)) := by
    unfold CanShift
    rw [hcanon]
    constructor
    · intro hz
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hz
      have := hmin k hk
      change k - 1 = 0 at he
      omega
    · rintro ⟨h3, h1⟩
      obtain ⟨i, hi, hei⟩ := List.mem_map.mp h3
      obtain ⟨j, hj, hej⟩ := List.mem_map.mp h1
      change i - 1 = 3 at hei
      change j - 1 = 1 at hej
      rw [show i = 4 by omega] at hi
      rw [show j = 2 by omega] at hj
      exact h42 ⟨hi, hj⟩
  rw [step_of_canShift hc]
  change step (weight (shiftDigits l)) < n
  rw [step_of_canShift hc', hcanon]
  have hw : weight l = 2 * n := indices_weight (2 * n)
  have ha : Admissible l := indices_admissible (2 * n)
  change (∀ k ∈ l, 2 ≤ k) at hmin
  cases hl : l with
  | nil =>
    rw [hl] at hw
    change 0 = 2 * n at hw
    omega
  | cons k l' =>
    rw [hl] at ha hw hmin
    obtain ⟨_, hg⟩ := List.pairwise_cons.mp ha.1
    have hk2 := hmin k (by simp)
    have hk5 : 5 ≤ k := by
      by_contra! h
      have hbound := admissible_head_bound k l' ha hk2
      have hmon := lucas_mono (i := k + 1) (j := 5) (by omega) (by omega)
      have he : lucas 5 = 11 := rfl
      omega
    have htail := twice_shift_weight_bound l' hg (fun j hj =>
      hmin j (List.mem_cons_of_mem _ hj))
    have hrec := lucas_pred_add hk2
    have hprev := lucas_pred_add (k := k - 1) (by omega)
    have he : k - 1 - 1 = k - 2 := by omega
    rw [he, show k - 1 - 2 = k - 3 by omega] at hprev
    have hmon := lucas_mono (i := 2) (j := k - 3) (by decide) (by omega)
    change 3 ≤ lucas (k - 3) at hmon
    change lucas (k - 1 - 1) + weight (shiftDigits (shiftDigits l')) < n
    rw [he]
    rw [weight_cons] at hw
    omega

private theorem indices_sum (n : ℕ) : ((indices n).map lucas).sum = n := indices_weight n

private lemma lucasPair_mod5 (k : ℕ) : (lucasPair k).2 % 5 = (3 * (lucasPair k).1) % 5 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [lucasPair]
    omega

private lemma lucas_pred_mod5 {k : ℕ} (hk : 1 ≤ k) :
    lucas (k - 1) % 5 = (2 * lucas k) % 5 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := lucasPair_mod5 j
  simp only [Nat.add_sub_cancel, lucas, lucasPair]
  omega

private lemma sum_shift_mod5 : ∀ (l : List ℕ), (∀ k ∈ l, 1 ≤ k) →
    ((l.map (fun k => k - 1)).map lucas).sum % 5 = (2 * (l.map lucas).sum) % 5
  | [], _ => rfl
  | k :: ks, h => by
    have hk : 1 ≤ k := h k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, 1 ≤ x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons]
    have h1 := lucas_pred_mod5 hk
    have h2 := sum_shift_mod5 ks hks
    omega

private lemma step_mod5 (n : ℕ) : step n % 5 = (2 * n) % 5 := by
  unfold step
  dsimp only
  split_ifs with h0 hcanon
  · rfl
  · have hpos : ∀ k ∈ indices n, 1 ≤ k := by
      intro k hk
      by_contra hlt
      have : k = 0 := by omega
      subst this
      exact h0 hk
    rw [sum_shift_mod5 (indices n) hpos, indices_sum n]
  · rfl

private lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  unfold step
  dsimp only
  split_ifs with h0 hcanon
  · omega
  · have hne : indices n ≠ [] := by
      intro hemp
      have := indices_sum n
      rw [hemp] at this
      simp at this
      omega
    cases hd : indices n with
    | nil => exact absurd hd hne
    | cons k ks =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_pos_left (lucas_pos (k - 1)) _
  · omega

private lemma iter_step_pos (t : ℕ) {n : ℕ} (hn : 0 < n) : 0 < step^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact step_pos ih

private lemma iter_step_mod5_iff (t n : ℕ) : (step^[t] n) % 5 = 0 ↔ n % 5 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', step_mod5]
    have h2 : (2 * step^[t] n) % 5 = 0 ↔ (step^[t] n) % 5 = 0 := by omega
    exact h2.trans ih

private lemma base_div5 {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 70) (h5 : n % 5 = 0) :
    ∃ t : ℕ, step^[t] n = 5 ∨ step^[t] n = 70 := by
  have hcases :
      n = 5 ∨ n = 10 ∨ n = 15 ∨ n = 20 ∨ n = 25 ∨ n = 30 ∨ n = 35 ∨
      n = 40 ∨ n = 45 ∨ n = 50 ∨ n = 55 ∨ n = 60 ∨ n = 65 ∨ n = 70 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨1, Or.inl (by decide)⟩
  · exact ⟨2, Or.inl (by decide)⟩
  · exact ⟨5, Or.inl (by decide)⟩
  · exact ⟨3, Or.inl (by decide)⟩
  · exact ⟨6, Or.inl (by decide)⟩
  · exact ⟨1, Or.inr (by decide)⟩
  · exact ⟨4, Or.inl (by decide)⟩
  · exact ⟨4, Or.inr (by decide)⟩
  · exact ⟨7, Or.inl (by decide)⟩
  · exact ⟨2, Or.inr (by decide)⟩
  · exact ⟨7, Or.inr (by decide)⟩
  · exact ⟨5, Or.inl (by decide)⟩
  · exact ⟨0, Or.inr rfl⟩

private lemma base_ndiv5 {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 23) (h5 : n % 5 ≠ 0) :
    ∃ t : ℕ, step^[t] n = 2 ∨ step^[t] n = 23 := by
  have hcases :
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
      n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨
      n = 21 ∨ n = 22 ∨ n = 23 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl (by decide)⟩
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨2, Or.inl (by decide)⟩
  · exact ⟨3, Or.inl (by decide)⟩
  · exact ⟨9, Or.inl (by decide)⟩
  · exact ⟨4, Or.inl (by decide)⟩
  · exact ⟨10, Or.inl (by decide)⟩
  · exact ⟨7, Or.inl (by decide)⟩
  · exact ⟨5, Or.inl (by decide)⟩
  · exact ⟨8, Or.inl (by decide)⟩
  · exact ⟨18, Or.inl (by decide)⟩
  · exact ⟨11, Or.inl (by decide)⟩
  · exact ⟨21, Or.inl (by decide)⟩
  · exact ⟨16, Or.inl (by decide)⟩
  · exact ⟨6, Or.inl (by decide)⟩
  · exact ⟨19, Or.inl (by decide)⟩
  · exact ⟨9, Or.inl (by decide)⟩
  · exact ⟨12, Or.inl (by decide)⟩
  · exact ⟨0, Or.inr rfl⟩

/-- The thresholds below which R1 settles all inputs. -/
private def NeedsDescent (n : ℕ) : Prop := if n % 5 = 0 then 70 < n else 23 < n

/-- An initial double whose output has index 0 or 1. -/
def H1 : Prop := ∀ n : ℕ, (if n % 5 = 0 then 70 < n else 23 < n) →
  step n = 2 * n → (0 ∈ indices (2 * n) ∨ 1 ∈ indices (2 * n)) →
    ∃ t : ℕ, 0 < t ∧ step^[t] n < n

/-- An initial double whose output has both indices 4 and 2. -/
def H2 : Prop := ∀ n : ℕ, (if n % 5 = 0 then 70 < n else 23 < n) →
  step n = 2 * n → 4 ∈ indices (2 * n) → 2 ∈ indices (2 * n) →
    ∃ t : ℕ, 0 < t ∧ step^[t] n < n

theorem large_descent (h1 : H1) (h2 : H2) (n : ℕ) (hn : NeedsDescent n) :
    ∃ t : ℕ, 0 < t ∧ step^[t] n < n := by
  have h5 : 5 < n := by
    unfold NeedsDescent at hn
    split at hn <;> omega
  by_cases hs : CanShift n
  · exact ⟨1, by decide, step_lt_self_of_canShift (by omega) hs⟩
  have hd := step_of_not_canShift hs
  by_cases h01 : 0 ∈ indices (2 * n) ∨ 1 ∈ indices (2 * n)
  · exact h1 n hn hd h01
  by_cases h42 : 4 ∈ indices (2 * n) ∧ 2 ∈ indices (2 * n)
  · exact h2 n hn hd h42.1 h42.2
  have hmin : ∀ k ∈ indices (2 * n), 2 ≤ k := by
    intro k hk
    by_contra! h
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with rfl | rfl
    · exact h01 (Or.inl hk)
    · exact h01 (Or.inr hk)
  exact ⟨3, by decide, local_three_step_descent_min_two h5 hd hmin h42⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399721.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn0
    by_cases h5 : n % 5 = 0
    · simp only [h5, ↓reduceIte]
      by_cases hle : n ≤ 70
      · exact base_div5 hn0 hle h5
      · obtain ⟨t₁, _, hlt⟩ := large_descent h1 h2 n (by simp [NeedsDescent, h5]; omega)
        have hpos₁ : 0 < step^[t₁] n := iter_step_pos t₁ hn0
        have h5₁ : (step^[t₁] n) % 5 = 0 := (iter_step_mod5_iff t₁ n).mpr h5
        obtain ⟨t₂, ht₂⟩ := ih (step^[t₁] n) hlt hpos₁
        simp only [h5₁, ↓reduceIte] at ht₂
        refine ⟨t₂ + t₁, ?_⟩
        rwa [Function.iterate_add_apply]
    · simp only [h5, ↓reduceIte]
      by_cases hle : n ≤ 23
      · exact base_ndiv5 hn0 hle h5
      · obtain ⟨t₁, _, hlt⟩ := large_descent h1 h2 n (by simp [NeedsDescent, h5]; omega)
        have hpos₁ : 0 < step^[t₁] n := iter_step_pos t₁ hn0
        have h5₁ : (step^[t₁] n) % 5 ≠ 0 := fun h => h5 ((iter_step_mod5_iff t₁ n).mp h)
        obtain ⟨t₂, ht₂⟩ := ih (step^[t₁] n) hlt hpos₁
        simp only [h5₁, ↓reduceIte] at ht₂
        refine ⟨t₂ + t₁, ?_⟩
        rwa [Function.iterate_add_apply]

end OMA.R_oeis_a399721_R3
