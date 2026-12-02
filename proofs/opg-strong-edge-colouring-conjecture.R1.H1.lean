import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1

-- Step opg-strong-edge-colouring-conjecture.R1.H1: hypothesis H1 of reduction opg-strong-edge-colouring-conjecture.R1
-- Credit: @WildPickledPepper

namespace StrongEdgeStep

open OMA.S_opg_strong_edge_colouring_conjecture
open Finset

private def conflicts {V : Type*} (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  e ≠ f ∧ ∃ x ∈ (e : Sym2 V), ∃ y ∈ (f : Sym2 V), x = y ∨ G.Adj x y

private theorem conflicts_symm {V : Type*} (G : SimpleGraph V) :
    Std.Symm (conflicts G) := by
  constructor
  rintro e f ⟨hne, x, hx, y, hy, h⟩
  exact ⟨hne.symm, y, hy, x, hx, h.elim (Or.inl ∘ Eq.symm) (fun h => Or.inr h.symm)⟩

private theorem strong_of_conflicts {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (c : G.edgeSet → Fin m) (hc : ∀ e f, conflicts G e f → c e ≠ c f) :
    IsStrongEdgeColouring G c := by
  intro e f hef hcol x hx y hy
  exact ⟨fun h => hc e f ⟨hef, x, hx, y, hy, Or.inl h⟩ hcol,
    fun h => hc e f ⟨hef, x, hx, y, hy, Or.inr h⟩ hcol⟩

private theorem greedy {E C : Type*} [DecidableEq E] [Fintype C] [DecidableEq C]
    (r : E → E → Prop) [DecidableRel r] (hsymm : Std.Symm r)
    (h : ∀ e, ¬ r e e) (c₀ : E → C) (s : Finset E)
    (hbound : ∀ e ∈ s, #{f ∈ s | r e f} < Fintype.card C) :
    ∃ c : E → C, ∀ e ∈ s, ∀ f ∈ s, r e f → c e ≠ c f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨c₀, by simp⟩
  | @insert e s he ih =>
    obtain ⟨c, hc⟩ := ih fun a ha =>
      (card_le_card (filter_subset_filter _ (subset_insert e s))).trans_lt
        (hbound a (mem_insert_of_mem ha))
    let forbidden := ({f ∈ s | r e f}).image c
    have hf : #forbidden < Fintype.card C :=
      card_image_le.trans_lt ((card_le_card (filter_subset_filter _ (subset_insert e s))).trans_lt
        (hbound e (mem_insert_self e s)))
    obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card
      (show #forbidden < #(univ : Finset C) by simpa using hf)
    have hd : ∀ x ∈ s, r e x → k ≠ c x := by
      intro x hx hr eq
      exact hk (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hr⟩, eq.symm⟩)
    refine ⟨Function.update c e k, ?_⟩
    intro a ha b hb hr
    by_cases hae : a = e
    · subst a
      have hbe : b ≠ e := fun hbe => h e (hbe ▸ hr)
      simpa [Function.update_of_ne hbe] using hd b ((mem_insert.mp hb).resolve_left hbe) hr
    · have ha' := (mem_insert.mp ha).resolve_left hae
      by_cases hbe : b = e
      · subst b
        simpa [Function.update_of_ne hae] using (hd a ha' (hsymm.symm a e hr)).symm
      · simpa [Function.update_of_ne hae, Function.update_of_ne hbe] using
          hc a ha' b ((mem_insert.mp hb).resolve_left hbe) hr

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def incident (v : V) : Finset G.edgeSet :=
  univ.filter fun e => v ∈ (e : Sym2 V)

private theorem incident_card (v : V) :
    #(incident G v) = G.degree v := by
  classical
  rw [← G.card_incidenceFinset_eq_degree v]
  apply card_bij (s := incident G v) (t := G.incidenceFinset v)
    (fun (e : G.edgeSet) _ => e.val)
  · intro e he
    exact (G.mem_incidenceFinset _ _).2 ((G.edge_mem_incidenceSet_iff).2
      (mem_filter.mp he).2)
  · intro e₁ _ e₂ _ he
    exact Subtype.ext he
  · intro e he
    have hm := (G.mem_incidenceFinset _ _).1 he
    exact ⟨⟨e, hm.1⟩, mem_filter.mpr ⟨mem_univ _, hm.2⟩, rfl⟩

private def branch (v w : V) : Finset G.edgeSet :=
  (incident G v).filter fun e => w ∉ (e : Sym2 V)

private theorem branch_card_le {v w : V} (hvw : G.Adj v w) {d : ℕ}
    (hdeg : G.degree v ≤ d + 1) : #(branch G v w) ≤ d := by
  classical
  let e : G.edgeSet := ⟨s(v, w), hvw⟩
  have he : e ∈ incident G v := by simp [incident, e]
  have hs : branch G v w ⊆ (incident G v).erase e := by
    intro f hf
    obtain ⟨hf, hn⟩ := mem_filter.mp hf
    exact mem_erase.mpr ⟨fun h => hn (by simp [h, e]), hf⟩
  exact (card_le_card hs).trans (by rw [card_erase_of_mem he, incident_card]; omega)

private def side (v w : V) : Finset G.edgeSet :=
  branch G v w ∪ ((G.neighborFinset v).erase w).biUnion (fun z => branch G z v)

private theorem side_card_le {v w : V} (hvw : G.Adj v w) {d : ℕ}
    (hdeg : ∀ x, G.degree x ≤ d + 1) : #(side G v w) ≤ d + d * d := by
  classical
  have hn : w ∈ G.neighborFinset v := by simpa using hvw
  have hs : #((G.neighborFinset v).erase w) ≤ d := by
    rw [card_erase_of_mem hn, G.card_neighborFinset_eq_degree]
    have := hdeg v
    omega
  have hu : #(((G.neighborFinset v).erase w).biUnion (fun z => branch G z v)) ≤ d * d := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => d) ?_).trans ?_)
    · intro z hz
      exact branch_card_le G ((G.mem_neighborFinset _ _).mp (mem_erase.mp hz).2).symm (hdeg z)
    · simpa using Nat.mul_le_mul_right d hs
  exact (card_union_le _ _).trans (Nat.add_le_add (branch_card_le G hvw (hdeg v)) hu)

private theorem conflict_cover {v w : V} (hvw : G.Adj v w) (f : G.edgeSet)
    (hf : conflicts G (⟨s(v, w), hvw⟩ : G.edgeSet) f) :
    f ∈ side G v w ∪ side G w v := by
  classical
  obtain ⟨hne, x, hx, y, hy, hxy⟩ := hf
  have hboth : ¬ (v ∈ (f : Sym2 V) ∧ w ∈ (f : Sym2 V)) := by
    rintro ⟨hv, hw⟩
    exact hne (Subtype.ext ((Sym2.mem_and_mem_iff hvw.ne).mp ⟨hv, hw⟩).symm)
  have hlocal : ∀ (a b : V),
      (a = y ∨ G.Adj a y) → a ∈ (f : Sym2 V) ∨ y = b ∨ f ∈ side G a b := by
    intro a b ha
    by_cases hfa : a ∈ (f : Sym2 V)
    · exact Or.inl hfa
    by_cases hyb : y = b
    · exact Or.inr (Or.inl hyb)
    refine Or.inr (Or.inr (mem_union_right _ (mem_biUnion.mpr ⟨y, ?_, ?_⟩)))
    · exact mem_erase.mpr ⟨hyb, (G.mem_neighborFinset _ _).2
        (ha.resolve_left (fun h => hfa (h ▸ hy)))⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, hfa⟩
  by_cases hv : v ∈ (f : Sym2 V)
  · exact mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv⟩, fun hw => hboth ⟨hv, hw⟩⟩))
  by_cases hw : w ∈ (f : Sym2 V)
  · exact mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw⟩, hv⟩))
  rcases Sym2.mem_iff.mp hx with hxv | hxw
  · rw [hxv] at hxy
    exact mem_union_left _ ((hlocal v w hxy).resolve_left hv |>.resolve_left
      (fun h => hw (h ▸ hy)))
  · rw [hxw] at hxy
    exact mem_union_right _ ((hlocal w v hxy).resolve_left hw
      |>.resolve_left (fun h => hv (h ▸ hy)))

private theorem strong_of_maxDegree_two (hdeg : G.maxDegree ≤ 2) :
    ∃ c : G.edgeSet → Fin 5, IsStrongEdgeColouring G c := by
  classical
  have hd (v : V) : G.degree v ≤ 1 + 1 := (G.degree_le_maxDegree v).trans hdeg
  have hbound (e : G.edgeSet) : #{f | conflicts G e f} < Fintype.card (Fin 5) := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h v w =>
      have hvw : G.Adj v w := he
      have hb := (card_union_le _ _).trans (Nat.add_le_add
        (side_card_le G hvw hd) (side_card_le G hvw.symm hd))
      exact (card_le_card (fun f hf => conflict_cover G hvw f (mem_filter.mp hf).2)).trans_lt
        (hb.trans_lt (by decide))
  obtain ⟨c, hc⟩ := greedy (conflicts G) (conflicts_symm G) (fun _ h => h.1 rfl)
    (fun _ => (0 : Fin 5)) univ (fun e _ => hbound e)
  exact ⟨c, strong_of_conflicts G c (fun e f => hc e (mem_univ e) f (mem_univ f))⟩

private def validOn {V : Type*} (G : SimpleGraph V) {m : ℕ}
    (s : Finset G.edgeSet) (c : G.edgeSet → Fin m) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, conflicts G e f → c e ≠ c f

omit [Fintype V] [DecidableRel G.Adj] in
open Classical in
private theorem extend {m : ℕ} (s t : Finset G.edgeSet) (c : G.edgeSet → Fin m)
    (hc : validOn G s c) (hst : Disjoint s t)
    (hb : ∀ e ∈ t, #{f ∈ s ∪ t | conflicts G e f} < m) :
    ∃ c' : G.edgeSet → Fin m, validOn G (s ∪ t) c' ∧ ∀ e ∈ s, c' e = c e := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨c, by simpa using hc, fun _ _ => rfl⟩
  | @insert e t he ih =>
    have hest : e ∉ s ∪ t := by
      exact fun hm => (mem_union.mp hm).elim
        (fun hs => Finset.disjoint_left.mp hst hs (mem_insert_self e t)) he
    obtain ⟨a, ha, hagree⟩ := ih
      (hst.mono_right (subset_insert _ _))
      (fun f hf => (card_le_card (filter_subset_filter _
        (union_subset_union_right (subset_insert _ _)))).trans_lt
          (hb f (mem_insert_of_mem hf)))
    let forbidden := ({f ∈ s ∪ t | conflicts G e f}).image a
    have hf : #forbidden < #(univ : Finset (Fin m)) := by
      rw [card_univ, Fintype.card_fin]
      have hsub : s ∪ t ⊆ s ∪ insert e t := union_subset_union_right (subset_insert _ _)
      exact card_image_le.trans_lt ((card_le_card (filter_subset_filter _ hsub)).trans_lt
        (hb e (mem_insert_self _ _)))
    obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hf
    have hk' : ∀ f ∈ s ∪ t, conflicts G e f → k ≠ a f := by
      intro f hf hr eq
      exact hk (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, hr⟩, eq.symm⟩)
    refine ⟨Function.update a e k, ?_, ?_⟩
    · rw [union_insert]
      intro f hf g hg hfg
      by_cases hfe : f = e
      · subst f
        simpa [Function.update_of_ne hfg.1.symm] using
          hk' g ((mem_insert.mp hg).resolve_left hfg.1.symm) hfg
      · have hf' := (mem_insert.mp hf).resolve_left hfe
        by_cases hge : g = e
        · subst g
          simpa [Function.update_of_ne hfe] using
            (hk' f hf' ((conflicts_symm G).symm f e hfg)).symm
        · simpa [Function.update_of_ne hfe, Function.update_of_ne hge] using
            ha f hf' g ((mem_insert.mp hg).resolve_left hge) hfg
    · intro f hf
      simpa [Function.update_of_ne (show f ≠ e from fun h => hest
        (mem_union_left _ (h ▸ hf : e ∈ s)))] using hagree f hf

omit [Fintype V] [DecidableRel G.Adj] in
open Classical in
private theorem extend_of_count_add {m : ℕ} (s t : Finset G.edgeSet)
    (c : G.edgeSet → Fin m) (hs : validOn G s c) (hst : Disjoint s t)
    (h : ∀ e ∈ t, #{f ∈ s | conflicts G e f} + #t ≤ m) :
    ∃ c' : G.edgeSet → Fin m, validOn G (s ∪ t) c' := by
  refine (extend G s t c hs hst (fun e he => ?_)).imp (fun _ hh => hh.1)
  have ht : #{f ∈ t | conflicts G e f} ≤ #t - 1 := by
    rw [← card_erase_of_mem he]
    exact card_le_card (fun f hf => mem_erase.mpr ⟨(mem_filter.mp hf).2.1.symm, (mem_filter.mp hf).1⟩)
  have hp := card_pos.mpr ⟨e, he⟩
  have hb := h e he
  rw [filter_union]
  exact (card_union_le _ _).trans_lt (by omega)

private def outside (D : Finset V) : SimpleGraph V :=
  G.deleteEdges {e | ∃ x ∈ e, x ∈ D}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem outside_adj {D : Finset V} {u v : V} :
    (outside G D).Adj u v ↔ G.Adj u v ∧ u ∉ D ∧ v ∉ D := by
  simp [outside, Sym2.mem_iff, or_and_right, forall_and]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem outside_le (D : Finset V) : outside G D ≤ G :=
  G.deleteEdges_le _

private def kept (D : Finset V) : Finset G.edgeSet :=
  univ.filter fun e => ∀ x ∈ (e : Sym2 V), x ∉ D

private theorem mem_kept_iff (D : Finset V) (e : G.edgeSet) :
    e ∈ kept G D ↔ (e : Sym2 V) ∈ (outside G D).edgeSet := by
  simp [kept, outside, SimpleGraph.edgeSet_deleteEdges, e.property]

private def exteriorNeighbors (D : Finset V) (v w : V) : Finset V :=
  ((G.neighborFinset v).erase w).filter fun z => z ∉ D

private def exteriorSide (D : Finset V) (v w : V) : Finset G.edgeSet :=
  (if v ∈ D then ∅ else branch G v w) ∪
    (exteriorNeighbors G D v w).biUnion fun z => branch G z v

private theorem side_to_exterior {D : Finset V} {v w : V} {f : G.edgeSet}
    (hk : f ∈ kept G D) (hs : f ∈ side G v w) :
    f ∈ exteriorSide G D v w := by
  have hout := (mem_filter.mp hk).2
  rcases mem_union.mp hs with hf | hf
  · have hv : v ∉ D := hout v (mem_filter.mp (mem_filter.mp hf).1).2
    exact mem_union_left _ (by simpa [hv] using hf)
  · obtain ⟨z, hz, hf⟩ := mem_biUnion.mp hf
    have hzout : z ∉ D := hout z (mem_filter.mp (mem_filter.mp hf).1).2
    exact mem_union_right _ (mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨hz, hzout⟩, hf⟩)

private theorem exteriorSide_card_inside {D : Finset V} {v w : V} (hv : v ∈ D)
    (hd : ∀ x, G.degree x ≤ 3) :
    #(exteriorSide G D v w) ≤ 2 * #(exteriorNeighbors G D v w) := by
  rw [exteriorSide, if_pos hv, empty_union]
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 2) ?_).trans ?_)
  · intro z hz
    have hz' := (G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_filter.mp hz).1).2
    exact branch_card_le G hz'.symm (hd z)
  · simp [Nat.mul_comm]

private theorem exteriorSide_subset_side (D : Finset V) (v w : V) :
    exteriorSide G D v w ⊆ side G v w := by
  intro e he
  rcases mem_union.mp he with hv | hb
  · apply mem_union_left
    by_cases hd : v ∈ D
    · simp [hd] at hv
    · simpa [hd] using hv
  · apply mem_union_right
    obtain ⟨z, hz, he⟩ := mem_biUnion.mp hb
    exact mem_biUnion.mpr ⟨z, (mem_filter.mp hz).1, he⟩

open Classical in
private theorem conflicts_card_kept {D : Finset V} {v w : V} (hvw : G.Adj v w) :
    #{f ∈ kept G D | conflicts G (⟨s(v, w), hvw⟩ : G.edgeSet) f} ≤
      #(exteriorSide G D v w) + #(exteriorSide G D w v) := by
  refine (card_le_card (t := exteriorSide G D v w ∪ exteriorSide G D w v) ?_).trans
    (card_union_le _ _)
  intro f hf
  obtain ⟨hk, hcf⟩ := mem_filter.mp hf
  exact (mem_union.mp (conflict_cover G hvw f hcf)).elim
    (fun h => mem_union_left _ (side_to_exterior G hk h))
    (fun h => mem_union_right _ (side_to_exterior G hk h))

private theorem neighborFinset_eq_three {v a b c : V} (hd : G.degree v = 3)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : G.neighborFinset v = {a, b, c} := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa
  have he : #({a, b, c} : Finset V) = 3 := by simp [hab, hac, hbc]
  exact (eq_of_subset_of_card_le hsub (by rw [he, G.card_neighborFinset_eq_degree, hd])).symm

private theorem lift_outside {D : Finset V} {m : ℕ}
    (c : (outside G D).edgeSet → Fin m) (hc : IsStrongEdgeColouring (outside G D) c)
    (default : Fin m) :
    ∃ a : G.edgeSet → Fin m, validOn G (kept G D) a := by
  classical
  let a (e : G.edgeSet) : Fin m :=
    if h : (e : Sym2 V) ∈ (outside G D).edgeSet then c ⟨e.val, h⟩ else default
  refine ⟨a, ?_⟩
  rintro e he f hf ⟨hef, x, hx, y, hy, hxy⟩
  have he' := (mem_kept_iff G D e).mp he
  have hf' := (mem_kept_iff G D f).mp hf
  have hx' := (mem_filter.mp he).2 x hx
  have hy' := (mem_filter.mp hf).2 y hy
  simp only [a, dif_pos he', dif_pos hf']
  intro eq
  have hne : (⟨e.val, he'⟩ : (outside G D).edgeSet) ≠ ⟨f.val, hf'⟩ :=
    fun h => hef (Subtype.ext (congrArg (fun z : (outside G D).edgeSet => z.val) h))
  obtain ⟨hneq, hna⟩ := hc _ _ hne eq x hx y hy
  exact hxy.elim hneq (fun h => hna (outside_adj G |>.mpr ⟨h, hx', hy'⟩))

private theorem extend_low_degree {v : V} (hv : G.degree v ≤ 2)
    (hd : ∀ x, G.degree x ≤ 3)
    (c : (outside G {v}).edgeSet → Fin 10) (hc : IsStrongEdgeColouring (outside G {v}) c) :
    ∃ c' : G.edgeSet → Fin 10, IsStrongEdgeColouring G c' := by
  classical
  have hpartition : kept G {v} ∪ incident G v = univ := by
    ext e
    simp only [kept, incident, mem_union, mem_filter, mem_univ, true_and, iff_true,
      mem_singleton]
    by_cases h : v ∈ (e : Sym2 V)
    · exact Or.inr h
    · exact Or.inl fun x hx he => h (he ▸ hx)
  have hdisj : Disjoint (kept G {v}) (incident G v) := by
    refine Finset.disjoint_left.mpr (fun e ha hb => ?_)
    exact (mem_filter.mp ha).2 v (mem_filter.mp hb).2 (mem_singleton_self _)
  have hbound (e : G.edgeSet) (he : e ∈ incident G v) :
      #{f ∈ kept G {v} ∪ incident G v | conflicts G e f} < 10 := by
    have hve : v ∈ (e : Sym2 V) := (mem_filter.mp he).2
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
    have hvw : G.Adj v w := by
      rw [← SimpleGraph.mem_edgeSet, ← hw]
      exact e.property
    have hew : e = ⟨s(v, w), hvw⟩ := Subtype.ext hw
    let next := ((G.neighborFinset v).erase w).biUnion (fun z => branch G z v)
    have hn' : w ∈ G.neighborFinset v := by simpa using hvw
    have hn : #((G.neighborFinset v).erase w) ≤ 1 := by
      rw [card_erase_of_mem hn', G.card_neighborFinset_eq_degree]
      omega
    have hnext : #next ≤ 2 := by
      apply card_biUnion_le.trans
      refine (sum_le_sum (g := fun _ => 2) ?_).trans ?_
      · intro z hz
        exact branch_card_le G ((G.mem_neighborFinset _ _).mp (mem_erase.mp hz).2).symm (hd z)
      · simpa using Nat.mul_le_mul_right 2 hn
    have hsub : {f ∈ kept G {v} ∪ incident G v | conflicts G e f} ⊆
        branch G v w ∪ next ∪ side G w v := by
      intro f hf
      exact conflict_cover G hvw f (hew ▸ (mem_filter.mp hf).2)
    have hs : #(side G w v) ≤ 6 := side_card_le G hvw.symm (d := 2) hd
    have hb : #(branch G v w) ≤ 1 := branch_card_le G hvw hv
    have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hb hnext)) hs))
    omega
  obtain ⟨a, ha⟩ := lift_outside G c hc (0 : Fin 10)
  obtain ⟨c', hc', _⟩ := extend G (kept G {v}) (incident G v) a ha hdisj hbound
  rw [hpartition] at hc'
  exact ⟨c', strong_of_conflicts G c' (fun e f => hc' e (mem_univ _) f (mem_univ _))⟩

omit [DecidableEq V] in
open Classical in
private theorem card_outside_lt {D : Finset V} {u v : V}
    (huv : G.Adj u v) (hu : u ∈ D) :
    #(outside G D).edgeFinset < #G.edgeFinset := by
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨SimpleGraph.edgeFinset_mono (outside_le G D), ?_⟩)
  intro heq
  have hmem : s(u, v) ∈ (outside G D).edgeFinset := by
    rw [heq]
    simpa using huv
  exact ((outside_adj G).mp (by simpa using hmem)).2.1 hu

open Classical in
/-- A minimal counterexample can have isolated vertices, but all endpoints of
edges must have degree three. The final argument may delete any vertex set
that meets at least one edge. -/
private theorem ten_from_regular
    (regular :
      ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        (∀ v ∈ H.support, H.degree v = 3) →
        H.edgeFinset.Nonempty →
        (∀ D : Finset V, (∃ u ∈ D, ∃ v, H.Adj u v) →
          ∃ c : (outside H D).edgeSet → Fin 10, IsStrongEdgeColouring (outside H D) c) →
        ∃ c : H.edgeSet → Fin 10, IsStrongEdgeColouring H c)
    (hdeg : ∀ v, G.degree v ≤ 3) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have hmain (n : ℕ) : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = n → (∀ v, H.degree v ≤ 3) →
      ∃ c : H.edgeSet → Fin 10, IsStrongEdgeColouring H c := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H _ hcard hdeg
      have smaller (D : Finset V) (hD : ∃ u ∈ D, ∃ v, H.Adj u v) :
          ∃ c : (outside H D).edgeSet → Fin 10, IsStrongEdgeColouring (outside H D) c := by
        obtain ⟨u, hu, v, huv⟩ := hD
        have hlt := card_outside_lt H huv hu
        rw [hcard] at hlt
        exact ih _ hlt (outside H D) rfl
          (fun v => ((outside H D).degree_le_of_le (outside_le H D)).trans (hdeg v))
      by_cases hne : H.edgeFinset.Nonempty
      · by_cases hr : ∀ v ∈ H.support, H.degree v = 3
        · exact regular H hr hne smaller
        · push Not at hr
          obtain ⟨v, hvs, hv⟩ := hr
          obtain ⟨w, hw⟩ := (H.mem_support).mp hvs
          obtain ⟨c, hc⟩ := smaller {v} ⟨v, mem_singleton_self v, w, hw⟩
          exact extend_low_degree H (by have := hdeg v; omega) hdeg c hc
      · refine ⟨fun _ => 0, fun e => ?_⟩
        have he : (e : Sym2 V) ∈ H.edgeFinset := H.mem_edgeFinset.mpr e.property
        exact (hne ⟨e, he⟩).elim
  exact hmain _ G rfl hdeg

private theorem regular_has_shortest_cycle
    (hreg : ∀ v ∈ G.support, G.degree v = 3) (hne : G.edgeFinset.Nonempty) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ G.girth = p.length := by
  classical
  apply SimpleGraph.exists_girth_eq_length.mpr
  intro hac
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | h a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    let _ : Nonempty V := ⟨a⟩
    obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
    have hpos : 0 < p.length := by
      have hle := hmax a b (SimpleGraph.Walk.cons hab .nil) (by
        simp [SimpleGraph.Walk.cons_isPath_iff, hab.ne])
      simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hle
    have hnil : ¬ p.Nil := fun hp0 => (Nat.ne_of_gt hpos) (by simpa using hp0)
    have hadj := p.adj_snd hnil
    have hone : G.degree u = 1 := by
      rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
      refine ⟨p.snd, hadj, fun w huw => ?_⟩
      apply hac.eq_snd_of_adj_start hp huw
      by_contra wout
      have hle := hmax w v (.cons huw.symm p) (hp.cons wout)
      simp at hle
    have hthree := hreg u ((G.mem_support).mpr ⟨_, hadj⟩)
    omega

private def cycleVertices {v : V} {p : G.Walk v v} (hp : p.IsCycle) : Fin p.length ↪ V :=
  ⟨fun i => p.getVert i, fun i j h => Fin.ext
    (hp.getVert_injOn' (by have := i.isLt; simpa only [Set.mem_ofPred_eq] using
          (by omega : i.val ≤ p.length - 1))
      (by have := j.isLt; simpa only [Set.mem_ofPred_eq] using
          (by omega : j.val ≤ p.length - 1))
      h)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem cycleVertices_adj {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    [NeZero p.length] (i : Fin p.length) :
    G.Adj (cycleVertices G hp i) (cycleVertices G hp (i + 1)) := by
  have hn := hp.three_le_length
  have h := p.adj_getVert_succ i.isLt
  change G.Adj (p.getVert i.val) (p.getVert (i + 1 : Fin p.length).val)
  have hone : (1 : Fin p.length).val = 1 :=
    (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
  by_cases he : i.val + 1 = p.length
  · have hl : (i + 1 : Fin p.length).val = 0 := by
      rw [Fin.val_add, hone, he, Nat.mod_self]
    rw [hl, SimpleGraph.Walk.getVert_zero]
    simpa [he] using h
  · have hl : (i + 1 : Fin p.length).val = i.val + 1 := by
      rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    rw [hl]
    exact h

section CycleGeometry

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
open scoped Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n ↪ V}

private def cycleArc (h : ∀ i, G.Adj (z i) (z (i + 1))) (i : Fin n) :
    (k : ℕ) → G.Walk (z i) (z (i + (k : Fin n)))
  | 0 => SimpleGraph.Walk.nil.copy rfl (by simp)
  | k + 1 => ((cycleArc h i k).concat (h (i + (k : Fin n)))).copy rfl
      (by simp [Nat.cast_succ, add_assoc])

private theorem cycleArc_length (h : ∀ i, G.Adj (z i) (z (i + 1))) (i : Fin n) (k : ℕ) :
    (cycleArc G h i k).length = k := by
  induction k with
  | zero => simp [cycleArc]
  | succ k ih => simp [cycleArc, ih]

private theorem mem_cycleArc (h : ∀ i, G.Adj (z i) (z (i + 1))) (i : Fin n)
    (k : ℕ) (v : V) :
    v ∈ (cycleArc G h i k).support ↔ ∃ l ≤ k, v = z (i + (l : Fin n)) := by
  induction k with
  | zero => simp [cycleArc]
  | succ k ih =>
    rw [cycleArc, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_concat]
    simp only [List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨l, hl, rfl⟩ | hv)
      · exact ⟨l, hl.trans (Nat.le_succ _), rfl⟩
      · exact ⟨k + 1, le_rfl, by simpa [Nat.cast_succ, add_assoc] using hv⟩
    · rintro ⟨l, hl, rfl⟩
      by_cases he : l = k + 1
      · exact Or.inr (by simp [he, Nat.cast_succ, add_assoc])
      · exact Or.inl ⟨l, by omega, rfl⟩

private theorem cycleArc_isPath (h : ∀ i, G.Adj (z i) (z (i + 1))) (i : Fin n)
    {k : ℕ} (hk : k < n) : (cycleArc G h i k).IsPath := by
  induction k with
  | zero => simp [cycleArc]
  | succ k ih =>
    rw [cycleArc, SimpleGraph.Walk.isPath_copy]
    apply (ih (Nat.lt_of_succ_lt hk)).concat
    intro hv
    obtain ⟨l, hl, he⟩ := (mem_cycleArc G h i k _).mp hv
    have eq : ((k + 1 : ℕ) : Fin n) = (l : Fin n) := by
      apply add_left_cancel (a := i)
      simpa [Nat.cast_succ, add_assoc] using z.injective he
    have := congrArg Fin.val eq
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt hk,
      Nat.mod_eq_of_lt (show l < n by omega)] at this
    omega

private theorem cycleArc_between (h : ∀ i, G.Adj (z i) (z (i + 1)))
    (i j : Fin n) (k : ℕ) (hk : k < n) (hij : i + (k : Fin n) = j) :
    ∃ p : G.Walk (z i) (z j), p.IsPath ∧ p.length = k ∧
      ∀ a ∈ p.support, a ∈ Set.range z := by
  refine ⟨(cycleArc G h i k).copy rfl (congrArg z hij), ?_, ?_, ?_⟩
  · simpa using cycleArc_isPath G h i hk
  · simpa using cycleArc_length G h i k
  · intro a ha
    rw [SimpleGraph.Walk.support_copy, mem_cycleArc] at ha
    obtain ⟨l, _, rfl⟩ := ha
    exact ⟨_, rfl⟩

private theorem cycleArc_both (h : ∀ i, G.Adj (z i) (z (i + 1))) {i j : Fin n}
    (hne : i ≠ j) :
    ∃ p q : G.Walk (z i) (z j),
      p.IsPath ∧ q.IsPath ∧ p.length = (j - i).val ∧ q.length = n - (j - i).val ∧
      (∀ a ∈ p.support, a ∈ Set.range z) ∧ (∀ a ∈ q.support, a ∈ Set.range z) := by
  let d := (j - i).val
  have hd : d < n := (j - i).isLt
  have hd₀ : d ≠ 0 := by
    intro he
    have hji : j - i = 0 := Fin.ext he
    exact hne ((sub_eq_zero.mp hji).symm)
  have hc : (d : Fin n) = j - i := Fin.cast_val_eq_self _
  have h₁ : i + (d : Fin n) = j := by rw [hc, add_comm i, sub_add_cancel]
  have h₂ : j + (↑(n - d) : Fin n) = i := by
    have hs : (↑(n - d) : Fin n) + (d : Fin n) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hd.le, Fin.natCast_self]
    apply add_right_cancel (b := (d : Fin n))
    rw [add_assoc, hs, add_zero, h₁]
  obtain ⟨p, hp, hplen, hps⟩ := cycleArc_between G h i j d hd h₁
  obtain ⟨q, hq, hqlen, hqs⟩ := cycleArc_between G h j i (n - d) (by omega) h₂
  refine ⟨p, q.reverse, hp, hq.reverse, hplen, by simpa using hqlen, hps, ?_⟩
  simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hqs

private theorem gap_one_iff {i j : Fin n} : (j - i).val = 1 → j = i + 1 := by
  intro hg
  have he : j - i = (1 : Fin n) :=
    Fin.ext (by rw [Fin.val_one', ← hg, Nat.mod_eq_of_lt (j - i).isLt])
  rw [← he, add_comm i, sub_add_cancel]

private theorem complementary_gap_one {i j : Fin n} (h : n - (j - i).val = 1) :
    i = j + 1 := by
  have hd := (j - i).isLt
  have hs : (j - i).val + 1 = n := by omega
  have ha : (j - i) + 1 = 0 := by
    have h1 : (1 : Fin n) = ((1 : ℕ) : Fin n) := rfl
    rw [h1, ← Fin.cast_val_eq_self (j - i), ← Nat.cast_add, hs, Fin.natCast_self]
  calc
    i = i + ((j - i) + 1) := by rw [ha, add_zero]
    _ = j + 1 := by rw [← add_assoc, add_comm i, sub_add_cancel]

private theorem cycle_chordless (h : ∀ i, G.Adj (z i) (z (i + 1)))
    (hmin : ∀ (a : V) (p : G.Walk a a), p.IsCycle → n ≤ p.length) {i j : Fin n} :
    G.Adj (z i) (z j) ↔ j = i + 1 ∨ i = j + 1 := by
  refine ⟨?_, ?_⟩
  · intro hadj
    have hn : i ≠ j := fun he => hadj.ne (congrArg z he)
    obtain ⟨p, q, hp, _, hlen, _, _, _⟩ := cycleArc_both G h hn
    by_cases hd : (j - i).val = 1
    · exact Or.inl (gap_one_iff hd)
    by_cases hd' : n - (j - i).val = 1
    · exact Or.inr (complementary_gap_one hd')
    let r : G.Walk (z i) (z j) := .cons hadj .nil
    have hr : r.IsPath := by simp [r, SimpleGraph.Walk.cons_isPath_iff, hadj.ne]
    have hrlen : r.length = 1 := rfl
    have hpne : p ≠ r := fun he => hd (hlen.symm.trans (he ▸ hrlen))
    obtain ⟨a, _, _, c, hc, hcle⟩ := hp.exists_isCycle_length_le_add_of_ne hr hpne
    have := hmin a c hc
    have := (j - i).isLt
    omega
  · rintro (rfl | rfl)
    · exact h i
    · exact (h j).symm

private theorem shortcut_gap (h : ∀ i, G.Adj (z i) (z (i + 1)))
    (hmin : ∀ (a : V) (p : G.Walk a a), p.IsCycle → n ≤ p.length)
    {i j : Fin n} (hne : i ≠ j) {q : G.Walk (z i) (z j)} (hq : q.IsPath)
    (hout : ∃ a ∈ q.support, a ∉ Set.range z) :
    n ≤ (j - i).val + q.length ∧ n ≤ (n - (j - i).val) + q.length := by
  obtain ⟨p, r, hp, hr, hplen, hrlen, hps, hrs⟩ := cycleArc_both G h hne
  obtain ⟨a, ha, haout⟩ := hout
  have h₁ : p ≠ q := fun he => haout (hps a (he.symm ▸ ha))
  have h₂ : r ≠ q := fun he => haout (hrs a (he.symm ▸ ha))
  obtain ⟨b, _, _, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq h₁
  obtain ⟨b', _, _, c', hc', hcl'⟩ := hr.exists_isCycle_length_le_add_of_ne hq h₂
  exact ⟨(hmin b c hc).trans (by simpa only [hplen] using hcl),
    (hmin b' c' hc').trans (by simpa only [hrlen] using hcl')⟩

end CycleGeometry

private structure CycleSpokes (G : SimpleGraph V) (n : ℕ) [NeZero n] where
  vertex : Fin n ↪ V
  tip : Fin n → V
  ring : ∀ i, G.Adj (vertex i) (vertex (i + 1))
  off : ∀ i, tip i ∉ Set.range vertex
  neighbors : ∀ i a, G.Adj (vertex i) a ↔
    a = vertex (i + 1) ∨ a = vertex (i - 1) ∨ a = tip i

open scoped Fin.NatCast in
private theorem fin_one_add_one {n : ℕ} [NeZero n] : (1 : Fin n) + 1 = 2 := by
  change ((1 : ℕ) : Fin n) + ((1 : ℕ) : Fin n) = ((2 : ℕ) : Fin n)
  rw [← Nat.cast_add]

private theorem neighbors_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 ≠ i - 1 := by
  intro he
  have hs : i + ((1 : Fin n) + 1) = i := by rw [← add_assoc, he, sub_add_cancel]
  have htwo : (2 : Fin n) = 0 := add_left_cancel
    (by simpa only [fin_one_add_one, add_zero] using hs : i + (2 : Fin n) = i + 0)
  have hval := congrArg Fin.val htwo
  change 2 % n = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

private theorem cycle_has_spokes {n : ℕ} [NeZero n] (hn : 3 ≤ n) (z : Fin n ↪ V)
    (hreg : ∀ v ∈ G.support, G.degree v = 3)
    (h : ∀ i, G.Adj (z i) (z (i + 1)))
    (hmin : ∀ (a : V) (p : G.Walk a a), p.IsCycle → n ≤ p.length) :
    ∃ C : CycleSpokes G n, C.vertex = z := by
  classical
  have pick (i : Fin n) : ∃ u, G.Adj (z i) u ∧ u ≠ z (i + 1) ∧ u ≠ z (i - 1) := by
    have hc : #({z (i + 1), z (i - 1)} : Finset V) < #(G.neighborFinset (z i)) := by
      rw [G.card_neighborFinset_eq_degree,
        hreg _ ((G.mem_support).mpr ⟨_, h i⟩), card_pair]
      · decide
      · exact fun he => neighbors_ne hn i (z.injective he)
    obtain ⟨u, hu, hnot⟩ := exists_mem_notMem_of_card_lt_card hc
    exact ⟨u, (G.mem_neighborFinset _ _).mp hu, by simpa using hnot⟩
  choose u hu using pick
  refine ⟨⟨z, u, h, ?_, ?_⟩, rfl⟩
  · rintro i ⟨j, hj⟩
    have hc := (cycle_chordless G h hmin).mp (hj ▸ (hu i).1 : G.Adj (z i) (z j))
    rcases hc with hf | hb
    · exact (hu i).2.1 (hj.symm.trans (congrArg z hf))
    · have hji : j = i - 1 := eq_sub_of_add_eq hb.symm
      exact (hu i).2.2 (hj.symm.trans (congrArg z hji))
  · intro i a
    have hprev : G.Adj (z i) (z (i - 1)) := by simpa using (h (i - 1)).symm
    have hns := neighborFinset_eq_three G (hreg _ ((G.mem_support).mpr ⟨_, h i⟩))
      (h i) hprev (hu i).1
      (fun he => neighbors_ne hn i (z.injective he)) (hu i).2.1.symm (hu i).2.2.symm
    rw [← G.mem_neighborFinset, hns]
    simp

section CycleSpokeGeometry

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

variable {n : ℕ} [NeZero n] (C : CycleSpokes G n)

private theorem spoke_adj (i : Fin n) : G.Adj (C.vertex i) (C.tip i) :=
  (C.neighbors _ _).mpr (Or.inr (Or.inr rfl))

private theorem tip_ne_vertex (i j : Fin n) : C.tip i ≠ C.vertex j :=
  fun he => C.off i ⟨j, he.symm⟩

private theorem tip_eq_bounds
    (hmin : ∀ (a : V) (p : G.Walk a a), p.IsCycle → n ≤ p.length)
    {i j : Fin n} (hij : i ≠ j) (he : C.tip i = C.tip j) :
    n ≤ (j - i).val + 2 ∧ n ≤ (n - (j - i).val) + 2 := by
  have hv : C.vertex i ≠ C.vertex j := fun h => hij (C.vertex.injective h)
  have h₁ := spoke_adj G C i
  have h₂ : G.Adj (C.tip i) (C.vertex j) := by
    rw [he]
    exact (spoke_adj G C j).symm
  let q : G.Walk (C.vertex i) (C.vertex j) := .cons h₁ (.cons h₂ .nil)
  have hq : q.IsPath := by
    simp [q, SimpleGraph.Walk.cons_isPath_iff, h₁.ne, h₂.ne, hv]
  exact shortcut_gap G C.ring hmin hij hq
    ⟨C.tip i, by simp [q], C.off i⟩

private theorem tip_adj_bounds
    (hmin : ∀ (a : V) (p : G.Walk a a), p.IsCycle → n ≤ p.length)
    {i j : Fin n} (hij : i ≠ j) (he : G.Adj (C.tip i) (C.tip j)) :
    n ≤ (j - i).val + 3 ∧ n ≤ (n - (j - i).val) + 3 := by
  have hv : C.vertex i ≠ C.vertex j := fun h => hij (C.vertex.injective h)
  have h₁ := spoke_adj G C i
  have h₂ := (spoke_adj G C j).symm
  let q : G.Walk (C.vertex i) (C.vertex j) := .cons h₁ (.cons he (.cons h₂ .nil))
  have hq : q.IsPath := by
    simp [q, SimpleGraph.Walk.cons_isPath_iff, h₁.ne, h₂.ne, he.ne, hv,
      (tip_ne_vertex G C j i).symm, tip_ne_vertex G C i j]
  exact shortcut_gap G C.ring hmin hij hq
    ⟨C.tip i, by simp [q], C.off i⟩

private theorem tips_injective (hn : 5 ≤ n)
    (hmin : ∀ (a : V) (p : G.Walk a a), p.IsCycle → n ≤ p.length) :
    Function.Injective C.tip := by
  intro i j he
  by_contra hij
  have hb := tip_eq_bounds G C hmin hij he
  have := (j - i).isLt
  omega

private theorem tips_nonadjacent_of_large (hn : 7 ≤ n)
    (hmin : ∀ (a : V) (p : G.Walk a a), p.IsCycle → n ≤ p.length) (i j : Fin n) :
    ¬ G.Adj (C.tip i) (C.tip j) := by
  intro he
  by_cases hij : i = j
  · exact he.ne (congrArg C.tip hij)
  · have hb := tip_adj_bounds G C hmin hij he
    have := (j - i).isLt
    omega

private theorem gap_five :
    ∀ i j : Fin 5, 5 ≤ (j - i).val + 3 → 5 ≤ (5 - (j - i).val) + 3 →
      j = i + 2 ∨ i = j + 2 := by decide

private theorem gap_six :
    ∀ i j : Fin 6, 6 ≤ (j - i).val + 3 → 6 ≤ (6 - (j - i).val) + 3 →
      j = i + 3 := by decide

private theorem tips_adj_five (C₅ : CycleSpokes G 5)
    (hmin : ∀ (a : V) (p : G.Walk a a), p.IsCycle → 5 ≤ p.length)
    {i j : Fin 5} (h : G.Adj (C₅.tip i) (C₅.tip j)) : j = i + 2 ∨ i = j + 2 := by
  have hne : i ≠ j := fun h' => h.ne (congrArg C₅.tip h')
  have hb := tip_adj_bounds G C₅ hmin hne h
  exact gap_five i j hb.1 hb.2

private theorem tips_adj_six (C₆ : CycleSpokes G 6)
    (hmin : ∀ (a : V) (p : G.Walk a a), p.IsCycle → 6 ≤ p.length)
    {i j : Fin 6} (h : G.Adj (C₆.tip i) (C₆.tip j)) : j = i + 3 := by
  have hne : i ≠ j := fun h' => h.ne (congrArg C₆.tip h')
  have hb := tip_adj_bounds G C₆ hmin hne h
  exact gap_six i j hb.1 hb.2

private def rotateCycle (base : Fin n) : CycleSpokes G n := by
  let f : Fin n ≃ Fin n := Equiv.addLeft base
  refine ⟨f.toEmbedding.trans C.vertex, fun i => C.tip (f i), ?_, ?_, ?_⟩
  · intro i
    simpa [f, add_assoc] using C.ring (base + i)
  · rintro i ⟨j, hj⟩
    exact C.off (f i) ⟨f j, hj⟩
  · intro i a
    change G.Adj (C.vertex (base + i)) a ↔
      a = C.vertex (base + (i + 1)) ∨ a = C.vertex (base + (i - 1)) ∨ a = C.tip (base + i)
    rw [C.neighbors, add_assoc, add_sub_assoc]

private theorem rotateCycle_tip (base i : Fin n) :
    (rotateCycle G C base).tip i = C.tip (base + i) := rfl

private theorem rotateCycle_range (base : Fin n) :
    Set.range (rotateCycle G C base).vertex = Set.range C.vertex := by
  ext x
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨base + i, hi⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := (Equiv.addLeft base).surjective i
    exact ⟨j, congrArg C.vertex hj⟩

end CycleSpokeGeometry

section CycleEdges

variable {n : ℕ} [NeZero n] (C : CycleSpokes G n)

private def cycleSet : Finset V := univ.map C.vertex

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
private theorem mem_cycleSet (v : V) : v ∈ cycleSet G C ↔ v ∈ Set.range C.vertex := by
  simp [cycleSet, Set.mem_range]

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
private theorem rotateCycle_set (base : Fin n) :
    cycleSet G (rotateCycle G C base) = cycleSet G C := by
  ext a
  simp only [mem_cycleSet, rotateCycle_range]

private def ringEdge (i : Fin n) : G.edgeSet := ⟨s(C.vertex i, C.vertex (i + 1)), C.ring i⟩

private def spokeEdge (i : Fin n) : G.edgeSet :=
  ⟨s(C.vertex i, C.tip i), spoke_adj G C i⟩

private def ringEdges : Finset G.edgeSet := univ.image (ringEdge G C)

private def spokeEdges : Finset G.edgeSet := univ.image (spokeEdge G C)

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
private theorem ring_spoke_ne (i j : Fin n) : ringEdge G C i ≠ spokeEdge G C j := by
  intro he
  have hs : s(C.vertex i, C.vertex (i + 1)) = s(C.vertex j, C.tip j) :=
    congrArg Subtype.val he
  rcases Sym2.eq_iff.mp hs with h | h
  · exact tip_ne_vertex G C j (i + 1) h.2.symm
  · exact tip_ne_vertex G C j i h.1.symm

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
private theorem spokeEdge_injective : Function.Injective (spokeEdge G C) := by
  intro i j he
  have hs : s(C.vertex i, C.tip i) = s(C.vertex j, C.tip j) :=
    congrArg Subtype.val he
  rcases Sym2.eq_iff.mp hs with h | h
  · exact C.vertex.injective h.1
  · exact (tip_ne_vertex G C j i h.1.symm).elim

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
private theorem ringEdge_injective (hn : 3 ≤ n) : Function.Injective (ringEdge G C) := by
  intro i j he
  have hs : s(C.vertex i, C.vertex (i + 1)) = s(C.vertex j, C.vertex (j + 1)) :=
    congrArg Subtype.val he
  rcases Sym2.eq_iff.mp hs with h | h
  · exact C.vertex.injective h.1
  · have hi := C.vertex.injective h.1
    have hj := C.vertex.injective h.2
    have hk : j + 1 = j - 1 := by
      apply eq_sub_of_add_eq
      rwa [← hi]
    exact (neighbors_ne hn j hk).elim

private theorem cycle_edge_partition (e : G.edgeSet) :
    e ∉ kept G (cycleSet G C) ↔ e ∈ ringEdges G C ∨ e ∈ spokeEdges G C := by
  classical
  constructor
  · intro h
    have hx : ∃ x ∈ (e : Sym2 V), x ∈ cycleSet G C := by
      by_contra hn
      exact h (mem_filter.mpr ⟨mem_univ _, fun x hxe hxC => hn ⟨x, hxe, hxC⟩⟩)
    obtain ⟨x, hxe, hxC⟩ := hx
    obtain ⟨i, hi⟩ := (mem_cycleSet G C x).mp hxC
    obtain ⟨w, he⟩ := Sym2.mem_iff_exists.mp hxe
    have hadj : G.Adj (C.vertex i) w := by
      rw [hi, ← SimpleGraph.mem_edgeSet, ← he]
      exact e.property
    rcases (C.neighbors i w).mp hadj with hf | hb | ht
    · exact Or.inl (mem_image.mpr ⟨i, mem_univ _, Subtype.ext
        (by simpa only [ringEdge, hi, ← hf] using he.symm)⟩)
    · exact Or.inl (mem_image.mpr ⟨i - 1, mem_univ _, Subtype.ext (by
        change s(C.vertex (i - 1), C.vertex (i - 1 + 1)) = (e : Sym2 V)
        rw [sub_add_cancel, hi, ← hb, Sym2.eq_swap, ← he])⟩)
    · exact Or.inr (mem_image.mpr ⟨i, mem_univ _, Subtype.ext
        (by simpa only [spokeEdge, hi, ← ht] using he.symm)⟩)
  · rintro (hr | hs) hk
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hr
      exact (mem_filter.mp hk).2 (C.vertex i) (by simp [ringEdge])
        ((mem_cycleSet G C _).mpr ⟨i, rfl⟩)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hs
      exact (mem_filter.mp hk).2 (C.vertex i) (by simp [spokeEdge])
        ((mem_cycleSet G C _).mpr ⟨i, rfl⟩)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem ring_spoke_disjoint : Disjoint (ringEdges G C) (spokeEdges G C) := by
  refine disjoint_left.mpr (fun e he hf => ?_)
  obtain ⟨i, _, ei⟩ := mem_image.mp he
  obtain ⟨j, _, ej⟩ := mem_image.mp hf
  exact ring_spoke_ne G C i j (ei.trans ej.symm)

private theorem cycle_partition :
    kept G (cycleSet G C) ∪ (ringEdges G C ∪ spokeEdges G C) = univ := by
  classical
  ext e
  by_cases he : e ∈ kept G (cycleSet G C)
  · simp [he]
  · simpa only [mem_union, mem_univ, iff_true, he, false_or] using
      (cycle_edge_partition G C e).mp he

private theorem kept_ring_spoke_disjoint :
    Disjoint (kept G (cycleSet G C)) (ringEdges G C ∪ spokeEdges G C) := by
  refine disjoint_left.mpr (fun e hk hr => ?_)
  exact ((cycle_edge_partition G C e).mpr (mem_union.mp hr)) hk

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem cycle_vertex_mem (i : Fin n) : C.vertex i ∈ cycleSet G C :=
  (mem_cycleSet G C _).mpr ⟨i, rfl⟩

private theorem cycle_exterior_neighbor {i : Fin n} {w a : V}
    (ha : a ∈ exteriorNeighbors G (cycleSet G C) (C.vertex i) w) : a = C.tip i := by
  obtain ⟨hadj, hout⟩ := mem_filter.mp ha
  have h := (G.mem_neighborFinset _ _).mp (mem_erase.mp hadj).2
  rcases (C.neighbors _ _).mp h with rfl | rfl | rfl
  · exact (hout (cycle_vertex_mem G C _)).elim
  · exact (hout (cycle_vertex_mem G C _)).elim
  · rfl

private theorem cycle_exterior_neighbors_le (i : Fin n) (w : V) :
    #(exteriorNeighbors G (cycleSet G C) (C.vertex i) w) ≤ 1 := by
  have h : exteriorNeighbors G (cycleSet G C) (C.vertex i) w ⊆ {C.tip i} :=
    fun a ha => mem_singleton.mpr (cycle_exterior_neighbor G C ha)
  simpa using card_le_card h

private theorem cycle_exterior_neighbors_spoke (i : Fin n) :
    exteriorNeighbors G (cycleSet G C) (C.vertex i) (C.tip i) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact (mem_erase.mp (mem_filter.mp ha).1).1 (cycle_exterior_neighbor G C ha)

private theorem kept_incident_card_le_one {D : Finset V} {v x y : V}
    (hx : G.Adj v x) (hy : G.Adj v y) (hne : x ≠ y)
    (hxD : x ∈ D) (hyD : y ∈ D) (hd : G.degree v ≤ 3) :
    #((kept G D).filter (fun (f : G.edgeSet) => v ∈ (f : Sym2 V))) ≤ 1 := by
  classical
  let e₁ : G.edgeSet := ⟨s(v,x), hx⟩
  let e₂ : G.edgeSet := ⟨s(v,y), hy⟩
  have he₁ : e₁ ∈ incident G v := by simp [e₁, incident]
  have he₂ : e₂ ∈ incident G v := by simp [e₂, incident]
  have hne' : e₂ ≠ e₁ := by
    intro e
    have hs : s(v,y) = s(v,x) := congrArg Subtype.val e
    rcases Sym2.eq_iff.mp hs with h | h
    · exact hne h.2.symm
    · exact hx.ne h.1
  have hs : (kept G D).filter (fun (f : G.edgeSet) => v ∈ (f : Sym2 V)) ⊆
      ((incident G v).erase e₁).erase e₂ := by
    intro f hf
    obtain ⟨hkeep, hv⟩ := mem_filter.mp hf
    have hk := (mem_filter.mp hkeep).2
    have hnot₁ : f ≠ e₁ := fun he => hk x (by simp [he, e₁]) hxD
    have hnot₂ : f ≠ e₂ := fun he => hk y (by simp [he, e₂]) hyD
    exact mem_erase.mpr ⟨hnot₂, mem_erase.mpr ⟨hnot₁, mem_filter.mpr ⟨mem_univ _, hv⟩⟩⟩
  refine (card_le_card hs).trans ?_
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne', he₂⟩), card_erase_of_mem he₁, incident_card]
  omega

open Classical in
private theorem ring_conflicts_kept (hd : ∀ v, G.degree v ≤ 3) (i : Fin n) :
    #{f ∈ kept G (cycleSet G C) | conflicts G (ringEdge G C i) f} ≤ 4 := by
  have hb (j : Fin n) (w : V) :
      #(exteriorSide G (cycleSet G C) (C.vertex j) w) ≤ 2 :=
    (exteriorSide_card_inside G (cycle_vertex_mem G C j) hd).trans
      (by have := cycle_exterior_neighbors_le G C j w; omega)
  exact (conflicts_card_kept G (C.ring i)).trans (by
    have := hb i (C.vertex (i + 1))
    have := hb (i + 1) (C.vertex i)
    omega)

open Classical in
private theorem spoke_conflicts_kept (hd : ∀ v, G.degree v ≤ 3) (i : Fin n) :
    #{f ∈ kept G (cycleSet G C) | conflicts G (spokeEdge G C i) f} ≤ 6 := by
  have h₀ := exteriorSide_card_inside G (cycle_vertex_mem G C i) (w := C.tip i) hd
  rw [cycle_exterior_neighbors_spoke G C i, card_empty, Nat.mul_zero] at h₀
  have h₁ := (card_le_card (exteriorSide_subset_side G (cycleSet G C) (C.tip i)
      (C.vertex i))).trans (side_card_le G (spoke_adj G C i).symm (d := 2) hd)
  exact (conflicts_card_kept G (spoke_adj G C i)).trans (by omega)

private theorem ring_conflict_kept_iff (i : Fin n) {e : G.edgeSet}
    (hkeep : e ∈ kept G (cycleSet G C)) :
    conflicts G (ringEdge G C i) e ↔
      C.tip i ∈ (e : Sym2 V) ∨ C.tip (i + 1) ∈ (e : Sym2 V) := by
  have houter := (mem_filter.mp hkeep).2
  have touch {j : Fin n} {a : V} (ha : a ∈ (e : Sym2 V))
      (h : C.vertex j = a ∨ G.Adj (C.vertex j) a) : a = C.tip j := by
    rcases h with rfl | hadj
    · exact (houter _ ha (cycle_vertex_mem G C j)).elim
    rcases (C.neighbors j a).mp hadj with rfl | rfl | hlast
    · exact (houter _ ha (cycle_vertex_mem G C _)).elim
    · exact (houter _ ha (cycle_vertex_mem G C _)).elim
    · exact hlast
  constructor
  · rintro ⟨_, a, ha, b, hb, hh⟩
    change a ∈ s(C.vertex i, C.vertex (i + 1)) at ha
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact Or.inl (touch hb hh ▸ hb)
    · exact Or.inr (touch hb hh ▸ hb)
  · intro he
    have hne : ringEdge G C i ≠ e := by
      intro h
      exact houter _ (by rw [← h]; simp [ringEdge]) (cycle_vertex_mem G C i)
    refine ⟨hne, ?_⟩
    rcases he with he | he
    · exact ⟨C.vertex i, by simp [ringEdge], C.tip i, he, Or.inr (spoke_adj G C i)⟩
    · exact ⟨C.vertex (i + 1), by simp [ringEdge], C.tip (i + 1), he,
        Or.inr (spoke_adj G C (i + 1))⟩

open Classical in
private theorem spoke_conflicts_kept_boost (hd : ∀ v, G.degree v ≤ 3)
    {i j : Fin n} (h : G.Adj (C.tip i) (C.tip j)) :
    #{f ∈ kept G (cycleSet G C) | conflicts G (spokeEdge G C i) f} ≤ 5 := by
  let D := cycleSet G C
  let u := C.tip i
  let w := C.vertex i
  let v := C.tip j
  let N := (G.neighborFinset u).erase w
  let B (z : V) := (branch G z u).filter fun f => f ∈ kept G D
  have h₀ := exteriorSide_card_inside G (cycle_vertex_mem G C i) (w := u) hd
  rw [cycle_exterior_neighbors_spoke G C i, card_empty, Nat.mul_zero] at h₀
  have hzero : exteriorSide G D w u = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h₀)
  have hcover :
      {f ∈ kept G D | conflicts G (spokeEdge G C i) f} ⊆ branch G u w ∪ N.biUnion B := by
    intro f hf
    obtain ⟨hk, hc⟩ := mem_filter.mp hf
    rcases mem_union.mp (conflict_cover G (spoke_adj G C i) f hc) with hfw | hfu
    · have hz := side_to_exterior G hk hfw
      rw [hzero] at hz
      exact False.elim (notMem_empty _ hz)
    · rcases mem_union.mp hfu with hfb | hfN
      · exact mem_union_left _ hfb
      · obtain ⟨z, hz, hfz⟩ := mem_biUnion.mp hfN
        exact mem_union_right _ (mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hfz, hk⟩⟩)
  have hwN : w ∈ G.neighborFinset u := by simpa [u, w] using (spoke_adj G C i).symm
  have hvN : v ∈ N := mem_erase.mpr
    ⟨tip_ne_vertex G C j i, (G.mem_neighborFinset _ _).mpr h⟩
  have hN : #N ≤ 2 := by
    change #((G.neighborFinset u).erase w) ≤ 2
    rw [card_erase_of_mem hwN, G.card_neighborFinset_eq_degree]
    have := hd u
    omega
  have hN' : #(N.erase v) ≤ 1 := by rw [card_erase_of_mem hvN]; omega
  have hvB : #(B v) ≤ 1 := by
    let D' := insert u D
    have hs : B v ⊆ (kept G D').filter
        (fun (e : G.edgeSet) => v ∈ (e : Sym2 V)) := by
      intro e he
      obtain ⟨hb, hk⟩ := mem_filter.mp he
      obtain ⟨hinc, hnu⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, (mem_filter.mp hinc).2⟩
      intro a ha hd'
      exact (mem_insert.mp hd').elim (fun heq => hnu (heq ▸ ha))
        (fun haD => (mem_filter.mp hk).2 a ha haD)
    exact (card_le_card hs).trans (kept_incident_card_le_one G h.symm
      (spoke_adj G C j).symm (tip_ne_vertex G C i j)
      (mem_insert_self _ _) (mem_insert_of_mem (cycle_vertex_mem G C j)) (hd v))
  have huB : #((N.erase v).biUnion B) ≤ 2 := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 2) ?_).trans ?_)
    · intro z hz
      have hzAdj := (G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hz).2).2
      exact (card_filter_le _ _).trans (branch_card_le G hzAdj.symm (hd z))
    · simpa using Nat.mul_le_mul_right 2 hN'
  have hB : #(N.biUnion B) ≤ 3 := by
    rw [← insert_erase hvN, biUnion_insert]
    exact (card_union_le _ _).trans (by omega)
  have hbase : #(branch G u w) ≤ 2 := branch_card_le G (spoke_adj G C i).symm (hd u)
  exact (card_le_card hcover).trans ((card_union_le _ _).trans (by omega))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem ringEdges_card_le : #(ringEdges G C) ≤ n :=
  card_image_le.trans (by simp)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem spokeEdges_card_le : #(spokeEdges G C) ≤ n :=
  card_image_le.trans (by simp)

open Classical in
private theorem extend_triangle (hC : n = 3) (hd : ∀ v, G.degree v ≤ 3)
    {a : G.edgeSet → Fin 10} (ha : validOn G (kept G (cycleSet G C)) a) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  let s := kept G (cycleSet G C)
  let t := spokeEdges G C
  let r := ringEdges G C
  have hds : Disjoint s (r ∪ t) := kept_ring_spoke_disjoint G C
  have hr := ringEdges_card_le G C
  have ht := spokeEdges_card_le G C
  obtain ⟨a', h'⟩ := extend_of_count_add G s t a ha
    (hds.mono_right (subset_union_right : t ⊆ r ∪ t)) (by
      intro f hf
      obtain ⟨i, _, rfl⟩ := mem_image.mp hf
      have := spoke_conflicts_kept G C hd i
      change #{f ∈ s | conflicts G (spokeEdge G C i) f} ≤ 6 at this
      change _ + #t ≤ 10
      change #t ≤ n at ht
      omega)
  have hrs : Disjoint (s ∪ t) r := by
    rw [disjoint_union_left]
    exact ⟨hds.mono_right (subset_union_left : r ⊆ r ∪ t), (ring_spoke_disjoint G C).symm⟩
  obtain ⟨c, hc⟩ := extend_of_count_add G (s ∪ t) r a' h' hrs (by
    intro f hf
    obtain ⟨i, _, rfl⟩ := mem_image.mp hf
    rw [filter_union]
    have hb := ring_conflicts_kept G C hd i
    change #{f ∈ s | conflicts G (ringEdge G C i) f} ≤ 4 at hb
    change #r ≤ n at hr
    change #t ≤ n at ht
    have ho : #{f ∈ t | conflicts G (ringEdge G C i) f} ≤ #t := card_filter_le _ _
    have hu := card_union_le {f ∈ s | conflicts G (ringEdge G C i) f}
      {f ∈ t | conflicts G (ringEdge G C i) f}
    omega)
  have he : s ∪ t ∪ r = univ := by
    rw [union_assoc, union_comm t r]
    exact cycle_partition G C
  rw [he] at hc
  exact ⟨c, strong_of_conflicts G c (fun e f => hc e (mem_univ _) f (mem_univ _))⟩

end CycleEdges

section CycleConflictGeometry

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

variable {n : ℕ} [NeZero n] (C : CycleSpokes G n)

private theorem vertex_touch {i j : Fin n}
    (h : C.vertex i = C.vertex j ∨ G.Adj (C.vertex i) (C.vertex j)) :
    j = i ∨ j = i + 1 ∨ j = i - 1 := by
  rcases h with he | ha
  · exact Or.inl (C.vertex.injective he).symm
  · rcases (C.neighbors _ _).mp ha with hf | hb | ht
    · exact Or.inr (Or.inl (C.vertex.injective hf))
    · exact Or.inr (Or.inr (C.vertex.injective hb))
    · exact (tip_ne_vertex G C i j ht.symm).elim

private theorem vertex_tip_touch_eq {i j : Fin n}
    (h : C.vertex i = C.tip j ∨ G.Adj (C.vertex i) (C.tip j)) : C.tip j = C.tip i := by
  rcases h with he | ha
  · exact (tip_ne_vertex G C j i he.symm).elim
  · rcases (C.neighbors _ _).mp ha with hf | hb | ht
    · exact (tip_ne_vertex G C j _ hf).elim
    · exact (tip_ne_vertex G C j _ hb).elim
    · exact ht

private theorem vertex_tip_touch (hinj : Function.Injective C.tip) {i j : Fin n}
    (h : C.vertex i = C.tip j ∨ G.Adj (C.vertex i) (C.tip j)) : j = i :=
  hinj (vertex_tip_touch_eq G C h)

private theorem ring_ring_conflict {i j : Fin n}
    (h : conflicts G (ringEdge G C i) (ringEdge G C j)) :
    j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by
  obtain ⟨hne, a, ha, b, hb, h⟩ := h
  have hn : j ≠ i := fun e => hne (congrArg (ringEdge G C) e.symm)
  change a ∈ s(C.vertex i, C.vertex (i + 1)) at ha
  change b ∈ s(C.vertex j, C.vertex (j + 1)) at hb
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hb with rfl | rfl
  · rcases vertex_touch G C h with e | e | e
    · exact (hn e).elim
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl (eq_sub_iff_add_eq.mp e).symm))
  · rcases vertex_touch G C h with e | e | e
    · exact Or.inr (Or.inr (Or.inl e.symm))
    · exact (hn (add_right_cancel e)).elim
    · refine Or.inr (Or.inr (Or.inr ?_))
      have ee := (eq_sub_iff_add_eq.mp e).symm
      calc i = j + 1 + 1 := ee
           _ = j + 2 := by rw [add_assoc, fin_one_add_one]
  · rcases vertex_touch G C h with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl (e.trans (by rw [add_assoc, fin_one_add_one])))
    · exact (hn (by simpa using e)).elim
  · rcases vertex_touch G C h with e | e | e
    · exact (hn (add_right_cancel e)).elim
    · exact Or.inl (add_right_cancel e)
    · have ee : j + 1 + 1 = i + 1 := eq_sub_iff_add_eq.mp e
      exact Or.inr (Or.inr (Or.inl (add_right_cancel ee).symm))

private theorem ring_spoke_conflict (hinj : Function.Injective C.tip) {i j : Fin n}
    (h : conflicts G (ringEdge G C i) (spokeEdge G C j)) :
    j = i - 1 ∨ j = i ∨ j = i + 1 ∨ j = i + 2 := by
  obtain ⟨_, a, ha, b, hb, h⟩ := h
  change a ∈ s(C.vertex i, C.vertex (i + 1)) at ha
  change b ∈ s(C.vertex j, C.tip j) at hb
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hb with rfl | rfl
  · rcases vertex_touch G C h with e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inl e
  · exact Or.inr (Or.inl (vertex_tip_touch G C hinj h))
  · rcases vertex_touch G C h with e | e | e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (e.trans (by rw [add_assoc, fin_one_add_one]))))
    · exact Or.inr (Or.inl (by simpa using e))
  · exact Or.inr (Or.inr (Or.inl (vertex_tip_touch G C hinj h)))

private theorem spoke_spoke_conflict (hinj : Function.Injective C.tip) {i j : Fin n}
    (h : conflicts G (spokeEdge G C i) (spokeEdge G C j)) :
    j = i + 1 ∨ i = j + 1 ∨ G.Adj (C.tip i) (C.tip j) := by
  obtain ⟨hne, a, ha, b, hb, h⟩ := h
  have hn : j ≠ i := fun e => hne (congrArg (spokeEdge G C) e.symm)
  change a ∈ s(C.vertex i, C.tip i) at ha
  change b ∈ s(C.vertex j, C.tip j) at hb
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hb with rfl | rfl
  · rcases vertex_touch G C h with e | e | e
    · exact (hn e).elim
    · exact Or.inl e
    · exact Or.inr (Or.inl (eq_sub_iff_add_eq.mp e).symm)
  · exact (hn (vertex_tip_touch G C hinj h)).elim
  · exact (hn (vertex_tip_touch G C hinj (h.elim
      (fun e => Or.inl e.symm) (fun e => Or.inr e.symm))).symm).elim
  · exact Or.inr (Or.inr (h.resolve_left (fun e => hn (hinj e).symm)))

end CycleConflictGeometry

section PolynomialCertificate

private noncomputable def differenceProduct {I : Type*} (l : List (I × I)) : MvPolynomial I ℤ :=
  (l.map fun p => MvPolynomial.X p.1 - MvPolynomial.X p.2).prod

private theorem degree_differenceProduct {I : Type*} (l : List (I × I)) :
    (differenceProduct l).totalDegree ≤ l.length := by
  induction l with
  | nil => simp [differenceProduct]
  | cons p l ih =>
    simp only [differenceProduct, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    refine (MvPolynomial.totalDegree_mul _ _).trans (by
      have h : (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial I ℤ).totalDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
      omega)

private def cycleVar {n : ℕ} (i : Fin n) (b : Fin 2) : Fin (2 * n) :=
  ⟨2 * i.val + b.val, by have := i.isLt; have := b.isLt; omega⟩

private def cycleX {n : ℕ} (i : Fin n) : Fin (2 * n) := cycleVar i 0

private def cycleY {n : ℕ} (i : Fin n) : Fin (2 * n) := cycleVar i 1

private def cycleVarEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

private theorem cycleVarEquiv_apply {n : ℕ} (i : Fin n) (b : Fin 2) :
    cycleVarEquiv n (i, b) = cycleVar i b := by
  apply Fin.ext
  change b.val + 2 * i.val = 2 * i.val + b.val
  omega

private theorem cycleVar_cases {n : ℕ} (i : Fin (2 * n)) :
    (∃ j, i = cycleX j) ∨ (∃ j, i = cycleY j) := by
  obtain ⟨⟨j, b⟩, rfl⟩ := (cycleVarEquiv n).surjective i
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb with rfl | rfl
  · exact Or.inl ⟨j, cycleVarEquiv_apply _ _⟩
  · exact Or.inr ⟨j, cycleVarEquiv_apply _ _⟩

omit [Fintype V] [DecidableRel G.Adj] in
private noncomputable def cycleIndex {n : ℕ} [NeZero n] (C : CycleSpokes G n) (hn : 3 ≤ n) :
    Fin (2 * n) ≃ (ringEdges G C ∪ spokeEdges G C : Finset G.edgeSet) := by
  let p (i : Fin n × Fin 2) : G.edgeSet :=
    if i.2 = 0 then ringEdge G C i.1 else spokeEdge G C i.1
  have pm (i : Fin n × Fin 2) : p i ∈ ringEdges G C ∪ spokeEdges G C := by
    by_cases h : i.2 = 0
    · exact mem_union_left _ (mem_image.mpr ⟨i.1, mem_univ _, by simp [p, h]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i.1, mem_univ _, by simp [p, h]⟩)
  refine (cycleVarEquiv n).symm.trans (Equiv.ofBijective (fun i => ⟨p i, pm i⟩) ⟨?_, ?_⟩)
  · rintro ⟨i, b⟩ ⟨j, d⟩ eq
    have he : p (i,b) = p (j,d) := congrArg Subtype.val eq
    fin_cases b <;> fin_cases d
    · exact Prod.ext (ringEdge_injective G C hn (by simpa [p] using he)) rfl
    · exact (ring_spoke_ne G C i j (by simpa [p] using he)).elim
    · exact (ring_spoke_ne G C j i (by simpa [p] using he.symm)).elim
    · exact Prod.ext (spokeEdge_injective G C (by simpa [p] using he)) rfl
  · rintro ⟨e, he⟩
    rcases mem_union.mp he with he | he
    · obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact ⟨(i,0), Subtype.ext (by simp [p])⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact ⟨(i,1), Subtype.ext (by simp [p])⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem cycleIndex_x {n : ℕ} [NeZero n] (C : CycleSpokes G n) (hn : 3 ≤ n) (i : Fin n) :
    ((cycleIndex G C hn (cycleX i)).val : G.edgeSet) = ringEdge G C i := by
  rw [show cycleX i = cycleVarEquiv n (i,0) from (cycleVarEquiv_apply _ _).symm]
  simp [cycleIndex, Equiv.ofBijective]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem cycleIndex_y {n : ℕ} [NeZero n] (C : CycleSpokes G n) (hn : 3 ≤ n) (i : Fin n) :
    ((cycleIndex G C hn (cycleY i)).val : G.edgeSet) = spokeEdge G C i := by
  rw [show cycleY i = cycleVarEquiv n (i,1) from (cycleVarEquiv_apply _ _).symm]
  simp [cycleIndex, Equiv.ofBijective]

private def cycleBlock {n : ℕ} [NeZero n] (i : Fin n) :
    List (Fin (2 * n) × Fin (2 * n)) :=
  [(cycleX i, cycleX (i + 1)), (cycleX i, cycleX (i + 2)),
    (cycleX i, cycleY i), (cycleX i, cycleY (i + 1)), (cycleX i, cycleY (i + 2)),
    (cycleX (i + 1), cycleY i), (cycleY i, cycleY (i + 1))]

private def cyclePairs (n : ℕ) [NeZero n] : List (Fin (2 * n) × Fin (2 * n)) :=
  (List.finRange n).flatMap cycleBlock

private def orderedPairs {n : ℕ} (l : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  List.insertionSort (fun p q => p.1 ≤ q.1)
    (l.map fun (i, j) => if i ≤ j then (i, j) else (j, i))

private theorem mem_orderedPairs {n : ℕ} {l : List (Fin n × Fin n)} {i j : Fin n}
    (h : (i,j) ∈ l) : (i,j) ∈ orderedPairs l ∨ (j,i) ∈ orderedPairs l := by
  unfold orderedPairs
  simp only [List.mem_insertionSort]
  by_cases hp : i ≤ j
  · exact Or.inl (List.mem_map.mpr ⟨(i,j), h, by simp [hp]⟩)
  · exact Or.inr (List.mem_map.mpr ⟨(i,j), h, by simp [hp]⟩)

private theorem mem_cyclePairs {n : ℕ} [NeZero n] (i : Fin n) {p : Fin (2 * n) × Fin (2 * n)}
    (h : p ∈ cycleBlock i) : p ∈ cyclePairs n :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem cyclePairs_cover {n : ℕ} [NeZero n] (C : CycleSpokes G n) (hn : 3 ≤ n)
    (hinj : Function.Injective C.tip) (extra : List (Fin (2 * n) × Fin (2 * n)))
    (hExtra : ∀ i j, G.Adj (C.tip i) (C.tip j) →
      (cycleY i, cycleY j) ∈ extra ∨ (cycleY j, cycleY i) ∈ extra)
    {i j : Fin (2 * n)}
    (h : conflicts G (cycleIndex G C hn i) (cycleIndex G C hn j)) :
    (i,j) ∈ cyclePairs n ++ extra ∨ (j,i) ∈ cyclePairs n ++ extra := by
  have xx (a b : Fin n) (hc : conflicts G (ringEdge G C a) (ringEdge G C b)) :
      (cycleX a, cycleX b) ∈ cyclePairs n ++ extra ∨
      (cycleX b, cycleX a) ∈ cyclePairs n ++ extra := by
    rcases ring_ring_conflict G C hc with rfl | rfl | rfl | rfl
    · exact Or.inl (List.mem_append_left _ (mem_cyclePairs a (by simp [cycleBlock])))
    · exact Or.inl (List.mem_append_left _ (mem_cyclePairs a (by simp [cycleBlock])))
    · exact Or.inr (List.mem_append_left _ (mem_cyclePairs b (by simp [cycleBlock])))
    · exact Or.inr (List.mem_append_left _ (mem_cyclePairs b (by simp [cycleBlock])))
  have xy (a b : Fin n) (hc : conflicts G (ringEdge G C a) (spokeEdge G C b)) :
      (cycleX a, cycleY b) ∈ cyclePairs n ++ extra := by
    rcases ring_spoke_conflict G C hinj hc with rfl | rfl | rfl | rfl
    · exact List.mem_append_left _ (mem_cyclePairs (a - 1) (by simp [cycleBlock]))
    · exact List.mem_append_left _ (mem_cyclePairs b (by simp [cycleBlock]))
    · exact List.mem_append_left _ (mem_cyclePairs a (by simp [cycleBlock]))
    · exact List.mem_append_left _ (mem_cyclePairs a (by simp [cycleBlock]))
  have yy (a b : Fin n) (hc : conflicts G (spokeEdge G C a) (spokeEdge G C b)) :
      (cycleY a, cycleY b) ∈ cyclePairs n ++ extra ∨
      (cycleY b, cycleY a) ∈ cyclePairs n ++ extra := by
    rcases spoke_spoke_conflict G C hinj hc with rfl | rfl | he
    · exact Or.inl (List.mem_append_left _ (mem_cyclePairs a (by simp [cycleBlock])))
    · exact Or.inr (List.mem_append_left _ (mem_cyclePairs b (by simp [cycleBlock])))
    · exact (hExtra a b he).imp (List.mem_append_right _) (List.mem_append_right _)
  rcases cycleVar_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases cycleVar_cases j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact xx a b (by simpa only [cycleIndex_x] using h)
  · exact Or.inl (xy a b (by simpa only [cycleIndex_x, cycleIndex_y] using h))
  · exact Or.inr (xy b a (by simpa only [cycleIndex_x, cycleIndex_y] using
      (conflicts_symm G).symm _ _ h))
  · exact yy a b (by simpa only [cycleIndex_y] using h)

private def oppositeFive : List (Fin 10 × Fin 10) :=
  (List.finRange 5).map fun i => (cycleY i, cycleY (i + 2))

private def oppositeSix : List (Fin 12 × Fin 12) :=
  (List.finRange 3).map fun i =>
    let j : Fin 6 := ⟨i.val, i.isLt.trans (by decide)⟩
    (cycleY j, cycleY (j + 3))

private theorem oppositeFive_cover {i j : Fin 5} (h : j = i + 2 ∨ i = j + 2) :
    (cycleY i, cycleY j) ∈ oppositeFive ∨ (cycleY j, cycleY i) ∈ oppositeFive := by
  rcases h with rfl | rfl
  · exact Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

private theorem oppositeSix_cover :
    ∀ i j : Fin 6, j = i + 3 →
      (cycleY i, cycleY j) ∈ oppositeSix ∨ (cycleY j, cycleY i) ∈ oppositeSix := by decide

private def shortFive : Fin 10 → ℕ := ![2, 2, 5, 3, 4, 3, 5, 3, 5, 3]

private def shortFiveOpp : Fin 10 → ℕ := ![3, 4, 5, 3, 5, 4, 5, 3, 5, 3]

private def shortSix : Fin 12 → ℕ := ![3, 2, 5, 3, 5, 3, 5, 3, 5, 3, 5, 3]

private def shortSeven : Fin 14 → ℕ := ![4, 3, 2, 2, 5, 3, 5, 3, 4, 3, 5, 3, 4, 3]

private theorem exponents_degree {k : ℕ} (t : Fin k → ℕ) :
    (Finsupp.equivFunOnFinite.symm t).degree = ∑ i, t i := by
  rw [Finsupp.degree_eq_sum]
  simp only [Finsupp.coe_equivFunOnFinite_symm]

private theorem shortFive_bounds : ∀ i : Fin 5, shortFive (cycleX i) < 6 ∧
    shortFive (cycleY i) < 4 := by decide

private theorem shortFiveOpp_bounds : ∀ i : Fin 5, shortFiveOpp (cycleX i) < 6 ∧
    shortFiveOpp (cycleY i) < (if i = 0 ∨ i = 2 then 5 else 4) := by decide

private theorem shortSix_bounds : ∀ i : Fin 6, shortSix (cycleX i) < 6 ∧
    shortSix (cycleY i) < 4 := by decide

private theorem shortSeven_bounds : ∀ i : Fin 7, shortSeven (cycleX i) < 6 ∧
    shortSeven (cycleY i) < 4 := by decide

private theorem degree_shortFive :
    (Finsupp.equivFunOnFinite.symm shortFive).degree = (orderedPairs (cyclePairs 5)).length := by
  rw [exponents_degree]
  rfl

private theorem degree_shortFiveOpp :
    (Finsupp.equivFunOnFinite.symm shortFiveOpp).degree =
      (orderedPairs (cyclePairs 5 ++ oppositeFive)).length := by
  rw [exponents_degree]
  rfl

private theorem degree_shortSix :
    (Finsupp.equivFunOnFinite.symm shortSix).degree =
      (orderedPairs (cyclePairs 6 ++ oppositeSix)).length := by
  rw [exponents_degree]
  rfl

private theorem degree_shortSeven :
    (Finsupp.equivFunOnFinite.symm shortSeven).degree = (orderedPairs (cyclePairs 7)).length := by
  rw [exponents_degree]
  rfl

/-- A nonzero coefficient is a certificate for list colouring of the
conflicts encoded by the factors of the product. -/
private theorem colour_from_coefficient {I : Type*} [Finite I] (l : List (I × I))
    (t : I →₀ ℕ) (ht : t.degree = l.length)
    (hn : (differenceProduct l).coeff t ≠ 0)
    (A : I → Finset ℤ) (hA : ∀ i, t i < #(A i)) :
    ∃ c : I → ℤ, (∀ i, c i ∈ A i) ∧ ∀ p ∈ l, c p.1 ≠ c p.2 := by
  have hdeg : (differenceProduct l).totalDegree = t.degree := by
    apply le_antisymm
    · exact (degree_differenceProduct l).trans ht.ge
    · exact le_of_not_gt fun h => hn (MvPolynomial.coeff_eq_zero_of_totalDegree_lt h)
  obtain ⟨c, hc, hne⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
      (differenceProduct l) t hn hdeg A hA
  refine ⟨c, hc, ?_⟩
  intro p hp h
  exact hne (by
    simp only [differenceProduct, map_list_prod, List.map_map]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨p, hp, by simp [h]⟩)

open Classical in
private noncomputable def available {m : ℕ} (s : Finset G.edgeSet) (c : G.edgeSet → Fin m)
    (e : G.edgeSet) : Finset (Fin m) :=
  univ \ ({f ∈ s | conflicts G e f}).image c

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
open Classical in
private theorem mem_available {m : ℕ} (s : Finset G.edgeSet) (c : G.edgeSet → Fin m)
    (e : G.edgeSet) (k : Fin m) :
    k ∈ available G s c e ↔ ∀ f ∈ s, conflicts G e f → k ≠ c f := by
  simp [available, eq_comm]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
open Classical in
private theorem card_available {m : ℕ} (s : Finset G.edgeSet) (c : G.edgeSet → Fin m)
    (e : G.edgeSet) : m - #{f ∈ s | conflicts G e f} ≤ #(available G s c e) := by
  rw [available, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  exact Nat.sub_le_sub_left card_image_le _

omit [Fintype V] [DecidableRel G.Adj] in
private theorem combine_colours {m : ℕ} {s t : Finset G.edgeSet}
    {c b : G.edgeSet → Fin m} (hs : validOn G s c) (ht : validOn G t b)
    (hst : Disjoint s t) (hb : ∀ e ∈ t, b e ∈ available G s c e) :
    ∃ d : G.edgeSet → Fin m, validOn G (s ∪ t) d := by
  classical
  refine ⟨fun e => if e ∈ t then b e else c e, ?_⟩
  intro e he f hf h
  have hnot : ∀ x ∈ s, x ∉ t := Finset.disjoint_left.mp hst
  rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
  · simpa only [if_neg (hnot e he), if_neg (hnot f hf)] using hs e he f hf h
  · simp only [if_neg (hnot e he), if_pos hf]
    exact ((mem_available G s c f (b f)).mp (hb f hf) e he ((conflicts_symm G).symm e f h)).symm
  · simp only [if_pos he, if_neg (hnot f hf)]
    exact (mem_available G s c e (b e)).mp (hb e he) f hf h
  · simpa only [if_pos he, if_pos hf] using ht e he f hf h

omit [Fintype V] [DecidableRel G.Adj] in
private theorem extend_from_coefficient {I : Type*} [Finite I] {m : ℕ}
    (s t : Finset G.edgeSet) (c : G.edgeSet → Fin m)
    (hbase : validOn G s c) (hst : Disjoint s t)
    (k₀ : Fin m) (index : I ≃ t) (l : List (I × I)) (d : I →₀ ℕ)
    (hd : d.degree = l.length) (hn : (differenceProduct l).coeff d ≠ 0)
    (hcover : ∀ i j, conflicts G (index i) (index j) → (i, j) ∈ l ∨ (j, i) ∈ l)
    (hbound : ∀ i, d i < #(available G s c (index i))) :
    ∃ a : G.edgeSet → Fin m, validOn G (s ∪ t) a := by
  classical
  let emb : Fin m ↪ ℤ := ⟨fun x => x.val, fun x y h => Fin.ext (Int.ofNat_inj.mp h)⟩
  let L (i : I) : Finset ℤ := (available G s c (index i)).map emb
  have hL (i : I) : d i < #(L i) := by simpa [L] using hbound i
  obtain ⟨b, hb, hbne⟩ := colour_from_coefficient l d hd hn L hL
  have hget (i : I) : ∃ k ∈ available G s c (index i), emb k = b i := mem_map.mp (hb i)
  choose a ha hval using hget
  let a' (e : G.edgeSet) := if h : e ∈ t then a (index.symm ⟨e, h⟩) else k₀
  refine combine_colours G (b := a') hbase ?_ hst ?_
  · intro e he f hf h
    let i := index.symm ⟨e, he⟩
    let j := index.symm ⟨f, hf⟩
    have hi : index i = ⟨e, he⟩ := index.apply_symm_apply _
    have hj : index j = ⟨f, hf⟩ := index.apply_symm_apply _
    have hij : conflicts G (index i) (index j) := by simpa only [hi, hj] using h
    have hne : b i ≠ b j := (hcover i j hij).elim
      (fun hp => hbne (i, j) hp) (fun hp => (hbne (j, i) hp).symm)
    suffices a i ≠ a j by simpa only [i, j, a', dif_pos he, dif_pos hf] using this
    intro eq
    exact hne ((hval i).symm.trans ((congrArg emb eq).trans (hval j)))
  · intro e he
    simpa only [a', dif_pos he, index.apply_symm_apply] using ha (index.symm ⟨e, he⟩)

private theorem extend_cycle_from_coefficient {n : ℕ} [NeZero n]
    (C : CycleSpokes G n) (hn : 5 ≤ n)
    (hinj : Function.Injective C.tip)
    {a : G.edgeSet → Fin 10} (ha : validOn G (kept G (cycleSet G C)) a)
    (extra : List (Fin (2 * n) × Fin (2 * n)))
    (hExtra : ∀ i j, G.Adj (C.tip i) (C.tip j) →
      (cycleY i, cycleY j) ∈ extra ∨ (cycleY j, cycleY i) ∈ extra)
    (l : List (Fin (2 * n) × Fin (2 * n))) (d : Fin (2 * n) →₀ ℕ)
    (hl : ∀ i j, (i,j) ∈ cyclePairs n ++ extra → (i,j) ∈ l ∨ (j,i) ∈ l)
    (ht : d.degree = l.length) (hc : (differenceProduct l).coeff d ≠ 0)
    (hx : ∀ i, d (cycleX i) < #(available G (kept G (cycleSet G C)) a (ringEdge G C i)))
    (hy : ∀ i, d (cycleY i) < #(available G (kept G (cycleSet G C)) a (spokeEdge G C i))) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have h₃ : 3 ≤ n := by omega
  let index := cycleIndex G C h₃
  obtain ⟨f, hf⟩ := extend_from_coefficient G _ _ a ha (kept_ring_spoke_disjoint G C)
    0 index l d ht hc (by
      intro i j he
      exact (cyclePairs_cover G C h₃ hinj extra hExtra he).elim (hl i j)
        (fun hh => (hl j i hh).symm)) (by
      intro i
      rcases cycleVar_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simpa only [index, cycleIndex_x] using hx j
      · simpa only [index, cycleIndex_y] using hy j)
  rw [cycle_partition G C] at hf
  exact ⟨f, strong_of_conflicts G f (fun e e' => hf e (mem_univ _) e' (mem_univ _))⟩

private theorem ring_available_ge {n : ℕ} [NeZero n] (C : CycleSpokes G n)
    (hd : ∀ v, G.degree v ≤ 3) (a : G.edgeSet → Fin 10) (i : Fin n) :
    6 ≤ #(available G (kept G (cycleSet G C)) a (ringEdge G C i)) := by
  have := card_available G (kept G (cycleSet G C)) a (ringEdge G C i)
  have := ring_conflicts_kept G C hd i
  omega

private theorem spoke_available_ge {n : ℕ} [NeZero n] (C : CycleSpokes G n)
    (hd : ∀ v, G.degree v ≤ 3) (a : G.edgeSet → Fin 10) (i : Fin n) :
    4 ≤ #(available G (kept G (cycleSet G C)) a (spokeEdge G C i)) := by
  have := card_available G (kept G (cycleSet G C)) a (spokeEdge G C i)
  have := spoke_conflicts_kept G C hd i
  omega

private def tipColors {n : ℕ} [NeZero n] (C : CycleSpokes G n)
    (a : G.edgeSet → Fin 10) (i : Fin n) : Finset (Fin 10) :=
  ((kept G (cycleSet G C)).filter fun (e : G.edgeSet) => C.tip i ∈ (e : Sym2 V)).image a

private theorem ring_available_eq {n : ℕ} [NeZero n] (C : CycleSpokes G n)
    (a : G.edgeSet → Fin 10) (i : Fin n) :
    available G (kept G (cycleSet G C)) a (ringEdge G C i) =
      univ \ (tipColors G C a i ∪ tipColors G C a (i + 1)) := by
  classical
  have h :
      {f ∈ kept G (cycleSet G C) | conflicts G (ringEdge G C i) f} =
        ((kept G (cycleSet G C)).filter fun (f : G.edgeSet) => C.tip i ∈ (f : Sym2 V)) ∪
        ((kept G (cycleSet G C)).filter fun (f : G.edgeSet) => C.tip (i + 1) ∈ (f : Sym2 V)) := by
    ext f
    simp only [mem_filter, mem_union, ← and_or_left]
    exact and_congr_right (ring_conflict_kept_iff G C i)
  simp only [available, h, image_union, tipColors]

private theorem tipColors_card_le_two {n : ℕ} [NeZero n] (C : CycleSpokes G n)
    (hd : ∀ v, G.degree v ≤ 3) (a : G.edgeSet → Fin 10) (i : Fin n) :
    #(tipColors G C a i) ≤ 2 := by
  refine card_image_le.trans ((card_le_card (t := branch G (C.tip i) (C.vertex i)) ?_).trans
    (branch_card_le G (spoke_adj G C i).symm (hd (C.tip i))))
  intro f hf
  obtain ⟨hk, hm⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm⟩,
    fun h => (mem_filter.mp hk).2 _ h (cycle_vertex_mem G C i)⟩

private theorem tipColors_card_of_equal_tips {n : ℕ} [NeZero n] (C : CycleSpokes G n)
    (hd : ∀ v, G.degree v ≤ 3) (a : G.edgeSet → Fin 10) {i j : Fin n}
    (hne : i ≠ j) (he : C.tip i = C.tip j) :
    #(tipColors G C a i) ≤ 1 := by
  have hj : G.Adj (C.tip i) (C.vertex j) := by
    rw [he]
    exact (spoke_adj G C j).symm
  exact card_image_le.trans (kept_incident_card_le_one G (spoke_adj G C i).symm hj
    (fun he => hne (C.vertex.injective he)) (cycle_vertex_mem G C i)
    (cycle_vertex_mem G C j) (hd (C.tip i)))

private theorem tipColors_inter_le_one {n : ℕ} [NeZero n] (C : CycleSpokes G n)
    (hd : ∀ v, G.degree v ≤ 3) (a : G.edgeSet → Fin 10)
    (ha : validOn G (kept G (cycleSet G C)) a) {i j : Fin n} (hne : i ≠ j)
    (hh : C.tip i = C.tip j ∨ G.Adj (C.tip i) (C.tip j)) :
    #(tipColors G C a i ∩ tipColors G C a j) ≤ 1 := by
  rcases hh with he | hj
  · exact (card_le_card inter_subset_left).trans (tipColors_card_of_equal_tips G C hd a hne he)
  · let e : G.edgeSet := ⟨s(C.tip i, C.tip j), hj⟩
    have hsub : tipColors G C a i ∩ tipColors G C a j ⊆ {a e} := by
      intro k hk
      obtain ⟨hi, hj'⟩ := mem_inter.mp hk
      obtain ⟨f, hf, hfk⟩ := mem_image.mp hi
      obtain ⟨g, hg, hgk⟩ := mem_image.mp hj'
      obtain ⟨hf₁, hf₂⟩ := mem_filter.mp hf
      obtain ⟨hg₁, hg₂⟩ := mem_filter.mp hg
      have heq : f = g := by
        by_contra hd'
        exact ha f hf₁ g hg₁ ⟨hd', _, hf₂, _, hg₂, Or.inr hj⟩ (hfk.trans hgk.symm)
      have hfe : f = e := Subtype.ext ((Sym2.mem_and_mem_iff hj.ne).mp
        ⟨hf₂, heq.symm ▸ hg₂⟩)
      exact mem_singleton.mpr (hfk.symm.trans (congrArg a hfe))
    exact (card_le_card hsub).trans (by simp)

private theorem spoke_available_boost {n : ℕ} [NeZero n] (C : CycleSpokes G n)
    (hd : ∀ v, G.degree v ≤ 3) (a : G.edgeSet → Fin 10) {i j : Fin n}
    (h : G.Adj (C.tip i) (C.tip j)) :
    5 ≤ #(available G (kept G (cycleSet G C)) a (spokeEdge G C i)) := by
  have := card_available G (kept G (cycleSet G C)) a (spokeEdge G C i)
  have := spoke_conflicts_kept_boost G C hd h
  omega

private theorem extend_five
    (hplain : (differenceProduct (orderedPairs (cyclePairs 5))).coeff
      (Finsupp.equivFunOnFinite.symm shortFive) ≠ 0)
    (hopp : (differenceProduct (orderedPairs (cyclePairs 5 ++ oppositeFive))).coeff
      (Finsupp.equivFunOnFinite.symm shortFiveOpp) ≠ 0)
    (C : CycleSpokes G 5) (hd : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 5 ≤ p.length)
    {a : G.edgeSet → Fin 10} (ha : validOn G (kept G (cycleSet G C)) a) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  by_cases he : ∃ i : Fin 5, G.Adj (C.tip i) (C.tip (i + 2))
  · obtain ⟨b, hb⟩ := he
    let C' := rotateCycle G C b
    have ha' : validOn G (kept G (cycleSet G C')) a := by
      simpa only [C', rotateCycle_set] using ha
    have he' : G.Adj (C'.tip 0) (C'.tip 2) := by
      simpa only [C', rotateCycle_tip, add_zero] using hb
    refine extend_cycle_from_coefficient G C' (by decide)
      (tips_injective G C' (by decide) hmin) ha' oppositeFive
      (fun i j hj => oppositeFive_cover (tips_adj_five G C' hmin hj)) _
      _ (fun _ _ h => mem_orderedPairs h) degree_shortFiveOpp hopp ?_ ?_
    · intro i
      exact (shortFiveOpp_bounds i).1.trans_le (ring_available_ge G C' hd a i)
    · intro i
      have hle := (shortFiveOpp_bounds i).2
      by_cases h : i = 0 ∨ i = 2
      · have hgt := (if_pos h : (if i = 0 ∨ i = 2 then 5 else 4) = 5)
        rw [hgt] at hle
        rcases h with rfl | rfl
        · exact hle.trans_le (spoke_available_boost G C' hd a he')
        · exact hle.trans_le (spoke_available_boost G C' hd a he'.symm)
      · rw [if_neg h] at hle
        exact hle.trans_le (spoke_available_ge G C' hd a i)
  · have hno (i j : Fin 5) (hj : G.Adj (C.tip i) (C.tip j)) : False := by
      rcases tips_adj_five G C hmin hj with rfl | rfl
      · exact he ⟨i, hj⟩
      · exact he ⟨j, hj.symm⟩
    exact extend_cycle_from_coefficient G C (by decide)
      (tips_injective G C (by decide) hmin) ha [] (fun i j h => (hno i j h).elim)
      _ _ (fun _ _ h => mem_orderedPairs (by simpa using h)) degree_shortFive hplain
      (fun i => (shortFive_bounds i).1.trans_le (ring_available_ge G C hd a i))
      (fun i => (shortFive_bounds i).2.trans_le (spoke_available_ge G C hd a i))

private theorem extend_six
    (hc : (differenceProduct (orderedPairs (cyclePairs 6 ++ oppositeSix))).coeff
      (Finsupp.equivFunOnFinite.symm shortSix) ≠ 0)
    (C : CycleSpokes G 6) (hd : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 6 ≤ p.length)
    {a : G.edgeSet → Fin 10} (ha : validOn G (kept G (cycleSet G C)) a) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c :=
  extend_cycle_from_coefficient G C (by decide) (tips_injective G C (by decide) hmin)
    ha oppositeSix
    (fun i j h => oppositeSix_cover i j (tips_adj_six G C hmin h))
    _ _ (fun _ _ h => mem_orderedPairs h) degree_shortSix hc
    (fun i => (shortSix_bounds i).1.trans_le (ring_available_ge G C hd a i))
    (fun i => (shortSix_bounds i).2.trans_le (spoke_available_ge G C hd a i))

private theorem extend_seven
    (hc : (differenceProduct (orderedPairs (cyclePairs 7))).coeff
      (Finsupp.equivFunOnFinite.symm shortSeven) ≠ 0)
    (C : CycleSpokes G 7) (hd : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 7 ≤ p.length)
    {a : G.edgeSet → Fin 10} (ha : validOn G (kept G (cycleSet G C)) a) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c :=
  extend_cycle_from_coefficient G C (by decide) (tips_injective G C (by decide) hmin)
    ha [] (fun i j h =>
      (tips_nonadjacent_of_large G C (by decide) hmin i j h).elim)
    _ _ (fun _ _ h => mem_orderedPairs (by simpa using h)) degree_shortSeven hc
    (fun i => (shortSeven_bounds i).1.trans_le (ring_available_ge G C hd a i))
    (fun i => (shortSeven_bounds i).2.trans_le (spoke_available_ge G C hd a i))

private def longCycleExponents (n : ℕ) [NeZero n] (k : Fin (2 * n)) : ℕ :=
  let (i, j) := (cycleVarEquiv n).symm k
  if j = 0 then
    if i = 1 then 2 else if i = 2 ∨ i = 3 ∨ i = 5 then 5 else 4
  else if i = 1 then 2 else 3

private theorem longCycleExponents_x {n : ℕ} [NeZero n] (i : Fin n) :
    longCycleExponents n (cycleX i) =
      (if i = 1 then 2 else if i = 2 ∨ i = 3 ∨ i = 5 then 5 else 4) := by
  rw [show cycleX i = cycleVarEquiv n (i, 0) from (cycleVarEquiv_apply _ _).symm]
  simp [longCycleExponents]

private theorem longCycleExponents_y {n : ℕ} [NeZero n] (i : Fin n) :
    longCycleExponents n (cycleY i) = (if i = 1 then 2 else 3) := by
  rw [show cycleY i = cycleVarEquiv n (i, 1) from (cycleVarEquiv_apply _ _).symm]
  simp [longCycleExponents]

private theorem cyclePairs_length (n : ℕ) [NeZero n] : (cyclePairs n).length = 7 * n := by
  simp [cyclePairs, List.length_flatMap, cycleBlock, List.map_const', Nat.mul_comm]

private theorem longCycleExponents_degree {n : ℕ} [NeZero n] (hn : 8 ≤ n) :
    (Finsupp.equivFunOnFinite.symm (longCycleExponents n)).degree = (cyclePairs n).length := by
  rw [exponents_degree, cyclePairs_length, ← (cycleVarEquiv n).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, cycleVarEquiv_apply]
  change (∑ i : Fin n, (longCycleExponents n (cycleX i) +
    longCycleExponents n (cycleY i))) = 7 * n
  simp_rw [longCycleExponents_x, longCycleExponents_y]
  have hterm (i : Fin n) :
      ((↑(if i = 1 then 2 else if i = 2 ∨ i = 3 ∨ i = 5 then 5 else 4 : ℕ) : ℤ) +
        ↑(if i = 1 then 2 else 3 : ℕ)) =
        7 - (if i = 1 then 3 else 0) + (if i = 2 then 1 else 0) +
          (if i = 3 then 1 else 0) + (if i = 5 then 1 else 0) := by
    have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : 2 % n = 2 := Nat.mod_eq_of_lt (by omega)
    have h3 : 3 % n = 3 := Nat.mod_eq_of_lt (by omega)
    have h5 : 5 % n = 5 := Nat.mod_eq_of_lt (by omega)
    by_cases hi : i = 1
    · subst i
      simp [Fin.ext_iff, h1, h2, h3, h5]
    by_cases hj : i = 2
    · subst i
      simp [Fin.ext_iff, h1, h2, h3, h5]
    by_cases hk : i = 3
    · subst i
      simp [Fin.ext_iff, h1, h2, h3, h5]
    by_cases hl : i = 5
    · subst i
      simp [Fin.ext_iff, h1, h2, h3, h5]
    · simp [hi, hj, hk, hl]
  exact_mod_cast (show
    ((↑(∑ i : Fin n, ((if i = 1 then 2 else if i = 2 ∨ i = 3 ∨ i = 5 then 5 else 4 : ℕ) +
      (if i = 1 then 2 else 3 : ℕ)))) : ℤ) = (↑(7 * n) : ℤ) by
    rw [Nat.cast_sum]
    simp_rw [Nat.cast_add, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp
    omega)

private theorem extend_large
    {n : ℕ} [NeZero n] (hn : 8 ≤ n)
    (hc : (differenceProduct (cyclePairs n)).coeff
      (Finsupp.equivFunOnFinite.symm (longCycleExponents n)) ≠ 0)
    (C : CycleSpokes G n) (hd : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ (v : V) (p : G.Walk v v), p.IsCycle → n ≤ p.length)
    {a : G.edgeSet → Fin 10} (ha : validOn G (kept G (cycleSet G C)) a) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  refine extend_cycle_from_coefficient G C (by omega)
    (tips_injective G C (by omega) hmin) ha [] (fun i j h =>
      (tips_nonadjacent_of_large G C (by omega) hmin i j h).elim)
    (cyclePairs n) _ (fun _ _ h => Or.inl (by simpa using h))
    (longCycleExponents_degree hn) hc ?_ ?_
  · intro i
    simp only [Finsupp.coe_equivFunOnFinite_symm, longCycleExponents_x]
    have h := ring_available_ge G C hd a i
    split <;> (try split) <;> omega
  · intro i
    simp only [Finsupp.coe_equivFunOnFinite_symm, longCycleExponents_y]
    have h := spoke_available_ge G C hd a i
    split <;> omega

end PolynomialCertificate

section HallExtension

variable {I K : Type*} [DecidableEq I] [DecidableEq K]

private def hallCondition (s : Finset I) (L : I → Finset K) : Prop :=
  ∀ t ⊆ s, #t ≤ #(t.biUnion L)

private theorem hall_representatives [Nonempty K] (s : Finset I) (L : I → Finset K)
    (h : hallCondition s L) :
    ∃ b : I → K, (∀ i ∈ s, b i ∈ L i) ∧ Set.InjOn b s := by
  classical
  obtain ⟨g, gi, gm⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun i : s => L i.val)).mp (by
      intro t
      let u := t.image (fun i : s => i.val)
      have hu : u ⊆ s := by
        intro i hi
        obtain ⟨j, _, rfl⟩ := mem_image.mp hi
        exact j.property
      have he : u.biUnion L = t.biUnion (fun i : s => L i.val) := by
        ext x
        simp [u, mem_biUnion, mem_image]
      have hc : #u = #t := card_image_of_injective t Subtype.val_injective
      simpa only [he, hc] using h u hu)
  let b (i : I) := if hi : i ∈ s then g ⟨i, hi⟩ else Classical.choice ‹Nonempty K›
  refine ⟨b, fun i hi => ?_, fun i hi j hj eq => ?_⟩
  · simpa only [b, dif_pos hi] using gm ⟨i, hi⟩
  · change i ∈ s at hi
    change j ∈ s at hj
    exact congrArg Subtype.val
      (gi (by simpa only [b, dif_pos hi, dif_pos hj] using eq : g ⟨i, hi⟩ = g ⟨j, hj⟩))

omit [DecidableEq I] in
private theorem list_card_le_union (L : I → Finset K) {s : Finset I} {i : I} (hi : i ∈ s) :
    #(L i) ≤ #(s.biUnion L) :=
  card_le_card (fun _ h => mem_biUnion.mpr ⟨i, hi, h⟩)

omit [DecidableEq I] in
private theorem list_pair_has_common (L : I → Finset K) {s : Finset I} {i j : I}
    (hi : i ∈ s) (hj : j ∈ s) (h : #(s.biUnion L) < #(L i) + #(L j)) :
    ∃ a, a ∈ L i ∧ a ∈ L j := by
  have hc : #(L i ∪ L j) ≤ #(s.biUnion L) := card_le_card (by
    intro a ha
    exact (mem_union.mp ha).elim (fun h => mem_biUnion.mpr ⟨i, hi, h⟩)
      (fun h => mem_biUnion.mpr ⟨j, hj, h⟩))
  have hsum := card_union_add_card_inter (L i) (L j)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #(L i ∩ L j) by omega)
  exact ⟨a, mem_inter.mp ha⟩

omit [DecidableEq I] in
private theorem family_union_erase (s : Finset I) (L : I → Finset K) (a : K) :
    (s.biUnion fun i => (L i).erase a) = (s.biUnion L).erase a := by
  ext k
  simp only [mem_biUnion, mem_erase]
  constructor
  · rintro ⟨i, hi, ha, hk⟩
    exact ⟨ha, i, hi, hk⟩
  · rintro ⟨ha, i, hi, hk⟩
    exact ⟨i, hi, ha, hk⟩

private theorem card_erase_loss (s : Finset K) (a : K) : #s ≤ #(s.erase a) + 1 := by
  by_cases h : a ∈ s
  · rw [card_erase_of_mem h]
    omega
  · rw [erase_eq_of_notMem h]
    omega

omit [DecidableEq I] in
private theorem hall_from_large_lists (s : Finset I) (L : I → Finset K)
    (h : ∀ i ∈ s, #s ≤ #(L i)) : hallCondition s L := by
  intro t ht
  by_cases hne : t.Nonempty
  · obtain ⟨i, hi⟩ := hne
    exact (card_le_card ht).trans ((h i (ht hi)).trans (list_card_le_union L hi))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

private def listColour (s : Finset I) (L : I → Finset K) (r : I → I → Prop)
    (b : I → K) : Prop :=
  (∀ i ∈ s, b i ∈ L i) ∧ (∀ i ∈ s, ∀ j ∈ s, r i j → b i ≠ b j)

private theorem hall_listColour [Nonempty K] (s : Finset I) (L : I → Finset K)
    (r : I → I → Prop) (hrefl : ∀ i, ¬ r i i) (h : hallCondition s L) :
    ∃ b, listColour s L r b := by
  obtain ⟨b, hb, hi⟩ := hall_representatives s L h
  refine ⟨b, hb, fun i hi' j hj h₁ h₂ => ?_⟩
  have he := hi hi' hj h₂
  subst j
  exact hrefl i h₁

private theorem paintConstant {L : I → Finset K} {r : I → I → Prop} {s t : Finset I}
    {a : K} {b : I → K} (hdisj : Disjoint s t) (ha : ∀ i ∈ s, a ∈ L i)
    (hs : ∀ i ∈ s, ∀ j ∈ s, ¬ r i j)
    (ht : listColour t (fun i => (L i).erase a) r b) :
    ∃ c, listColour (s ∪ t) L r c := by
  let c (i : I) := if i ∈ s then a else b i
  have hd : ∀ i ∈ t, i ∉ s := disjoint_right.mp hdisj
  refine ⟨c, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with his | hit
    · simpa only [c, if_pos his] using ha i his
    · simpa only [c, if_neg (hd i hit)] using (mem_erase.mp (ht.1 i hit)).2
  · intro i hi j hj hr
    rcases mem_union.mp hi with his | hit <;> rcases mem_union.mp hj with hjs | hjt
    · exact (hs i his j hjs hr).elim
    · simpa only [c, if_pos his, if_neg (hd j hjt)] using (mem_erase.mp (ht.1 j hjt)).1.symm
    · simpa only [c, if_neg (hd i hit), if_pos hjs] using (mem_erase.mp (ht.1 i hit)).1
    · simpa only [c, if_neg (hd i hit), if_neg (hd j hjt)] using ht.2 i hit j hjt hr

/-- If no union of lists indexed outside `R` can be too small, a Hall obstruction
has to exceed both the smaller lists' bound and the large lists' bound. -/
private theorem hall_failure_large {R P T : Finset I} {L : I → Finset K} {a b : ℕ}
    (ht : T ⊆ R ∪ P) (hb : #(T.biUnion L) < #T)
    (ha : #P ≤ a) (hsmall : ∀ i ∈ T, a ≤ #(L i)) (hlarge : ∀ i ∈ R, b ≤ #(L i)) :
    b < #T := by
  have hne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hne
  have hx := (hsmall i hi).trans (list_card_le_union L hi)
  have hnot : ¬ T ⊆ P := fun h => by
    have := (card_le_card h).trans ha
    omega
  obtain ⟨j, hj, hjP⟩ := not_subset.mp hnot
  exact ((hlarge j ((mem_union.mp (ht hj)).resolve_right hjP)).trans
    (list_card_le_union L hj)).trans_lt hb

omit [DecidableEq I] in
private theorem hall_failure {s : Finset I} {L : I → Finset K} (h : ¬ hallCondition s L) :
    ∃ t ⊆ s, #(t.biUnion L) < #t := by
  classical
  by_contra h'
  apply h
  intro t ht
  apply le_of_not_gt
  exact fun he => h' ⟨t, ht, he⟩

private theorem square_finish_merge [Nonempty K] {R P Q : Finset I} {L : I → Finset K}
    {r : I → I → Prop} (hrefl : ∀ i, ¬ r i i)
    (hR : #R = 4) (hQ : #Q = 2) (hRQ : Disjoint R Q) (hP : Disjoint P (R ∪ Q))
    (hlistR : ∀ i ∈ R, 6 ≤ #(L i)) (hlistQ : ∀ i ∈ Q, 4 ≤ #(L i))
    (hp : ∀ i ∈ P, ∀ j ∈ P, ¬ r i j) (a : K) (ha : ∀ i ∈ P, a ∈ L i)
    (hrest : 7 ≤ #(R.biUnion L) ∨ (∀ i ∈ Q, ∀ j ∈ Q, ¬ r i j)) :
    ∃ b, listColour (P ∪ (R ∪ Q)) L r b := by
  classical
  let A (i : I) := (L i).erase a
  have hsmall (i : I) (hi : i ∈ R ∪ Q) : 3 ≤ #(A i) := by
    change 3 ≤ #((L i).erase a)
    have h := card_erase_loss (L i) a
    rcases mem_union.mp hi with hi | hi
    · have := hlistR i hi
      omega
    · have := hlistQ i hi
      omega
  have hlarge (i : I) (hi : i ∈ R) : 5 ≤ #(A i) := by
    change 5 ≤ #((L i).erase a)
    have := hlistR i hi
    have := card_erase_loss (L i) a
    omega
  by_cases hhall : hallCondition (R ∪ Q) A
  · obtain ⟨b, hb⟩ := hall_listColour _ _ r hrefl hhall
    exact paintConstant hP ha hp hb
  · obtain ⟨t, ht, hbad⟩ := hall_failure hhall
    have hsize := hall_failure_large ht hbad (show #Q ≤ 3 by omega)
      (fun i hi => hsmall i (ht hi)) hlarge
    have hs : #(R ∪ Q) = 6 := by rw [card_union_of_disjoint hRQ, hR, hQ]
    have ht' : t = R ∪ Q := eq_of_subset_of_card_le ht (by omega)
    subst t
    rcases hrest with hrich | hq
    · have hsub : R.biUnion L ⊆ (R ∪ Q).biUnion L := by
        intro x hx
        obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨i, mem_union_left _ hi, hm⟩
      have hfull := hrich.trans (card_le_card hsub)
      have hloss := card_erase_loss ((R ∪ Q).biUnion L) a
      change #((R ∪ Q).biUnion (fun i => (L i).erase a)) < #(R ∪ Q) at hbad
      rw [family_union_erase] at hbad
      omega
    · obtain ⟨i,j,hij,hqset⟩ := card_eq_two.mp hQ
      have hi : i ∈ Q := by simp [hqset]
      have hj : j ∈ Q := by simp [hqset]
      have hbound : #((R ∪ Q).biUnion A) < #(A i) + #(A j) := by
        have := hsmall i (mem_union_right _ hi)
        have := hsmall j (mem_union_right _ hj)
        omega
      obtain ⟨b, hbi, hbj⟩ := list_pair_has_common A
        (mem_union_right R hi) (mem_union_right R hj) hbound
      have hbQ : ∀ k ∈ Q, b ∈ A k := by
        intro k hk
        rcases (show k = i ∨ k = j by simpa [hqset] using hk) with rfl | rfl
        · exact hbi
        · exact hbj
      have hlast : hallCondition R (fun k => (A k).erase b) := by
        apply hall_from_large_lists
        intro k hk
        have := card_erase_loss (A k) b
        have := hlarge k hk
        omega
      obtain ⟨c, hc⟩ := hall_listColour _ _ r hrefl hlast
      obtain ⟨d, hd⟩ := paintConstant hRQ.symm hbQ hq hc
      rw [union_comm] at hd
      exact paintConstant hP ha hp hd

private def pairIndependent (r : I → I → Prop) (s : Finset I) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬ r i j

private theorem pairIndependent_pair_iff {r : I → I → Prop} (hs : Std.Symm r)
    (hrefl : ∀ i, ¬ r i i) {i j : I} :
    pairIndependent r {i,j} ↔ ¬ r i j := by
  constructor
  · intro h
    exact h i (by simp) j (by simp)
  · intro hj a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hrefl _
    · exact hj
    · exact fun h => hj (hs.symm _ _ h)
    · exact hrefl _

private theorem square_lists [Nonempty K] {R P Q : Finset I} {L : I → Finset K}
    (r : I → I → Prop) (hrefl : ∀ i, ¬ r i i)
    (hRc : #R = 4) (hPc : #P = 2) (hQc : #Q = 2)
    (hRP : Disjoint R P) (hRQ : Disjoint R Q) (hPQ : Disjoint P Q)
    (hL₄ : ∀ i ∈ R ∪ (P ∪ Q), 4 ≤ #(L i)) (hL₆ : ∀ i ∈ R, 6 ≤ #(L i))
    (h₇ : (¬ pairIndependent r P ∨ ¬ pairIndependent r Q) →
      ∀ t ⊆ R ∪ (P ∪ Q), 7 ≤ #t → 7 ≤ #(t.biUnion L))
    (h₈ : ¬ pairIndependent r P → ¬ pairIndependent r Q →
      8 ≤ #((R ∪ (P ∪ Q)).biUnion L))
    (hR₇ : (¬ pairIndependent r P ∨ ¬ pairIndependent r Q) → 7 ≤ #(R.biUnion L)) :
    ∃ b, listColour (R ∪ (P ∪ Q)) L r b := by
  classical
  let S := R ∪ (P ∪ Q)
  have hs : #S = 8 := by
    change #(R ∪ (P ∪ Q)) = 8
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hRP, hRQ⟩),
      card_union_of_disjoint hPQ, hRc, hPc, hQc]
  by_cases hHall : hallCondition S L
  · exact hall_listColour S L r hrefl hHall
  obtain ⟨T,hT,hbad⟩ := hall_failure hHall
  have hb : 6 < #T := hall_failure_large hT hbad
    (show #(P ∪ Q) ≤ 4 by rw [card_union_of_disjoint hPQ, hPc, hQc])
    (fun i hi => hL₄ _ (hT hi)) hL₆
  have htop := card_le_card hT
  have merge {A B : Finset I} (hAc : #A = 2) (hBc : #B = 2)
      (hRA : Disjoint R A) (hRB : Disjoint R B) (hAB : Disjoint A B)
      (heq : R ∪ (A ∪ B) = S) (hAT : A ⊆ T) (hA : pairIndependent r A)
      (hB : 7 ≤ #(R.biUnion L) ∨ pairIndependent r B) :
      ∃ b, listColour S L r b := by
    obtain ⟨i,j,hij,hAs⟩ := card_eq_two.mp hAc
    have hi : i ∈ T := hAT (by simp [hAs])
    have hj : j ∈ T := hAT (by simp [hAs])
    have hLi := hL₄ i (hT hi)
    have hLj := hL₄ j (hT hj)
    obtain ⟨a, hai, haj⟩ := list_pair_has_common L hi hj (by omega)
    have ha : ∀ k ∈ A, a ∈ L k := by
      intro k hk
      rcases (show k = i ∨ k = j by simpa [hAs] using hk) with rfl | rfl
      · exact hai
      · exact haj
    have hLB : ∀ k ∈ B, 4 ≤ #(L k) := by
      intro k hk
      apply hL₄
      change k ∈ S
      rw [← heq]
      exact mem_union_right _ (mem_union_right _ hk)
    obtain ⟨b, hc⟩ := square_finish_merge hrefl hRc hBc hRB
      (disjoint_union_right.mpr ⟨hRA.symm, hAB⟩) hL₆ hLB hA a ha hB
    have he : A ∪ (R ∪ B) = S := by rw [union_left_comm, heq]
    exact ⟨b, he ▸ hc⟩
  by_cases hP : pairIndependent r P
  · by_cases hQ : pairIndependent r Q
    · have hor : P ⊆ T ∨ Q ⊆ T := by
        by_contra hn
        obtain ⟨i, hi, hiT⟩ := not_subset.mp (fun h => hn (Or.inl h))
        obtain ⟨j, hj, hjT⟩ := not_subset.mp (fun h => hn (Or.inr h))
        have hiS : i ∈ S := mem_union_right _ (mem_union_left _ hi)
        have hjS : j ∈ S := mem_union_right _ (mem_union_right _ hj)
        have hne : j ≠ i := fun he => disjoint_left.mp hPQ hi (he ▸ hj)
        have hsub : T ⊆ (S.erase i).erase j := by
          intro k hk
          exact mem_erase.mpr ⟨fun he => hjT (he ▸ hk),
            mem_erase.mpr ⟨fun he => hiT (he ▸ hk), hT hk⟩⟩
        have hcard := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hjS⟩), card_erase_of_mem hiS, hs] at hcard
        omega
      exact hor.elim (fun ht => merge hPc hQc hRP hRQ hPQ rfl ht hP (Or.inr hQ))
        (fun ht => merge hQc hPc hRQ hRP hPQ.symm (by rw [union_comm Q P])
          ht hQ (Or.inr hP))
    · have h₇' := h₇ (Or.inr hQ) T hT (by omega)
      have heq : T = S := eq_of_subset_of_card_le hT (by omega)
      refine merge hPc hQc hRP hRQ hPQ rfl ?_ hP (Or.inl (hR₇ (Or.inr hQ)))
      intro i hi
      rw [heq]
      exact mem_union_right _ (mem_union_left _ hi)
  · have h₇' := h₇ (Or.inl hP) T hT (by omega)
    have heq : T = S := eq_of_subset_of_card_le hT (by omega)
    by_cases hQ : pairIndependent r Q
    · refine merge hQc hPc hRQ hRP hPQ.symm (by rw [union_comm Q P]) ?_ hQ
        (Or.inl (hR₇ (Or.inl hP)))
      intro i hi
      rw [heq]
      exact mem_union_right _ (mem_union_right _ hi)
    · rw [heq] at hbad
      have hfull : 8 ≤ #(S.biUnion L) := h₈ hP hQ
      omega

end HallExtension

section Square

private def squareR : Finset (Fin 8) :=
  {cycleX (0 : Fin 4), cycleX (1 : Fin 4), cycleX (2 : Fin 4), cycleX (3 : Fin 4)}

private def squareP : Finset (Fin 8) := {cycleY (0 : Fin 4), cycleY (2 : Fin 4)}

private def squareQ : Finset (Fin 8) := {cycleY (1 : Fin 4), cycleY (3 : Fin 4)}

private theorem square_partition : squareR ∪ (squareP ∪ squareQ) = univ := by decide

private theorem square_sizes : #squareR = 4 ∧ #squareP = 2 ∧ #squareQ = 2 := by decide

private theorem square_disjoint :
    Disjoint squareR squareP ∧ Disjoint squareR squareQ ∧ Disjoint squareP squareQ := by decide

private theorem squareR_mem :
    ∀ i : Fin 8, i ∈ squareR → ∃ j : Fin 4, i = cycleX j := by decide

private theorem squareR_has (i : Fin 4) : cycleX i ∈ squareR := by
  fin_cases i <;> decide

private theorem large_square_family_has_pair {t p q : Finset (Fin 8)}
    (ht : 7 ≤ #t) (hpq : Disjoint p q) : p ⊆ t ∨ q ⊆ t := by
  classical
  by_contra hn
  obtain ⟨i, hi, hiT⟩ := not_subset.mp (fun h => hn (Or.inl h))
  obtain ⟨j, hj, hjT⟩ := not_subset.mp (fun h => hn (Or.inr h))
  have hne : j ≠ i := fun he => disjoint_left.mp hpq hi (he ▸ hj)
  have hsub : t ⊆ ((univ : Finset (Fin 8)).erase i).erase j := by
    intro k hk
    exact mem_erase.mpr ⟨fun he => hjT (he ▸ hk), mem_erase.mpr
      ⟨fun he => hiT (he ▸ hk), mem_univ _⟩⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ j⟩),
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hcard
  omega

private theorem list_union_le_family (L : Fin 8 → Finset (Fin 10)) {i j : Fin 8}
    {t : Finset (Fin 8)} (hi : i ∈ t) (hj : j ∈ t) :
    #(L i ∪ L j) ≤ #(t.biUnion L) :=
  card_le_card (fun _ h => (mem_union.mp h).elim
    (fun hm => mem_biUnion.mpr ⟨i, hi, hm⟩) (fun hm => mem_biUnion.mpr ⟨j, hj, hm⟩))

private theorem neighboring_ring_lists_ge (L : Fin 8 → Finset (Fin 10))
    (F : Fin 4 → Finset (Fin 10)) (hF : ∀ i, #(F i) ≤ 2)
    (hL : ∀ i, L (cycleX i) = univ \ (F i ∪ F (i + 1))) (i : Fin 4)
    (hi : #(F (i - 1) ∩ F (i + 1)) ≤ 1) :
    7 ≤ #(L (cycleX (i - 1)) ∪ L (cycleX i)) := by
  classical
  have he : L (cycleX (i - 1)) ∪ L (cycleX i) =
      univ \ (F i ∪ (F (i - 1) ∩ F (i + 1))) := by
    ext a
    rw [hL, hL, sub_add_cancel]
    simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_inter]
    tauto
  rw [he, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have := card_union_le (F i) (F (i - 1) ∩ F (i + 1))
  have := hF i
  omega

private theorem square_ring_list_bounds (L : Fin 8 → Finset (Fin 10))
    (F : Fin 4 → Finset (Fin 10)) (hF : ∀ i, #(F i) ≤ 2)
    (hL : ∀ i, L (cycleX i) = univ \ (F i ∪ F (i + 1)))
    (hOpp : #(F 0 ∩ F 2) ≤ 1 ∨ #(F 1 ∩ F 3) ≤ 1) :
    7 ≤ #(squareR.biUnion L) ∧ ∀ T : Finset (Fin 8), 7 ≤ #T → 7 ≤ #(T.biUnion L) := by
  classical
  have bound {i j : Fin 4}
      (hi : #(F (i - 1) ∩ F (i + 1)) ≤ 1)
      (hj : #(F (j - 1) ∩ F (j + 1)) ≤ 1)
      (hd : Disjoint ({@cycleX 4 (i - 1), cycleX i} : Finset (Fin 8))
        {@cycleX 4 (j - 1), cycleX j}) :
      7 ≤ #(squareR.biUnion L) ∧ ∀ T : Finset (Fin 8), 7 ≤ #T → 7 ≤ #(T.biUnion L) := by
    have h₁ := neighboring_ring_lists_ge L F hF hL i hi
    have h₂ := neighboring_ring_lists_ge L F hF hL j hj
    refine ⟨h₁.trans (list_union_le_family L (squareR_has _) (squareR_has _)), ?_⟩
    intro T hT
    rcases large_square_family_has_pair hT hd with ha | hb
    · exact h₁.trans (list_union_le_family L (ha (by simp)) (ha (by simp)))
    · exact h₂.trans (list_union_le_family L (hb (by simp)) (hb (by simp)))
  rcases hOpp with h | h
  · refine bound (i := 1) (j := 3) ?_ ?_ (by decide)
    · change #(F 0 ∩ F 2) ≤ 1
      exact h
    · change #(F 2 ∩ F 0) ≤ 1
      rwa [inter_comm]
  · refine bound (i := 2) (j := 0) ?_ ?_ (by decide)
    · change #(F 1 ∩ F 3) ≤ 1
      exact h
    · change #(F 3 ∩ F 1) ≤ 1
      rwa [inter_comm]

private theorem square_ring_full_ge (L : Fin 8 → Finset (Fin 10))
    (F : Fin 4 → Finset (Fin 10)) (hL : ∀ i, L (cycleX i) = univ \ (F i ∪ F (i + 1)))
    (h₀ : #(F 0 ∩ F 2) ≤ 1) (h₁ : #(F 1 ∩ F 3) ≤ 1) :
    8 ≤ #(squareR.biUnion L) := by
  classical
  have he : squareR.biUnion L = univ \ ((F 0 ∩ F 2) ∪ (F 1 ∩ F 3)) := by
    ext a
    simp only [squareR, biUnion_insert, singleton_biUnion,
      hL, mem_union, mem_sdiff, mem_univ, true_and, mem_inter]
    change
      (¬(a ∈ F 0 ∨ a ∈ F 1) ∨ ¬(a ∈ F 1 ∨ a ∈ F 2) ∨
        ¬(a ∈ F 2 ∨ a ∈ F 3) ∨ ¬(a ∈ F 3 ∨ a ∈ F 0)) ↔
      ¬((a ∈ F 0 ∧ a ∈ F 2) ∨ (a ∈ F 1 ∧ a ∈ F 3))
    tauto
  rw [he, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have := card_union_le (F 0 ∩ F 2) (F 1 ∩ F 3)
  omega

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
private theorem opposite_spoke_conflict_iff (C : CycleSpokes G 4) (i : Fin 4) :
    conflicts G (spokeEdge G C i) (spokeEdge G C (i + 2)) ↔
      C.tip i = C.tip (i + 2) ∨ G.Adj (C.tip i) (C.tip (i + 2)) := by
  have hbad : ∀ i : Fin 4, ¬ (i + 2 = i ∨ i + 2 = i + 1 ∨ i + 2 = i - 1) := by
    decide
  constructor
  · rintro ⟨_, a, ha, b, hb, h⟩
    change a ∈ s(C.vertex i, C.tip i) at ha
    change b ∈ s(C.vertex (i + 2), C.tip (i + 2)) at hb
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact (hbad i (vertex_touch G C h)).elim
    · exact Or.inl (vertex_tip_touch_eq G C h).symm
    · exact Or.inl (vertex_tip_touch_eq G C (h.elim
        (fun hh => Or.inl hh.symm) (fun hh => Or.inr hh.symm)))
    · exact h
  · intro h
    have hne : i ≠ i + 2 := fun he => hbad i (Or.inl he.symm)
    exact ⟨fun he => hne (spokeEdge_injective G C he), C.tip i, by simp [spokeEdge],
      C.tip (i + 2), by simp [spokeEdge], h⟩

private theorem extend_square
    (C : CycleSpokes G 4) (hd : ∀ v, G.degree v ≤ 3)
    {a : G.edgeSet → Fin 10} (ha : validOn G (kept G (cycleSet G C)) a) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  let s₀ := kept G (cycleSet G C)
  let cut := ringEdges G C ∪ spokeEdges G C
  let idx : Fin 8 ≃ ↥cut := cycleIndex G C (by decide)
  let L (i : Fin 8) := available G s₀ a (idx i).val
  let r (i j : Fin 8) := conflicts G (idx i).val (idx j).val
  let F := tipColors G C a
  have hiX (i : Fin 4) : (idx (cycleX i)).val = ringEdge G C i :=
    cycleIndex_x G C (by decide) i
  have hiY (i : Fin 4) : (idx (cycleY i)).val = spokeEdge G C i :=
    cycleIndex_y G C (by decide) i
  have hLX (i : Fin 4) : L (cycleX i) = univ \ (F i ∪ F (i + 1)) := by
    simpa only [L, hiX, F, s₀] using ring_available_eq G C a i
  have h₄ (i : Fin 8) : 4 ≤ #(L i) := by
    rcases cycleVar_cases (n := 4) i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simpa only [L, hiX, s₀] using (by decide : 4 ≤ 6).trans (ring_available_ge G C hd a j)
    · simpa only [L, hiY, s₀] using spoke_available_ge G C hd a j
  have h₆ (i : Fin 8) (hi : i ∈ squareR) : 6 ≤ #(L i) := by
    obtain ⟨j,rfl⟩ := squareR_mem i hi
    simpa only [L, hiX, s₀] using ring_available_ge G C hd a j
  have hs : Std.Symm r := ⟨fun i j h => (conflicts_symm G).symm (idx i).val (idx j).val h⟩
  have hne (i : Fin 8) : ¬ r i i := fun h => h.1 rfl
  have badP (h : ¬ pairIndependent r squareP) : #(F 0 ∩ F 2) ≤ 1 := by
    have hr := Classical.not_not.mp (fun hh => h ((pairIndependent_pair_iff hs hne).mpr hh))
    have hc : conflicts G (spokeEdge G C 0) (spokeEdge G C 2) := by
      simpa only [r, hiY] using hr
    exact tipColors_inter_le_one G C hd a ha (by decide)
      ((opposite_spoke_conflict_iff G C 0).mp hc)
  have badQ (h : ¬ pairIndependent r squareQ) : #(F 1 ∩ F 3) ≤ 1 := by
    have hr := Classical.not_not.mp (fun hh => h ((pairIndependent_pair_iff hs hne).mpr hh))
    have hc : conflicts G (spokeEdge G C 1) (spokeEdge G C 3) := by
      simpa only [r, hiY] using hr
    exact tipColors_inter_le_one G C hd a ha (by decide)
      ((opposite_spoke_conflict_iff G C 1).mp hc)
  have hRing (h : ¬ pairIndependent r squareP ∨ ¬ pairIndependent r squareQ) :=
    square_ring_list_bounds L F (tipColors_card_le_two G C hd a) hLX (h.imp badP badQ)
  have h₈ (hp : ¬ pairIndependent r squareP) (hq : ¬ pairIndependent r squareQ) :
      8 ≤ #((squareR ∪ (squareP ∪ squareQ)).biUnion L) := by
    refine (square_ring_full_ge L F hLX (badP hp) (badQ hq)).trans (card_le_card ?_)
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i, mem_union_left _ hi, hxi⟩
  obtain ⟨f, hf⟩ := square_lists r hne square_sizes.1 square_sizes.2.1 square_sizes.2.2
    square_disjoint.1 square_disjoint.2.1 square_disjoint.2.2 (fun i _ => h₄ i) h₆
    (fun h T _ ht => (hRing h).2 T ht) h₈
    (fun h => (hRing h).1)
  rw [square_partition] at hf
  let b (e : G.edgeSet) : Fin 10 := if h : e ∈ cut then f (idx.symm ⟨e,h⟩) else 0
  have hlt : validOn G cut b := by
    intro e he e' he' hee'
    let i := idx.symm ⟨e,he⟩
    let j := idx.symm ⟨e',he'⟩
    have h₁ : idx i = ⟨e,he⟩ := idx.apply_symm_apply _
    have h₂ : idx j = ⟨e',he'⟩ := idx.apply_symm_apply _
    have hr : r i j := by simpa only [r, h₁, h₂] using hee'
    simpa only [b, dif_pos he, dif_pos he', i, j] using hf.2 i (mem_univ _) j (mem_univ _) hr
  have hav : ∀ e ∈ cut, b e ∈ available G s₀ a e := by
    intro e he
    simpa only [b, dif_pos he, L, idx.apply_symm_apply] using
      hf.1 (idx.symm ⟨e,he⟩) (mem_univ _)
  obtain ⟨c, hc⟩ := combine_colours G ha hlt (kept_ring_spoke_disjoint G C) hav
  have he : s₀ ∪ cut = univ := cycle_partition G C
  rw [he] at hc
  exact ⟨c, strong_of_conflicts G c (fun i j => hc i (mem_univ _) j (mem_univ _))⟩

private theorem extend_square_of_length {n : ℕ} [NeZero n] (h : n = 4)
    (C : CycleSpokes G n) (hd : ∀ v, G.degree v ≤ 3)
    {a : G.edgeSet → Fin 10} (ha : validOn G (kept G (cycleSet G C)) a) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  subst n
  exact extend_square G C hd ha

end Square

section CoefficientSlices

variable {J : Type*} [DecidableEq J]

/-- Extract the coefficient of one variable and retain the others as indeterminates. -/
private noncomputable def slice (i : J) (k : ℕ) :
    MvPolynomial J ℤ →+ MvPolynomial J ℤ :=
  (Finsupp.liftAddHom fun (m : J →₀ ℕ) =>
    if m i = k then (MvPolynomial.monomial (m.erase i)).toAddMonoidHom else 0).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

omit [DecidableEq J] in
private theorem slice_monomial (i : J) (k : ℕ) (m : J →₀ ℕ) (a : ℤ) :
    slice i k (MvPolynomial.monomial m a) =
      if m i = k then MvPolynomial.monomial (m.erase i) a else 0 := by
  unfold slice
  change Finsupp.liftAddHom _ (Finsupp.single m a) = _
  rw [Finsupp.liftAddHom_apply_single]
  split <;> simp_all

private theorem coeff_slice (i : J) (k : ℕ) (m : J →₀ ℕ) (p : MvPolynomial J ℤ) :
    (slice i k p).coeff m =
      if m i = 0 then p.coeff (m + Finsupp.single i k) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [slice_monomial]
    have hchar : s i = k ∧ s.erase i = m ↔ m i = 0 ∧ s = m + Finsupp.single i k := by
      constructor
      · rintro ⟨hi, he⟩
        rw [← he]
        refine ⟨Finsupp.erase_same, ?_⟩
        ext j
        by_cases hj : j = i
        · subst j
          simp [hi]
        · simp [Finsupp.erase_ne hj, Finsupp.single_eq_of_ne hj]
      · rintro ⟨hi, he⟩
        rw [he]
        refine ⟨by simp [hi], ?_⟩
        ext j
        by_cases hj : j = i
        · subst j
          simp [hi]
        · simp [Finsupp.erase_ne hj]
    by_cases hm : m i = 0 <;> by_cases hs : s i = k <;>
      by_cases he : s.erase i = m <;> by_cases hsum : s = m + Finsupp.single i k <;>
      simp [hm, hs, he, hsum, MvPolynomial.coeff_monomial] at hchar ⊢
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]
    split <;> simp

private theorem slice_mul_monomial_of_zero (i : J) (k : ℕ) (p : MvPolynomial J ℤ)
    (m : J →₀ ℕ) (a : ℤ) (hm : m i = 0) :
    slice i k (p * MvPolynomial.monomial m a) =
      slice i k p * MvPolynomial.monomial m a := by
  induction p using MvPolynomial.induction_on' with
  | monomial s b =>
    have he : (s + m).erase i = s.erase i + m := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hm]
      · simp [Finsupp.erase_ne hj]
    simp only [MvPolynomial.monomial_mul, slice_monomial, Finsupp.add_apply, hm,
      add_zero, he]
    split <;> simp
  | add p q hp hq =>
    simp only [add_mul, map_add, hp, hq]

private theorem slice_mul_X_of_ne (i : J) (k : ℕ) (p : MvPolynomial J ℤ)
    {j : J} (h : i ≠ j) :
    slice i k (p * MvPolynomial.X j) = slice i k p * MvPolynomial.X j :=
  slice_mul_monomial_of_zero i k p _ _ (Finsupp.single_eq_of_ne h)

private theorem slice_product_of_disjoint (i : J) (k : ℕ) (p : MvPolynomial J ℤ)
    (l : List (J × J)) (h : ∀ e ∈ l, i ≠ e.1 ∧ i ≠ e.2) :
    slice i k (p * differenceProduct l) = slice i k p * differenceProduct l := by
  induction l generalizing p with
  | nil => simp [differenceProduct]
  | cons e l ih =>
    have ht : ∀ f ∈ l, i ≠ f.1 ∧ i ≠ f.2 := fun f hf => h f (List.mem_cons_of_mem _ hf)
    have he := h e (List.mem_cons_self)
    simp only [differenceProduct, List.map_cons, List.prod_cons]
    rw [← mul_assoc, ← mul_assoc, ← differenceProduct, ih _ ht]
    congr 1
    rw [mul_sub, map_sub, slice_mul_X_of_ne _ _ _ he.1, slice_mul_X_of_ne _ _ _ he.2, ← mul_sub]

omit [DecidableEq J] in
private theorem coeff_zero_of_var_absent (i : J) (p : MvPolynomial J ℤ)
    (hp : i ∉ p.vars) (m : J →₀ ℕ) (hm : m i ≠ 0) : p.coeff m = 0 := by
  by_contra hn
  exact hp ((MvPolynomial.mem_vars_iff_mem_support i).mpr
    ⟨m, MvPolynomial.mem_support_iff.mpr hn, Finsupp.mem_support_iff.mpr hm⟩)

private theorem slice_mul_of_var_absent (i : J) (k : ℕ) (p q : MvPolynomial J ℤ)
    (h : i ∉ q.vars) : slice i k (p * q) = slice i k p * q := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum q]
  conv_rhs => rw [MvPolynomial.as_sum q]
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply slice_mul_monomial_of_zero
  by_contra hn
  exact h ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hn⟩)

private theorem slice_pow_of_var_absent (i : J) (p : MvPolynomial J ℤ)
    (hp : i ∉ p.vars) (k e : ℕ) :
    slice i k (p * MvPolynomial.X i ^ e) = if e = k then p else 0 := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_slice]
  by_cases hd : d i = 0
  · rw [if_pos hd, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
    have hle : Finsupp.single i e ≤ d + Finsupp.single i k ↔ e ≤ k := by
      simp [Finsupp.single_le_iff, hd]
    simp only [hle]
    by_cases he : e = k
    · subst e
      simp
    · rw [if_neg he, MvPolynomial.coeff_zero]
      by_cases hh : e ≤ k
      · rw [if_pos hh, mul_one]
        apply coeff_zero_of_var_absent i p hp
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, hd, zero_add]
        omega
      · simp [hh]
  · rw [if_neg hd]
    by_cases he : e = k
    · rw [if_pos he, coeff_zero_of_var_absent i p hp d hd]
    · simp [he]

private theorem slice_degree_zero (i : J) (p : MvPolynomial J ℤ)
    (hp : i ∉ p.vars) (k : ℕ) :
    slice i k p = if k = 0 then p else 0 := by
  simpa [eq_comm] using slice_pow_of_var_absent i p hp k 0

omit [DecidableEq J] in
private theorem absent_X {i j : J} (hne : i ≠ j) :
    i ∉ (MvPolynomial.X j : MvPolynomial J ℤ).vars := by
  simpa only [MvPolynomial.vars_X, mem_singleton] using hne

private theorem absent_add {i : J} {p q : MvPolynomial J ℤ}
    (hp : i ∉ p.vars) (hq : i ∉ q.vars) : i ∉ (p + q).vars :=
  fun h => (mem_union.mp (MvPolynomial.vars_add_subset p q h)).elim hp hq

private theorem absent_sub {i : J} {p q : MvPolynomial J ℤ}
    (hp : i ∉ p.vars) (hq : i ∉ q.vars) : i ∉ (p - q).vars :=
  fun h => (mem_union.mp (MvPolynomial.vars_sub_subset p h)).elim hp hq

private theorem absent_mul {i : J} {p q : MvPolynomial J ℤ}
    (hp : i ∉ p.vars) (hq : i ∉ q.vars) : i ∉ (p * q).vars :=
  fun h => (mem_union.mp (MvPolynomial.vars_mul p q h)).elim hp hq

omit [DecidableEq J] in
private theorem absent_pow {i : J} {p : MvPolynomial J ℤ} (hp : i ∉ p.vars) (n : ℕ) :
    i ∉ (p ^ n).vars := fun h => hp (MvPolynomial.vars_pow p n h)

omit [DecidableEq J] in
private theorem absent_neg {i : J} {p : MvPolynomial J ℤ} (hp : i ∉ p.vars) :
    i ∉ (-p).vars := by simpa only [MvPolynomial.vars_neg] using hp

private theorem slice_power (i : J) (k e : ℕ) :
    slice i k (MvPolynomial.X i ^ e) = if e = k then 1 else 0 := by
  simpa using slice_pow_of_var_absent i 1 (by simp [MvPolynomial.vars_one]) k e

private theorem slice_four_leading (i j₀ j₁ j₂ j₃ : J)
    (h₀ : i ≠ j₀) (h₁ : i ≠ j₁) (h₂ : i ≠ j₂) (h₃ : i ≠ j₃) :
    slice i 4 (differenceProduct [(i,j₀),(i,j₁),(i,j₂),(i,j₃)]) = 1 := by
  let x : MvPolynomial J ℤ := .X i
  let a : MvPolynomial J ℤ := .X j₀
  let b : MvPolynomial J ℤ := .X j₁
  let c : MvPolynomial J ℤ := .X j₂
  let d : MvPolynomial J ℤ := .X j₃
  let A := -(a+b+c+d)
  let B := a*b+a*c+a*d+b*c+b*d+c*d
  let C' := -(a*b*c+a*b*d+a*c*d+b*c*d)
  let D' := a*b*c*d
  have hex : differenceProduct [(i,j₀),(i,j₁),(i,j₂),(i,j₃)] =
      x^4 + A*x^3 + B*x^2 + C'*x^1 + D' := by
    simp only [differenceProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, A, B, C', D', x, a, b, c, d]
    ring
  have ha : i ∉ a.vars := absent_X h₀
  have hb : i ∉ b.vars := absent_X h₁
  have hc : i ∉ c.vars := absent_X h₂
  have hd : i ∉ d.vars := absent_X h₃
  have hA : i ∉ A.vars := absent_neg (absent_add (absent_add (absent_add ha hb) hc) hd)
  have hB : i ∉ B.vars := absent_add (absent_add (absent_add (absent_add (absent_add
    (absent_mul ha hb) (absent_mul ha hc)) (absent_mul ha hd)) (absent_mul hb hc))
    (absent_mul hb hd)) (absent_mul hc hd)
  have hC : i ∉ C'.vars := absent_neg (absent_add (absent_add (absent_add
    (absent_mul (absent_mul ha hb) hc) (absent_mul (absent_mul ha hb) hd))
    (absent_mul (absent_mul ha hc) hd)) (absent_mul (absent_mul hb hc) hd))
  have hD : i ∉ D'.vars := absent_mul (absent_mul (absent_mul ha hb) hc) hd
  rw [hex]
  simp only [x, map_add, slice_power, slice_pow_of_var_absent _ _ hA,
    slice_pow_of_var_absent _ _ hB, slice_pow_of_var_absent _ _ hC, slice_degree_zero _ _ hD]
  norm_num

private theorem slice_three_separator (i j a b : J) (hij : i ≠ j)
    (hja : j ≠ a) (hjb : j ≠ b) :
    slice j 3 ((MvPolynomial.X i + MvPolynomial.X j) *
      differenceProduct [(i,j),(a,j),(j,b)]) = -(MvPolynomial.X a + MvPolynomial.X b) := by
  let x : MvPolynomial J ℤ := .X i
  let y : MvPolynomial J ℤ := .X j
  let u : MvPolynomial J ℤ := .X a
  let v : MvPolynomial J ℤ := .X b
  let P := y^4 + (-(u+v))*y^3 + (u*v-x^2)*y^2 + (x^2*(u+v))*y^1 - x^2*u*v
  have hep : (x+y) * differenceProduct [(i,j),(a,j),(j,b)] = P := by
    dsimp only [P, x, y, u, v, differenceProduct]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  have hA : j ∉ (-(u+v)).vars := absent_neg (absent_add (absent_X hja) (absent_X hjb))
  have hB : j ∉ (u*v-x^2).vars :=
    absent_sub (absent_mul (absent_X hja) (absent_X hjb)) (absent_pow (absent_X hij.symm) _)
  have hC : j ∉ (x^2*(u+v)).vars :=
    absent_mul (absent_pow (absent_X hij.symm) _) (absent_add (absent_X hja) (absent_X hjb))
  have hD : j ∉ (x^2*u*v).vars :=
    absent_mul (absent_mul (absent_pow (absent_X hij.symm) _) (absent_X hja)) (absent_X hjb)
  change slice j 3 ((x+y) * _) = -(u+v)
  rw [hep, show P = y^4 + (-(u+v))*y^3 + (u*v-x^2)*y^2 + (x^2*(u+v))*y^1 -
    x^2*u*v from rfl]
  simp only [y, map_add, map_sub, slice_power, slice_pow_of_var_absent _ _ hA,
    slice_pow_of_var_absent _ _ hB, slice_pow_of_var_absent _ _ hC, slice_degree_zero _ _ hD]
  norm_num

/-- A block of the long-cycle product transmits the linear boundary polynomial
to the next pair of variables with a sign change. -/
private theorem long_transfer_local (i j a b c d : J)
    (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hid : i ≠ d)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c) (hjd : j ≠ d) :
    slice i 4 (slice j 3
      ((MvPolynomial.X i + MvPolynomial.X j) *
        differenceProduct [(i,a),(i,c),(i,j),(i,b),(i,d),(a,j),(j,b)])) =
      -(MvPolynomial.X a + MvPolynomial.X b) := by
  let x : MvPolynomial J ℤ := .X i
  let y : MvPolynomial J ℤ := .X j
  let u : MvPolynomial J ℤ := .X a
  let v : MvPolynomial J ℤ := .X b
  let rem := [(i,a),(i,c),(i,b),(i,d)]
  have hep : (x+y) * differenceProduct [(i,a),(i,c),(i,j),(i,b),(i,d),(a,j),(j,b)] =
      ((x+y) * differenceProduct [(i,j),(a,j),(j,b)]) * differenceProduct rem := by
    dsimp only [x, y, rem, differenceProduct]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  have hrem : ∀ e ∈ rem, j ≠ e.1 ∧ j ≠ e.2 := by
    simp [rem, or_imp, forall_and, hij.symm, hja, hjc, hjb, hjd]
  change slice i 4 (slice j 3 ((x+y) * _)) = -(u+v)
  rw [hep, slice_product_of_disjoint _ _ _ _ hrem,
    show slice j 3 ((x+y) * differenceProduct [(i,j),(a,j),(j,b)]) = -(u+v) from
      slice_three_separator i j a b hij hja hjb]
  rw [mul_comm, mul_neg, map_neg, mul_add, map_add]
  dsimp only [u,v]
  rw [slice_mul_X_of_ne _ _ _ hia, slice_mul_X_of_ne _ _ _ hib]
  rw [show slice i 4 (differenceProduct rem) = 1 from
    slice_four_leading i a c b d hia hic hib hid]
  simp

private theorem long_tail_local (i j a b : J) (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) :
    slice b 2 (slice a 2 (slice i 4 (slice j 3
      ((MvPolynomial.X i ^ 2 * MvPolynomial.X b ^ 2) *
        (MvPolynomial.X i + MvPolynomial.X j) *
        differenceProduct [(i,a),(i,j),(i,b),(a,j),(a,b),(j,b)])))) = -1 := by
  let x : MvPolynomial J ℤ := .X i
  let y : MvPolynomial J ℤ := .X j
  let u : MvPolynomial J ℤ := .X a
  let v : MvPolynomial J ℤ := .X b
  let Q := x^2 * (x-u) * (x-v)
  let T := v^2 * (u-v)
  have hep : (x^2*v^2) * (x+y) * differenceProduct [(i,a),(i,j),(i,b),(a,j),(a,b),(j,b)] =
      ((x+y) * differenceProduct [(i,j),(a,j),(j,b)]) * (Q*T) := by
    dsimp only [x,y,u,v,Q,T,differenceProduct]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  have hQj : j ∉ Q.vars :=
    absent_mul (absent_mul (absent_pow (absent_X hij.symm) _)
      (absent_sub (absent_X hij.symm) (absent_X hja)))
        (absent_sub (absent_X hij.symm) (absent_X hjb))
  have hTj : j ∉ T.vars :=
    absent_mul (absent_pow (absent_X hjb) _) (absent_sub (absent_X hja) (absent_X hjb))
  have hQi : slice i 4 Q = 1 := by
    have hq : Q = x^4 - (u+v)*x^3 + (u*v)*x^2 := by
      dsimp only [Q]
      ring
    have huv₁ : i ∉ (u+v).vars := absent_add (absent_X hia) (absent_X hib)
    have huv₂ : i ∉ (u*v).vars := absent_mul (absent_X hia) (absent_X hib)
    rw [hq]
    simp only [x, map_add, map_sub, slice_power,
      slice_pow_of_var_absent _ _ huv₁, slice_pow_of_var_absent _ _ huv₂]
    norm_num
  have hTi : i ∉ T.vars :=
    absent_mul (absent_pow (absent_X hib) _) (absent_sub (absent_X hia) (absent_X hib))
  have hCi : i ∉ (-(u+v)*T).vars :=
    absent_mul (absent_neg (absent_add (absent_X hia) (absent_X hib))) hTi
  change slice b 2 (slice a 2 (slice i 4 (slice j 3 ((x^2*v^2) * (x+y) * _)))) = -1
  rw [hep, slice_mul_of_var_absent _ _ _ _ (absent_mul hQj hTj),
    show slice j 3 ((x+y) * differenceProduct [(i,j),(a,j),(j,b)]) = -(u+v) from
      slice_three_separator i j a b hij hja hjb,
    show -(u+v)*(Q*T) = Q*(-(u+v)*T) by ring,
    slice_mul_of_var_absent _ _ _ _ hCi, hQi, one_mul,
    show -(u+v)*T = -(v^2*u^2) + v^4 by dsimp only [T]; ring]
  have hU : a ∉ (v^2).vars := absent_pow (absent_X hab) _
  have hV : a ∉ (v^4).vars := absent_pow (absent_X hab) _
  simp only [map_add, map_neg, u,
    slice_pow_of_var_absent _ _ hU, slice_degree_zero _ _ hV]
  norm_num [v, slice_power]

private abbrev SparseTerm (J : Type*) := List J × ℤ

private noncomputable def sparseExponent (l : List J) : J →₀ ℕ :=
  l.foldr (fun i r => Finsupp.single i 1 + r) 0

private theorem sparseExponent_count (l : List J) (i : J) :
    sparseExponent l i = l.count i := by
  induction l with
  | nil => simp [sparseExponent]
  | cons j l ih =>
    change ((Finsupp.single j 1 + sparseExponent l : J →₀ ℕ) i) = _
    rw [Finsupp.add_apply, ih]
    by_cases h : j = i
    · subst j
      simp [Nat.add_comm]
    · have he : i ≠ j := fun e => h e.symm
      simp [List.count_cons_of_ne h, Finsupp.single_eq_of_ne he]

private theorem sparseExponent_filter (l : List J) (i : J) :
    sparseExponent (l.filter fun j => j != i) = (sparseExponent l).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp only [sparseExponent_count, Finsupp.erase_same]
    apply List.count_eq_zero_of_not_mem
    simp
  · rw [sparseExponent_count, Finsupp.erase_ne h, sparseExponent_count, List.count_filter]
    simpa using h

private noncomputable def sparseTermValue (term : SparseTerm J) : MvPolynomial J ℤ :=
  MvPolynomial.monomial (sparseExponent term.1) term.2

private noncomputable def sparseValue (p : List (SparseTerm J)) : MvPolynomial J ℤ :=
  (p.map sparseTermValue).sum

omit [DecidableEq J] in
private theorem sparseValue_append (p q : List (SparseTerm J)) :
    sparseValue (p ++ q) = sparseValue p + sparseValue q := by
  simp [sparseValue]

omit [DecidableEq J] in
private theorem sparseTermValue_prepend (v : J) (l : List J) (a : ℤ) :
    sparseTermValue (v :: l, a) = MvPolynomial.X v * sparseTermValue (l, a) := by
  change MvPolynomial.monomial (Finsupp.single v 1 + sparseExponent l) a = _
  rw [MvPolynomial.X, sparseTermValue, MvPolynomial.monomial_mul, one_mul]

private def sparseTimesPair (e : J × J) (p : List (SparseTerm J)) : List (SparseTerm J) :=
  p.flatMap fun (l,a) => [(e.1 :: l, a), (e.2 :: l, -a)]

omit [DecidableEq J] in
private theorem sparseTimesPair_sound (e : J × J) (p : List (SparseTerm J)) :
    sparseValue (sparseTimesPair e p) =
      (MvPolynomial.X e.1 - MvPolynomial.X e.2) * sparseValue p := by
  induction p with
  | nil => simp [sparseTimesPair, sparseValue]
  | cons t p ih =>
    obtain ⟨l,a⟩ := t
    have hn : sparseTermValue (l, -a) = -sparseTermValue (l,a) := by
      simp only [sparseTermValue, map_neg]
    change sparseValue ([(e.1 :: l,a), (e.2 :: l,-a)] ++ sparseTimesPair e p) = _
    rw [sparseValue_append, ih]
    simp only [sparseValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, sparseTermValue_prepend, hn]
    ring

private def sparseTimesPairs (l : List (J × J)) (p : List (SparseTerm J)) : List (SparseTerm J) :=
  l.foldr sparseTimesPair p

omit [DecidableEq J] in
private theorem sparseTimesPairs_sound (l : List (J × J)) (p : List (SparseTerm J)) :
    sparseValue (sparseTimesPairs l p) = differenceProduct l * sparseValue p := by
  induction l with
  | nil => simp [sparseTimesPairs, differenceProduct]
  | cons e l ih =>
    change sparseValue (sparseTimesPair e (sparseTimesPairs l p)) = _
    rw [sparseTimesPair_sound, ih]
    simp only [differenceProduct, List.map_cons, List.prod_cons, mul_assoc]

private def listMergeFuel {A : Type*} (le : A → A → Bool) :
    ℕ → List A → List A → List A
  | 0, l, r => l ++ r
  | _ + 1, [], r => r
  | _ + 1, l, [] => l
  | f + 1, a :: l, b :: r =>
    if le a b then a :: listMergeFuel le f l (b :: r)
    else b :: listMergeFuel le f (a :: l) r

private theorem listMergeFuel_perm {A : Type*} (le : A → A → Bool) (f : ℕ) (l r : List A) :
    (listMergeFuel le f l r).Perm (l ++ r) := by
  induction f generalizing l r with
  | zero => exact .refl _
  | succ f ih =>
    cases l with
    | nil => exact .refl _
    | cons a l =>
      cases r with
      | nil => simp [listMergeFuel]
      | cons b r =>
        simp only [listMergeFuel]
        split
        · exact (ih l (b :: r)).cons a
        · exact ((ih (a :: l) r).cons b).trans (List.perm_middle (a := b)).symm

private def listSortFuel {A : Type*} (le : A → A → Bool) : ℕ → List A → List A
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | f + 1, a :: b :: l =>
    let xs := a :: b :: l
    let k := xs.length / 2
    let p := listSortFuel le f (xs.take k)
    let q := listSortFuel le f (xs.drop k)
    listMergeFuel le (p.length + q.length) p q

private theorem listSortFuel_perm {A : Type*} (le : A → A → Bool) (f : ℕ) (l : List A) :
    (listSortFuel le f l).Perm l := by
  induction f generalizing l with
  | zero => exact .refl _
  | succ f ih =>
    rcases l with - | ⟨a, - | ⟨b, l⟩⟩
    · exact .refl _
    · exact .refl _
    · rw [listSortFuel]
      refine (listMergeFuel_perm ..).trans ((ih _).append (ih _) |>.trans ?_)
      rw [List.take_append_drop]

private def lexLE {A : Type*} [LinearOrder A] : List A → List A → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then lexLE xs ys else x < y

private def combineSparse : List (SparseTerm J) → List (SparseTerm J)
  | [] => []
  | (l,a) :: ts =>
    match combineSparse ts with
    | [] => [(l,a)]
    | (r,b) :: rs => if l = r then (r,a+b) :: rs else (l,a) :: (r,b) :: rs

private theorem combineSparse_sound (p : List (SparseTerm J)) :
    sparseValue (combineSparse p) = sparseValue p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨l,a⟩ := t
    rw [combineSparse]
    change sparseValue _ = sparseTermValue (l,a) + sparseValue p
    rw [← ih]
    split
    · rename_i h
      rw [h]
      simp [sparseValue]
    · rename_i r b rs h
      rw [h]
      by_cases he : l = r
      · subst r
        simp [sparseValue, sparseTermValue, add_assoc]
      · simp only [if_neg he]
        rfl

private def normalizeSparse {A : Type*} [LinearOrder A] (p : List (SparseTerm A)) :
    List (SparseTerm A) :=
  let terms := p.map fun (l,a) => (l.insertionSort (fun i j => i ≤ j), a)
  let ordered := listSortFuel (fun p q => lexLE p.1 q.1) terms.length terms
  (combineSparse ordered).filter (fun x => x.2 != 0)

private theorem normalizeSparse_sound {A : Type*} [LinearOrder A] (p : List (SparseTerm A)) :
    sparseValue (normalizeSparse p) = sparseValue p := by
  have hz (q : List (SparseTerm A)) : sparseValue (q.filter (fun x => x.2 != 0)) =
      sparseValue q := by
    induction q with
    | nil => rfl
    | cons t q ih =>
      rcases t with ⟨l,a⟩
      by_cases ha : a = 0 <;> simp [sparseValue, sparseTermValue, ha] at ih ⊢ <;> rw [ih]
  have hval (l : List A) (a : ℤ) :
      sparseTermValue (l.insertionSort (fun i j => i ≤ j), a) = sparseTermValue (l, a) := by
    apply congrArg (fun d => MvPolynomial.monomial d a)
    ext i
    rw [sparseExponent_count, sparseExponent_count]
    exact (List.perm_insertionSort (fun i j : A => i ≤ j) l).count_eq i
  unfold normalizeSparse
  rw [hz, combineSparse_sound]
  unfold sparseValue
  rw [((listSortFuel_perm _ _ _).map sparseTermValue).sum_eq]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact hval x.1 x.2

private def touchesIndex (i : J) (e : J × J) : Bool :=
  decide (i = e.1 ∨ i = e.2)

private theorem differenceProduct_split (i : J) (l : List (J × J)) :
    differenceProduct l =
      differenceProduct (l.filter (touchesIndex i)) *
        differenceProduct (l.filter (fun e => !touchesIndex i e)) := by
  induction l with
  | nil => simp [differenceProduct]
  | cons e l ih =>
    cases h : touchesIndex i e <;>
      simp only [List.filter_cons, h, Bool.not_false, Bool.not_true, if_true, if_false,
        Bool.false_eq_true, differenceProduct, List.map_cons, List.prod_cons] at ih ⊢
    · rw [ih]
      ring
    · rw [ih]
      ring

private def selectSparseTerm (i : J) (k : ℕ) (p q : SparseTerm J) : Option (SparseTerm J) :=
  if p.1.count i + q.1.count i = k then
    some (p.1.filter (· != i) ++ q.1.filter (· != i), p.2 * q.2)
  else none

private theorem sparseExponent_append (p q : List J) :
    sparseExponent (p ++ q) = sparseExponent p + sparseExponent q := by
  ext i
  simp [sparseExponent_count, List.count_append]

private theorem selectSparseTerm_sound (i : J) (k : ℕ) (p q : SparseTerm J) :
    sparseValue ((selectSparseTerm i k p q).toList) =
      slice i k (sparseTermValue p * sparseTermValue q) := by
  by_cases h : p.1.count i + q.1.count i = k
  · simp only [selectSparseTerm, h, if_pos, Option.toList_some, sparseValue, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, sparseTermValue, MvPolynomial.monomial_mul,
      slice_monomial, Finsupp.add_apply, sparseExponent_count]
    congr 1
    rw [sparseExponent_append, sparseExponent_filter, sparseExponent_filter]
    congr 1
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Finsupp.erase_ne hj]
  · simp [selectSparseTerm, h, sparseValue, sparseTermValue, MvPolynomial.monomial_mul,
      slice_monomial, Finsupp.add_apply, sparseExponent_count]

private def selectSparseProduct (i : J) (k : ℕ)
    (p q : List (SparseTerm J)) : List (SparseTerm J) :=
  p.flatMap fun m => q.filterMap (selectSparseTerm i k m)

private theorem selectSparseProduct_sound (i : J) (k : ℕ)
    (p q : List (SparseTerm J)) :
    sparseValue (selectSparseProduct i k p q) = slice i k (sparseValue p * sparseValue q) := by
  have singleTerm (m : SparseTerm J) :
      sparseValue (q.filterMap (selectSparseTerm i k m)) =
        slice i k (sparseTermValue m * sparseValue q) := by
    induction q with
    | nil => simp [sparseValue]
    | cons w q ih =>
      cases hw : selectSparseTerm i k m w with
      | none =>
        have hz := selectSparseTerm_sound i k m w
        rw [hw] at hz
        change 0 = _ at hz
        rw [List.filterMap_cons, hw]
        change sparseValue (q.filterMap (selectSparseTerm i k m)) =
          slice i k (sparseTermValue m * (sparseTermValue w + sparseValue q))
        rw [mul_add, map_add, ← hz, zero_add, ih]
      | some x =>
        have hz := selectSparseTerm_sound i k m w
        rw [hw] at hz
        change sparseTermValue x + 0 = _ at hz
        rw [add_zero] at hz
        rw [List.filterMap_cons, hw]
        change sparseTermValue x + sparseValue (q.filterMap (selectSparseTerm i k m)) =
          slice i k (sparseTermValue m * (sparseTermValue w + sparseValue q))
        rw [mul_add, map_add, ← hz, ih]
  induction p with
  | nil => simp [selectSparseProduct, sparseValue]
  | cons m p ih =>
    change sparseValue (q.filterMap (selectSparseTerm i k m) ++ selectSparseProduct i k p q) =
      slice i k ((sparseTermValue m + sparseValue p) * sparseValue q)
    rw [sparseValue_append, singleTerm, ih, add_mul, map_add]

private def sparseStep {A : Type*} [LinearOrder A] (i : A) (k : ℕ)
    (p : List (SparseTerm A)) (l : List (A × A)) :
    List (SparseTerm A) × List (A × A) :=
  (normalizeSparse (selectSparseProduct i k p (sparseTimesPairs (l.filter (touchesIndex i)) [([],1)])),
    l.filter (fun e => !touchesIndex i e))

private theorem sparseStep_sound {A : Type*} [LinearOrder A] (i : A) (k : ℕ)
    (p : List (SparseTerm A)) (l : List (A × A)) :
    sparseValue (sparseStep i k p l).1 * differenceProduct (sparseStep i k p l).2 =
      slice i k (sparseValue p * differenceProduct l) := by
  have hRest : ∀ e ∈ l.filter (fun e => !touchesIndex i e), i ≠ e.1 ∧ i ≠ e.2 := by
    intro e he
    simpa [touchesIndex, not_or] using (List.mem_filter.mp he).2
  have hone : sparseValue ([([],1)] : List (SparseTerm A)) = 1 := by
    simp [sparseValue, sparseTermValue, sparseExponent]
  simp only [sparseStep, normalizeSparse_sound, selectSparseProduct_sound, sparseTimesPairs_sound,
    hone, mul_one]
  conv_rhs => rw [differenceProduct_split i l]
  rw [← mul_assoc, slice_product_of_disjoint _ _ _ _ hRest]

private def sparseRun {A : Type*} [LinearOrder A] (ops : List (A × ℕ))
    (p : List (SparseTerm A)) (l : List (A × A)) :
    List (SparseTerm A) × List (A × A) :=
  ops.foldl (fun s op => sparseStep op.1 op.2 s.1 s.2) (p,l)

private theorem sparseRun_cons_of_step {A : Type*} [LinearOrder A] {i : A} {k : ℕ}
    (ops : List (A × ℕ)) {p q : List (SparseTerm A)} {l r : List (A × A)}
    (h : sparseStep i k p l = (q,r)) :
    sparseRun ((i,k) :: ops) p l = sparseRun ops q r := by
  unfold sparseRun
  rw [List.foldl_cons]
  change List.foldl _ (sparseStep i k p l) ops = _
  rw [h]

private noncomputable def sliceMany {A : Type*} [DecidableEq A]
    (ops : List (A × ℕ)) (p : MvPolynomial A ℤ) : MvPolynomial A ℤ :=
  ops.foldl (fun f op => slice op.1 op.2 f) p

private theorem sparseRun_sound {A : Type*} [LinearOrder A] (ops : List (A × ℕ))
    (p : List (SparseTerm A)) (l : List (A × A)) :
    sparseValue (sparseRun ops p l).1 * differenceProduct (sparseRun ops p l).2 =
      sliceMany ops (sparseValue p * differenceProduct l) := by
  induction ops generalizing p l with
  | nil => rfl
  | cons op ops ih =>
    change sparseValue (sparseRun ops (sparseStep op.1 op.2 p l).1
      (sparseStep op.1 op.2 p l).2).1 *
      differenceProduct (sparseRun ops (sparseStep op.1 op.2 p l).1 (sparseStep op.1 op.2 p l).2).2 =
      sliceMany ops (slice op.1 op.2 (sparseValue p * differenceProduct l))
    rw [ih, sparseStep_sound]

private noncomputable def sliceExponents (ops : List (J × ℕ)) : J →₀ ℕ :=
  (ops.map fun op => Finsupp.single op.1 op.2).sum

omit [DecidableEq J] in
private theorem sliceExponents_zero_of_absent (ops : List (J × ℕ)) (i : J)
    (h : i ∉ ops.map Prod.fst) : sliceExponents ops i = 0 := by
  induction ops with
  | nil => rfl
  | cons op tail ih =>
    have he : i ≠ op.1 := by
      intro he
      exact h (List.mem_cons.mpr (Or.inl he))
    have ht : i ∉ tail.map Prod.fst := fun ht => h (List.mem_cons_of_mem _ ht)
    change ((Finsupp.single op.1 op.2 + sliceExponents tail : J →₀ ℕ) i) = 0
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne he, ih ht, zero_add]

private theorem coeff_sliceMany (ops : List (J × ℕ)) (p : MvPolynomial J ℤ)
    (d : J →₀ ℕ) (hn : (ops.map Prod.fst).Nodup)
    (hd : ∀ op ∈ ops, d op.1 = 0) :
    (sliceMany ops p).coeff d = p.coeff (d + sliceExponents ops) := by
  induction ops generalizing p with
  | nil => simp [sliceMany, sliceExponents]
  | cons op tail ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hn
    change (sliceMany tail (slice op.1 op.2 p)).coeff d =
      p.coeff (d + (Finsupp.single op.1 op.2 + sliceExponents tail))
    rw [ih _ ht (fun q hq => hd q (List.mem_cons_of_mem _ hq)), coeff_slice]
    have hzero : (d + sliceExponents tail) op.1 = 0 := by
      rw [Finsupp.add_apply, hd op List.mem_cons_self,
        sliceExponents_zero_of_absent _ _ hi, zero_add]
    rw [if_pos hzero]
    congr 1
    abel

private def exponentOps {n : ℕ} (t : Fin n → ℕ) : List (Fin n × ℕ) :=
  (List.finRange n).map fun i => (i, t i)

private theorem exponentOps_indices {n : ℕ} (t : Fin n → ℕ) :
    (exponentOps t).map Prod.fst = List.finRange n := by
  simp [exponentOps, List.map_map, Function.comp_def]

private theorem exponentOps_sum {n : ℕ} (t : Fin n → ℕ) :
    sliceExponents (exponentOps t) = Finsupp.equivFunOnFinite.symm t := by
  ext i
  have sum {l : List (Fin n)} (hn : l.Nodup) :
      (sliceExponents (l.map fun j => (j,t j))) i = if i ∈ l then t i else 0 := by
    induction l with
    | nil => simp [sliceExponents]
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
      change ((Finsupp.single j (t j) + sliceExponents (l.map fun j => (j,t j)) :
        Fin n →₀ ℕ) i) = _
      rw [Finsupp.add_apply, ih hl]
      by_cases he : i = j
      · subst j
        simp [hj]
      · simp [Finsupp.single_eq_of_ne he, he]
  rw [show sliceExponents (exponentOps t) i = t i by
    simpa [exponentOps, List.mem_finRange] using sum (l := List.finRange n) (List.nodup_finRange n)]
  rfl

private theorem coefficient_from_sparse {n : ℕ} (l : List (Fin n × Fin n))
    (t : Fin n → ℕ) (z : ℤ) (ops : List (Fin n × ℕ))
    (hperm : ops.Perm (exponentOps t))
    (h : sparseRun ops [([],1)] l = ([([],z)], [])) :
    (differenceProduct l).coeff (Finsupp.equivFunOnFinite.symm t) = z := by
  have hx := sparseRun_sound ops [([],1)] l
  rw [h] at hx
  have hy : (MvPolynomial.C z : MvPolynomial (Fin n) ℤ) =
      sliceMany ops (differenceProduct l) := by
    simpa [sparseValue, sparseTermValue, sparseExponent, differenceProduct] using hx
  have hnd : (ops.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mpr (by
    rw [exponentOps_indices]
    exact List.nodup_finRange n)
  have he : sliceExponents ops = sliceExponents (exponentOps t) :=
    (hperm.map (fun (op : Fin n × ℕ) => Finsupp.single op.1 op.2)).sum_eq
  have hc := coeff_sliceMany ops (differenceProduct l) 0 hnd (by simp)
  rw [← hy, he, exponentOps_sum, zero_add, MvPolynomial.coeff_C] at hc
  exact (by simpa using hc.symm)

private theorem rename_differenceProduct {A B : Type*} (f : A → B) (l : List (A × A)) :
    MvPolynomial.rename f (differenceProduct l) =
      differenceProduct (l.map (fun e => (f e.1, f e.2))) := by
  induction l with
  | nil => simp [differenceProduct]
  | cons e l ih =>
    change MvPolynomial.rename f ((MvPolynomial.X e.1 - MvPolynomial.X e.2) *
      differenceProduct l) = _
    rw [map_mul, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, ih]
    rfl

private theorem slice_rename {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A ↪ B) (i : A) (k : ℕ) (p : MvPolynomial A ℤ) :
    slice (f i) k (MvPolynomial.rename f p) = MvPolynomial.rename f (slice i k p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.rename_monomial, slice_monomial, slice_monomial,
      Finsupp.mapDomain_apply f.injective]
    by_cases hk : m i = k
    · simp only [if_pos hk, MvPolynomial.rename_monomial]
      have heq : (Finsupp.mapDomain f m).erase (f i) = Finsupp.mapDomain f (m.erase i) := by
        ext j
        by_cases hj : j ∈ Set.range f
        · obtain ⟨j, rfl⟩ := hj
          by_cases he : j = i
          · subst j
            simp [Finsupp.mapDomain_apply f.injective]
          · have hf : f j ≠ f i := fun h => he (f.injective h)
            simp [Finsupp.erase_ne he, Finsupp.erase_ne hf, Finsupp.mapDomain_apply f.injective]
        · have hf : j ≠ f i := fun h => hj ⟨i,h.symm⟩
          simp [Finsupp.erase_ne hf, Finsupp.mapDomain_of_notMem_range _ _ hj]
      rw [heq]
    · simp [hk]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem sliceMany_rename {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A ↪ B) (ops : List (A × ℕ)) (p : MvPolynomial A ℤ) :
    sliceMany (ops.map (fun op => (f op.1, op.2))) (MvPolynomial.rename f p) =
      MvPolynomial.rename f (sliceMany ops p) := by
  induction ops generalizing p with
  | nil => rfl
  | cons op l ih =>
    change sliceMany (l.map (fun op => (f op.1, op.2))) (slice (f op.1) op.2
      (MvPolynomial.rename f p)) = MvPolynomial.rename f (sliceMany l (slice op.1 op.2 p))
    rw [slice_rename, ih]

private theorem differenceProduct_append {A : Type*} (p q : List (A × A)) :
    differenceProduct (p ++ q) = differenceProduct p * differenceProduct q := by
  simp [differenceProduct]

private theorem sliceMany_factors_of_disjoint (ops : List (J × ℕ))
    (p : MvPolynomial J ℤ) (l : List (J × J))
    (h : ∀ o ∈ ops, ∀ e ∈ l, o.1 ≠ e.1 ∧ o.1 ≠ e.2) :
    sliceMany ops (p * differenceProduct l) = sliceMany ops p * differenceProduct l := by
  induction ops generalizing p with
  | nil => rfl
  | cons op t ih =>
    change sliceMany t (slice op.1 op.2 (p * differenceProduct l)) =
      sliceMany t (slice op.1 op.2 p) * differenceProduct l
    rw [slice_product_of_disjoint _ _ _ _ (h op List.mem_cons_self)]
    exact ih _ (fun o ho => h o (List.mem_cons_of_mem _ ho))

private theorem sliceMany_append (s t : List (J × ℕ)) (p : MvPolynomial J ℤ) :
    sliceMany (s ++ t) p = sliceMany t (sliceMany s p) := by
  simp only [sliceMany, List.foldl_append]

-- Each finite certificate checks one sparse elimination step at a time.
private def smallFiveE1 : List (Fin 10 × Fin 10) :=
  [(0,2), (0,4), (0,3), (0,5), (0,6), (0,8), (0,9), (2,4), (2,6), (2,3), (2,5), (2,7), (2,8), (3,4), (3,5), (3,8), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (6,8), (6,7), (6,9), (7,8), (7,9), (8,9)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveP1 : List (SparseTerm (Fin 10)) :=
  [([0,2,3,6],-1),
  ([0,2,3,8],-1),
  ([0,2,3,9],-1),
  ([0,2,6,8],-1),
  ([0,2,6,9],-1),
  ([0,2,8,9],-1),
  ([0,3,6,8],-1),
  ([0,3,6,9],-1),
  ([0,3,8,9],-1),
  ([0,6,8,9],-1),
  ([2,3,6,8],-1),
  ([2,3,6,9],-1),
  ([2,3,8,9],-1),
  ([2,6,8,9],-1),
  ([3,6,8,9],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveStep1 :
    sparseStep (1 : Fin 10) 2 [([],1)] (orderedPairs (cyclePairs 5)) = (smallFiveP1, smallFiveE1) := by
  decide +kernel

private def smallFiveE0 : List (Fin 10 × Fin 10) :=
  [(2,4), (2,6), (2,3), (2,5), (2,7), (2,8), (3,4), (3,5), (3,8), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (6,8), (6,7), (6,9), (7,8), (7,9), (8,9)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveP0 : List (SparseTerm (Fin 10)) :=
  [([2,2,3,3,4,6,6,8,8],1),
  ([2,2,3,3,4,6,6,8,9],1),
  ([2,2,3,3,4,6,6,9,9],1),
  ([2,2,3,3,4,6,8,8,9],1),
  ([2,2,3,3,4,6,8,9,9],1),
  ([2,2,3,3,4,8,8,9,9],1),
  ([2,2,3,3,5,6,6,8,8],1),
  ([2,2,3,3,5,6,6,8,9],1),
  ([2,2,3,3,5,6,6,9,9],1),
  ([2,2,3,3,5,6,8,8,9],1),
  ([2,2,3,3,5,6,8,9,9],1),
  ([2,2,3,3,5,8,8,9,9],1),
  ([2,2,3,3,6,6,8,8,9],1),
  ([2,2,3,3,6,6,8,9,9],1),
  ([2,2,3,3,6,8,8,9,9],1),
  ([2,2,3,4,6,6,8,8,9],1),
  ([2,2,3,4,6,6,8,9,9],1),
  ([2,2,3,4,6,8,8,9,9],1),
  ([2,2,3,5,6,6,8,8,9],1),
  ([2,2,3,5,6,6,8,9,9],1),
  ([2,2,3,5,6,8,8,9,9],1),
  ([2,2,3,6,6,8,8,9,9],1),
  ([2,2,4,6,6,8,8,9,9],1),
  ([2,2,5,6,6,8,8,9,9],1),
  ([2,3,3,4,6,6,8,8,9],1),
  ([2,3,3,4,6,6,8,9,9],1),
  ([2,3,3,4,6,8,8,9,9],1),
  ([2,3,3,5,6,6,8,8,9],1),
  ([2,3,3,5,6,6,8,9,9],1),
  ([2,3,3,5,6,8,8,9,9],1),
  ([2,3,3,6,6,8,8,9,9],1),
  ([2,3,4,6,6,8,8,9,9],1),
  ([2,3,5,6,6,8,8,9,9],1),
  ([3,3,4,6,6,8,8,9,9],1),
  ([3,3,5,6,6,8,8,9,9],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveStep0 :
    sparseStep (0 : Fin 10) 2 smallFiveP1 smallFiveE1 = (smallFiveP0, smallFiveE0) := by
  decide +kernel

private def smallFiveE3 : List (Fin 10 × Fin 10) :=
  [(2,4), (2,6), (2,5), (2,7), (2,8), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (6,8), (6,7), (6,9), (7,8), (7,9), (8,9)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveP3 : List (SparseTerm (Fin 10)) :=
  [([2,2,2,4,4,5,6,6,8,8],1),
  ([2,2,2,4,4,5,6,6,8,9],1),
  ([2,2,2,4,4,5,6,6,9,9],1),
  ([2,2,2,4,4,5,6,8,8,9],1),
  ([2,2,2,4,4,5,6,8,9,9],1),
  ([2,2,2,4,4,5,8,8,9,9],1),
  ([2,2,2,4,4,6,6,8,8,8],1),
  ([2,2,2,4,4,6,8,8,8,9],1),
  ([2,2,2,4,4,8,8,8,9,9],1),
  ([2,2,2,4,5,5,6,6,8,8],1),
  ([2,2,2,4,5,5,6,6,8,9],1),
  ([2,2,2,4,5,5,6,6,9,9],1),
  ([2,2,2,4,5,5,6,8,8,9],1),
  ([2,2,2,4,5,5,6,8,9,9],1),
  ([2,2,2,4,5,5,8,8,9,9],1),
  ([2,2,2,4,5,6,6,8,8,8],2),
  ([2,2,2,4,5,6,6,8,8,9],1),
  ([2,2,2,4,5,6,6,8,9,9],1),
  ([2,2,2,4,5,6,8,8,8,9],2),
  ([2,2,2,4,5,6,8,8,9,9],1),
  ([2,2,2,4,5,8,8,8,9,9],2),
  ([2,2,2,5,5,6,6,8,8,8],1),
  ([2,2,2,5,5,6,8,8,8,9],1),
  ([2,2,2,5,5,8,8,8,9,9],1),
  ([2,2,2,6,6,8,8,8,9,9],-1),
  ([2,2,4,4,5,6,6,8,8,8],1),
  ([2,2,4,4,5,6,6,8,8,9],1),
  ([2,2,4,4,5,6,6,8,9,9],1),
  ([2,2,4,4,5,6,8,8,8,9],1),
  ([2,2,4,4,5,6,8,8,9,9],1),
  ([2,2,4,4,5,8,8,8,9,9],1),
  ([2,2,4,5,5,6,6,8,8,8],1),
  ([2,2,4,5,5,6,6,8,8,9],1),
  ([2,2,4,5,5,6,6,8,9,9],1),
  ([2,2,4,5,5,6,8,8,8,9],1),
  ([2,2,4,5,5,6,8,8,9,9],1),
  ([2,2,4,5,5,8,8,8,9,9],1),
  ([2,2,4,5,6,6,8,8,8,9],1),
  ([2,2,4,5,6,6,8,8,9,9],1),
  ([2,2,4,5,6,8,8,8,9,9],1),
  ([2,4,4,5,6,6,8,8,8,9],1),
  ([2,4,4,5,6,6,8,8,9,9],1),
  ([2,4,4,5,6,8,8,8,9,9],1),
  ([2,4,5,5,6,6,8,8,8,9],1),
  ([2,4,5,5,6,6,8,8,9,9],1),
  ([2,4,5,5,6,8,8,8,9,9],1),
  ([2,4,5,6,6,8,8,8,9,9],1),
  ([4,4,5,6,6,8,8,8,9,9],1),
  ([4,5,5,6,6,8,8,8,9,9],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveStep3 :
    sparseStep (3 : Fin 10) 3 smallFiveP0 smallFiveE0 = (smallFiveP3, smallFiveE3) := by
  decide +kernel

private def smallFiveE9 : List (Fin 10 × Fin 10) :=
  [(2,4), (2,6), (2,5), (2,7), (2,8), (4,6), (4,8), (4,5), (4,7), (5,6), (5,7), (6,8), (6,7), (7,8)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveP9 : List (SparseTerm (Fin 10)) :=
  [([2,2,2,4,4,4,5,6,6,6,7],-1),
  ([2,2,2,4,4,4,5,6,6,7,8],-1),
  ([2,2,2,4,4,4,5,6,7,8,8],-1),
  ([2,2,2,4,4,4,5,7,8,8,8],-1),
  ([2,2,2,4,4,4,7,8,8,8,8],-1),
  ([2,2,2,4,4,5,5,6,6,6,7],-1),
  ([2,2,2,4,4,5,5,6,6,7,8],-1),
  ([2,2,2,4,4,5,5,6,7,8,8],-1),
  ([2,2,2,4,4,5,5,7,8,8,8],-1),
  ([2,2,2,4,4,5,6,6,6,7,8],-1),
  ([2,2,2,4,4,5,6,6,7,8,8],-1),
  ([2,2,2,4,4,5,6,7,8,8,8],-1),
  ([2,2,2,4,4,5,7,8,8,8,8],-2),
  ([2,2,2,4,4,6,6,6,8,8,8],-1),
  ([2,2,2,4,5,5,7,8,8,8,8],-1),
  ([2,2,2,4,5,6,6,6,8,8,8],-1),
  ([2,2,2,4,6,6,6,7,8,8,8],1),
  ([2,2,2,4,6,6,6,8,8,8,8],1),
  ([2,2,2,4,6,6,7,8,8,8,8],1),
  ([2,2,2,5,5,6,6,6,8,8,8],-1),
  ([2,2,2,6,6,6,7,8,8,8,8],1),
  ([2,2,4,4,4,5,6,6,6,7,8],-1),
  ([2,2,4,4,4,5,6,6,7,8,8],-1),
  ([2,2,4,4,4,5,6,7,8,8,8],-1),
  ([2,2,4,4,4,5,7,8,8,8,8],-1),
  ([2,2,4,4,5,5,6,6,6,7,8],-1),
  ([2,2,4,4,5,5,6,6,7,8,8],-1),
  ([2,2,4,4,5,5,6,7,8,8,8],-1),
  ([2,2,4,4,5,5,7,8,8,8,8],-1),
  ([2,2,4,4,5,6,6,6,7,8,8],-1),
  ([2,2,4,4,5,6,6,7,8,8,8],-1),
  ([2,2,4,4,5,6,7,8,8,8,8],-1),
  ([2,2,4,5,6,6,6,8,8,8,8],1),
  ([2,4,4,4,5,6,6,6,7,8,8],-1),
  ([2,4,4,4,5,6,6,7,8,8,8],-1),
  ([2,4,4,4,5,6,7,8,8,8,8],-1),
  ([2,4,4,5,5,6,6,6,7,8,8],-1),
  ([2,4,4,5,5,6,6,7,8,8,8],-1),
  ([2,4,4,5,5,6,7,8,8,8,8],-1),
  ([2,4,4,5,6,6,6,7,8,8,8],-1),
  ([2,4,4,5,6,6,7,8,8,8,8],-1),
  ([2,4,5,5,6,6,6,8,8,8,8],1),
  ([2,4,5,6,6,6,7,8,8,8,8],-1),
  ([4,4,4,5,6,6,6,7,8,8,8],-1),
  ([4,4,4,5,6,6,6,8,8,8,8],-1),
  ([4,4,4,5,6,6,7,8,8,8,8],-1),
  ([4,4,5,5,6,6,6,7,8,8,8],-1),
  ([4,4,5,5,6,6,6,8,8,8,8],-1),
  ([4,4,5,5,6,6,7,8,8,8,8],-1),
  ([4,4,5,6,6,6,7,8,8,8,8],-1),
  ([4,5,5,6,6,6,7,8,8,8,8],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveStep9 :
    sparseStep (9 : Fin 10) 3 smallFiveP3 smallFiveE3 = (smallFiveP9, smallFiveE9) := by
  decide +kernel

private def smallFiveE8 : List (Fin 10 × Fin 10) :=
  [(2,4), (2,6), (2,5), (2,7), (4,6), (4,5), (4,7), (5,6), (5,7), (6,7)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveP8 : List (SparseTerm (Fin 10)) :=
  [([2,2,2,2,4,4,4,4,5,7],-1),
  ([2,2,2,2,4,4,4,4,6,7],1),
  ([2,2,2,2,4,4,4,4,7,7],1),
  ([2,2,2,2,4,4,4,5,5,7],-1),
  ([2,2,2,2,4,4,4,5,6,7],1),
  ([2,2,2,2,4,4,4,5,7,7],1),
  ([2,2,2,2,4,4,4,6,6,6],-1),
  ([2,2,2,2,4,4,4,6,7,7],1),
  ([2,2,2,2,4,4,5,5,6,7],1),
  ([2,2,2,2,4,4,5,6,6,6],-1),
  ([2,2,2,2,4,4,5,6,7,7],1),
  ([2,2,2,2,4,4,6,6,6,6],-2),
  ([2,2,2,2,4,4,6,6,6,7],-2),
  ([2,2,2,2,4,4,6,6,7,7],-1),
  ([2,2,2,2,4,5,5,6,6,6],-1),
  ([2,2,2,2,4,5,5,6,7,7],1),
  ([2,2,2,2,4,5,6,6,6,6],-1),
  ([2,2,2,2,4,5,6,6,6,7],-1),
  ([2,2,2,2,4,6,6,6,6,7],-1),
  ([2,2,2,2,4,6,6,6,7,7],-1),
  ([2,2,2,2,5,5,6,6,6,6],-1),
  ([2,2,2,2,5,5,6,6,6,7],-1),
  ([2,2,2,2,6,6,6,6,7,7],-1),
  ([2,2,2,4,4,4,4,6,7,7],1),
  ([2,2,2,4,4,4,5,6,7,7],2),
  ([2,2,2,4,4,4,6,6,6,6],-1),
  ([2,2,2,4,4,4,6,6,6,7],-1),
  ([2,2,2,4,4,5,5,6,7,7],1),
  ([2,2,2,4,4,5,6,6,6,6],-2),
  ([2,2,2,4,4,5,6,6,6,7],-2),
  ([2,2,2,4,4,6,6,6,6,7],-1),
  ([2,2,2,4,5,5,6,6,6,6],-1),
  ([2,2,2,4,5,5,6,6,6,7],-1),
  ([2,2,2,4,5,6,6,6,6,7],-2),
  ([2,2,2,5,5,6,6,6,6,7],-1),
  ([2,2,4,4,4,4,5,6,7,7],1),
  ([2,2,4,4,4,5,5,6,7,7],1),
  ([2,2,4,4,4,5,6,6,7,7],1),
  ([2,2,4,4,5,5,6,6,6,6],-1),
  ([2,2,4,4,5,5,6,6,6,7],-1),
  ([2,2,4,4,5,6,6,6,7,7],1),
  ([2,2,4,5,5,6,6,6,6,7],-1),
  ([2,2,4,5,6,6,6,6,7,7],1),
  ([2,4,4,4,4,5,6,6,6,6],1),
  ([2,4,4,4,4,5,6,6,6,7],1),
  ([2,4,4,4,4,5,6,6,7,7],1),
  ([2,4,4,4,5,5,6,6,6,6],1),
  ([2,4,4,4,5,5,6,6,6,7],1),
  ([2,4,4,4,5,5,6,6,7,7],1),
  ([2,4,4,4,5,6,6,6,6,7],1),
  ([2,4,4,4,5,6,6,6,7,7],1),
  ([2,4,4,5,5,6,6,6,6,7],1),
  ([2,4,4,5,5,6,6,6,7,7],1),
  ([2,4,4,5,6,6,6,6,7,7],1),
  ([2,4,5,5,6,6,6,6,7,7],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveStep8 :
    sparseStep (8 : Fin 10) 5 smallFiveP9 smallFiveE9 = (smallFiveP8, smallFiveE8) := by
  decide +kernel

private def smallFiveE6 : List (Fin 10 × Fin 10) :=
  [(2,4), (2,5), (2,7), (4,5), (4,7), (5,7)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveP6 : List (SparseTerm (Fin 10)) :=
  [([2,2,2,2,2,4,4,4,4],1),
  ([2,2,2,2,2,4,4,4,7],1),
  ([2,2,2,2,2,4,4,5,5],1),
  ([2,2,2,2,2,4,4,7,7],1),
  ([2,2,2,2,2,4,5,5,7],1),
  ([2,2,2,2,2,5,5,7,7],1),
  ([2,2,2,2,2,5,7,7,7],-1),
  ([2,2,2,2,4,4,4,5,5],-1),
  ([2,2,2,2,4,4,5,5,7],-1),
  ([2,2,2,2,4,5,5,7,7],-1),
  ([2,2,2,4,4,4,5,5,5],-1),
  ([2,2,2,4,4,5,5,5,7],-1),
  ([2,2,2,4,5,5,5,7,7],-1),
  ([2,2,2,4,5,5,7,7,7],1),
  ([2,2,4,4,4,4,4,5,5],1),
  ([2,2,4,4,4,4,5,5,5],1),
  ([2,2,4,4,4,4,5,5,7],1),
  ([2,2,4,4,4,5,5,5,7],1),
  ([2,2,4,4,4,5,5,7,7],1),
  ([2,2,4,4,5,5,5,7,7],1),
  ([2,2,4,4,5,5,7,7,7],1),
  ([2,2,4,5,5,5,7,7,7],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveStep6 :
    sparseStep (6 : Fin 10) 5 smallFiveP8 smallFiveE8 = (smallFiveP6, smallFiveE6) := by
  decide +kernel

private def smallFiveE4 : List (Fin 10 × Fin 10) :=
  [(2,5), (2,7), (5,7)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveP4 : List (SparseTerm (Fin 10)) :=
  [([2,2,2,2,2,2,5,5],1),
  ([2,2,2,2,2,5,5,5],2),
  ([2,2,2,2,2,7,7,7],1),
  ([2,2,2,2,5,5,5,5],1),
  ([2,2,2,5,5,7,7,7],-1),
  ([2,2,5,5,7,7,7,7],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveStep4 :
    sparseStep (4 : Fin 10) 4 smallFiveP6 smallFiveE6 = (smallFiveP4, smallFiveE4) := by
  decide +kernel

private def smallFiveE7 : List (Fin 10 × Fin 10) :=
  [(2,5)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveP7 : List (SparseTerm (Fin 10)) :=
  [([2,2,2,2,2,2,5],1),
  ([2,2,2,2,5,5,5],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveStep7 :
    sparseStep (7 : Fin 10) 3 smallFiveP4 smallFiveE4 = (smallFiveP7, smallFiveE7) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveP2 : List (SparseTerm (Fin 10)) :=
  [([5,5,5],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveStep2 :
    sparseStep (2 : Fin 10) 5 smallFiveP7 smallFiveE7 = (smallFiveP2, []) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveP5 : List (SparseTerm (Fin 10)) :=
  [([],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveStep5 :
    sparseStep (5 : Fin 10) 3 smallFiveP2 [] = (smallFiveP5, []) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveCoeff :
    (differenceProduct (orderedPairs (cyclePairs 5))).coeff (Finsupp.equivFunOnFinite.symm shortFive) = -1 := by
  apply coefficient_from_sparse (ops := ([(1,2), (0,2), (3,3), (9,3), (8,5), (6,5), (4,4), (7,3), (2,5), (5,3)] : List (Fin 10 × ℕ)))
  · decide +kernel
  change sparseRun ([(1,2), (0,2), (3,3), (9,3), (8,5), (6,5), (4,4), (7,3), (2,5), (5,3)] : List (Fin 10 × ℕ)) [([],1)] (orderedPairs (cyclePairs 5)) = ([([],-1)], [])
  rw [sparseRun_cons_of_step _ smallFiveStep1]
  rw [sparseRun_cons_of_step _ smallFiveStep0]
  rw [sparseRun_cons_of_step _ smallFiveStep3]
  rw [sparseRun_cons_of_step _ smallFiveStep9]
  rw [sparseRun_cons_of_step _ smallFiveStep8]
  rw [sparseRun_cons_of_step _ smallFiveStep6]
  rw [sparseRun_cons_of_step _ smallFiveStep4]
  rw [sparseRun_cons_of_step _ smallFiveStep7]
  rw [sparseRun_cons_of_step _ smallFiveStep2]
  rw [sparseRun_cons_of_step _ smallFiveStep5]
  rfl

private def smallFiveOppE0 : List (Fin 10 × Fin 10) :=
  [(1,2), (1,3), (1,6), (1,8), (1,9), (1,5), (1,7), (2,4), (2,6), (2,3), (2,5), (2,7), (2,8), (3,4), (3,5), (3,8), (3,7), (3,9), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (5,9), (6,8), (6,7), (6,9), (7,8), (7,9), (8,9)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveOppP0 : List (SparseTerm (Fin 10)) :=
  [([1,2,3,4,5],-1),
  ([1,2,3,4,6],-1),
  ([1,2,3,4,8],-1),
  ([1,2,3,4,9],-1),
  ([1,2,3,5,6],-1),
  ([1,2,3,5,8],-1),
  ([1,2,3,5,9],-1),
  ([1,2,3,6,8],-1),
  ([1,2,3,6,9],-1),
  ([1,2,3,8,9],-1),
  ([1,2,4,5,6],-1),
  ([1,2,4,5,8],-1),
  ([1,2,4,5,9],-1),
  ([1,2,4,6,8],-1),
  ([1,2,4,6,9],-1),
  ([1,2,4,8,9],-1),
  ([1,2,5,6,8],-1),
  ([1,2,5,6,9],-1),
  ([1,2,5,8,9],-1),
  ([1,2,6,8,9],-1),
  ([1,3,4,5,6],-1),
  ([1,3,4,5,8],-1),
  ([1,3,4,5,9],-1),
  ([1,3,4,6,8],-1),
  ([1,3,4,6,9],-1),
  ([1,3,4,8,9],-1),
  ([1,3,5,6,8],-1),
  ([1,3,5,6,9],-1),
  ([1,3,5,8,9],-1),
  ([1,3,6,8,9],-1),
  ([1,4,5,6,8],-1),
  ([1,4,5,6,9],-1),
  ([1,4,5,8,9],-1),
  ([1,4,6,8,9],-1),
  ([1,5,6,8,9],-1),
  ([2,3,4,5,6],-1),
  ([2,3,4,5,8],-1),
  ([2,3,4,5,9],-1),
  ([2,3,4,6,8],-1),
  ([2,3,4,6,9],-1),
  ([2,3,4,8,9],-1),
  ([2,3,5,6,8],-1),
  ([2,3,5,6,9],-1),
  ([2,3,5,8,9],-1),
  ([2,3,6,8,9],-1),
  ([2,4,5,6,8],-1),
  ([2,4,5,6,9],-1),
  ([2,4,5,8,9],-1),
  ([2,4,6,8,9],-1),
  ([2,5,6,8,9],-1),
  ([3,4,5,6,8],-1),
  ([3,4,5,6,9],-1),
  ([3,4,5,8,9],-1),
  ([3,4,6,8,9],-1),
  ([3,5,6,8,9],-1),
  ([4,5,6,8,9],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveOppStep0 :
    sparseStep (0 : Fin 10) 3 [([],1)] (orderedPairs (cyclePairs 5 ++ oppositeFive)) = (smallFiveOppP0, smallFiveOppE0) := by
  decide +kernel

private def smallFiveOppE3 : List (Fin 10 × Fin 10) :=
  [(1,2), (1,6), (1,8), (1,9), (1,5), (1,7), (2,4), (2,6), (2,5), (2,7), (2,8), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (5,9), (6,8), (6,7), (6,9), (7,8), (7,9), (8,9)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveOppP3 : List (SparseTerm (Fin 10)) :=
  [([1,1,2,2,4,4,5,5,6],-1),
  ([1,1,2,2,4,4,5,5,7],1),
  ([1,1,2,2,4,4,5,6,8],-1),
  ([1,1,2,2,4,4,5,6,9],-1),
  ([1,1,2,2,4,4,5,7,8],1),
  ([1,1,2,2,4,4,5,7,9],1),
  ([1,1,2,2,4,4,6,8,8],-1),
  ([1,1,2,2,4,4,6,8,9],-1),
  ([1,1,2,2,4,4,6,9,9],-1),
  ([1,1,2,2,4,4,7,8,8],1),
  ([1,1,2,2,4,4,7,8,9],1),
  ([1,1,2,2,4,4,7,9,9],1),
  ([1,1,2,2,4,5,5,6,8],-1),
  ([1,1,2,2,4,5,5,6,9],-1),
  ([1,1,2,2,4,5,5,7,8],1),
  ([1,1,2,2,4,5,5,7,9],1),
  ([1,1,2,2,4,5,6,8,8],-1),
  ([1,1,2,2,4,5,6,8,9],-2),
  ([1,1,2,2,4,5,6,9,9],-1),
  ([1,1,2,2,4,5,7,8,8],1),
  ([1,1,2,2,4,5,7,8,9],2),
  ([1,1,2,2,4,5,7,9,9],1),
  ([1,1,2,2,4,6,8,8,9],-1),
  ([1,1,2,2,4,6,8,9,9],-1),
  ([1,1,2,2,4,7,8,8,9],1),
  ([1,1,2,2,4,7,8,9,9],1),
  ([1,1,2,2,5,5,6,8,8],-1),
  ([1,1,2,2,5,5,6,8,9],-1),
  ([1,1,2,2,5,5,6,9,9],-1),
  ([1,1,2,2,5,5,7,8,8],1),
  ([1,1,2,2,5,5,7,8,9],1),
  ([1,1,2,2,5,5,7,9,9],1),
  ([1,1,2,2,5,6,8,8,9],-1),
  ([1,1,2,2,5,6,8,9,9],-1),
  ([1,1,2,2,5,7,8,8,9],1),
  ([1,1,2,2,5,7,8,9,9],1),
  ([1,1,2,2,6,8,8,9,9],-1),
  ([1,1,2,2,7,8,8,9,9],1),
  ([1,1,2,4,4,5,5,6,8],-1),
  ([1,1,2,4,4,5,5,6,9],-1),
  ([1,1,2,4,4,5,5,7,8],1),
  ([1,1,2,4,4,5,5,7,9],1),
  ([1,1,2,4,4,5,6,8,8],-1),
  ([1,1,2,4,4,5,6,8,9],-2),
  ([1,1,2,4,4,5,6,9,9],-1),
  ([1,1,2,4,4,5,7,8,8],1),
  ([1,1,2,4,4,5,7,8,9],2),
  ([1,1,2,4,4,5,7,9,9],1),
  ([1,1,2,4,4,6,8,8,9],-1),
  ([1,1,2,4,4,6,8,9,9],-1),
  ([1,1,2,4,4,7,8,8,9],1),
  ([1,1,2,4,4,7,8,9,9],1),
  ([1,1,2,4,5,5,6,8,8],-1),
  ([1,1,2,4,5,5,6,8,9],-2),
  ([1,1,2,4,5,5,6,9,9],-1),
  ([1,1,2,4,5,5,7,8,8],1),
  ([1,1,2,4,5,5,7,8,9],2),
  ([1,1,2,4,5,5,7,9,9],1),
  ([1,1,2,4,5,6,8,8,9],-2),
  ([1,1,2,4,5,6,8,9,9],-2),
  ([1,1,2,4,5,7,8,8,9],2),
  ([1,1,2,4,5,7,8,9,9],2),
  ([1,1,2,4,6,8,8,9,9],-1),
  ([1,1,2,4,7,8,8,9,9],1),
  ([1,1,2,5,5,6,8,8,9],-1),
  ([1,1,2,5,5,6,8,9,9],-1),
  ([1,1,2,5,5,7,8,8,9],1),
  ([1,1,2,5,5,7,8,9,9],1),
  ([1,1,2,5,6,8,8,9,9],-1),
  ([1,1,2,5,7,8,8,9,9],1),
  ([1,1,4,4,5,5,6,8,8],-1),
  ([1,1,4,4,5,5,6,8,9],-1),
  ([1,1,4,4,5,5,6,9,9],-1),
  ([1,1,4,4,5,5,7,8,8],1),
  ([1,1,4,4,5,5,7,8,9],1),
  ([1,1,4,4,5,5,7,9,9],1),
  ([1,1,4,4,5,6,8,8,9],-1),
  ([1,1,4,4,5,6,8,9,9],-1),
  ([1,1,4,4,5,7,8,8,9],1),
  ([1,1,4,4,5,7,8,9,9],1),
  ([1,1,4,4,6,8,8,9,9],-1),
  ([1,1,4,4,7,8,8,9,9],1),
  ([1,1,4,5,5,6,8,8,9],-1),
  ([1,1,4,5,5,6,8,9,9],-1),
  ([1,1,4,5,5,7,8,8,9],1),
  ([1,1,4,5,5,7,8,9,9],1),
  ([1,1,4,5,6,8,8,9,9],-1),
  ([1,1,4,5,7,8,8,9,9],1),
  ([1,1,5,5,6,8,8,9,9],-1),
  ([1,1,5,5,7,8,8,9,9],1),
  ([1,2,2,4,4,5,5,6,8],-1),
  ([1,2,2,4,4,5,5,6,9],-1),
  ([1,2,2,4,4,5,5,7,8],1),
  ([1,2,2,4,4,5,5,7,9],1),
  ([1,2,2,4,4,5,6,8,8],-1),
  ([1,2,2,4,4,5,6,8,9],-2),
  ([1,2,2,4,4,5,6,9,9],-1),
  ([1,2,2,4,4,5,7,8,8],1),
  ([1,2,2,4,4,5,7,8,9],2),
  ([1,2,2,4,4,5,7,9,9],1),
  ([1,2,2,4,4,6,8,8,9],-1),
  ([1,2,2,4,4,6,8,9,9],-1),
  ([1,2,2,4,4,7,8,8,9],1),
  ([1,2,2,4,4,7,8,9,9],1),
  ([1,2,2,4,5,5,6,8,8],-1),
  ([1,2,2,4,5,5,6,8,9],-2),
  ([1,2,2,4,5,5,6,9,9],-1),
  ([1,2,2,4,5,5,7,8,8],1),
  ([1,2,2,4,5,5,7,8,9],2),
  ([1,2,2,4,5,5,7,9,9],1),
  ([1,2,2,4,5,6,8,8,9],-2),
  ([1,2,2,4,5,6,8,9,9],-2),
  ([1,2,2,4,5,7,8,8,9],2),
  ([1,2,2,4,5,7,8,9,9],2),
  ([1,2,2,4,6,8,8,9,9],-1),
  ([1,2,2,4,7,8,8,9,9],1),
  ([1,2,2,5,5,6,8,8,9],-1),
  ([1,2,2,5,5,6,8,9,9],-1),
  ([1,2,2,5,5,7,8,8,9],1),
  ([1,2,2,5,5,7,8,9,9],1),
  ([1,2,2,5,6,8,8,9,9],-1),
  ([1,2,2,5,7,8,8,9,9],1),
  ([1,2,4,4,5,5,6,8,8],-1),
  ([1,2,4,4,5,5,6,8,9],-2),
  ([1,2,4,4,5,5,6,9,9],-1),
  ([1,2,4,4,5,5,7,8,8],1),
  ([1,2,4,4,5,5,7,8,9],2),
  ([1,2,4,4,5,5,7,9,9],1),
  ([1,2,4,4,5,6,8,8,9],-2),
  ([1,2,4,4,5,6,8,9,9],-2),
  ([1,2,4,4,5,7,8,8,9],2),
  ([1,2,4,4,5,7,8,9,9],2),
  ([1,2,4,4,6,8,8,9,9],-1),
  ([1,2,4,4,7,8,8,9,9],1),
  ([1,2,4,5,5,6,8,8,9],-2),
  ([1,2,4,5,5,6,8,9,9],-2),
  ([1,2,4,5,5,7,8,8,9],2),
  ([1,2,4,5,5,7,8,9,9],2),
  ([1,2,4,5,6,8,8,9,9],-2),
  ([1,2,4,5,7,8,8,9,9],2),
  ([1,2,5,5,6,8,8,9,9],-1),
  ([1,2,5,5,7,8,8,9,9],1),
  ([1,4,4,5,5,6,8,8,9],-1),
  ([1,4,4,5,5,6,8,9,9],-1),
  ([1,4,4,5,5,7,8,8,9],1),
  ([1,4,4,5,5,7,8,9,9],1),
  ([1,4,4,5,6,8,8,9,9],-1),
  ([1,4,4,5,7,8,8,9,9],1),
  ([1,4,5,5,6,8,8,9,9],-1),
  ([1,4,5,5,7,8,8,9,9],1),
  ([2,2,4,4,5,5,6,8,8],-1),
  ([2,2,4,4,5,5,6,8,9],-1),
  ([2,2,4,4,5,5,6,9,9],-1),
  ([2,2,4,4,5,5,7,8,8],1),
  ([2,2,4,4,5,5,7,8,9],1),
  ([2,2,4,4,5,5,7,9,9],1),
  ([2,2,4,4,5,6,8,8,9],-1),
  ([2,2,4,4,5,6,8,9,9],-1),
  ([2,2,4,4,5,7,8,8,9],1),
  ([2,2,4,4,5,7,8,9,9],1),
  ([2,2,4,4,6,8,8,9,9],-1),
  ([2,2,4,4,7,8,8,9,9],1),
  ([2,2,4,5,5,6,8,8,9],-1),
  ([2,2,4,5,5,6,8,9,9],-1),
  ([2,2,4,5,5,7,8,8,9],1),
  ([2,2,4,5,5,7,8,9,9],1),
  ([2,2,4,5,6,8,8,9,9],-1),
  ([2,2,4,5,7,8,8,9,9],1),
  ([2,2,5,5,6,8,8,9,9],-1),
  ([2,2,5,5,7,8,8,9,9],1),
  ([2,4,4,5,5,6,8,8,9],-1),
  ([2,4,4,5,5,6,8,9,9],-1),
  ([2,4,4,5,5,7,8,8,9],1),
  ([2,4,4,5,5,7,8,9,9],1),
  ([2,4,4,5,6,8,8,9,9],-1),
  ([2,4,4,5,7,8,8,9,9],1),
  ([2,4,5,5,6,8,8,9,9],-1),
  ([2,4,5,5,7,8,8,9,9],1),
  ([4,4,5,5,6,8,8,9,9],-1),
  ([4,4,5,5,7,8,8,9,9],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveOppStep3 :
    sparseStep (3 : Fin 10) 3 smallFiveOppP0 smallFiveOppE0 = (smallFiveOppP3, smallFiveOppE3) := by
  decide +kernel

private def smallFiveOppE9 : List (Fin 10 × Fin 10) :=
  [(1,2), (1,6), (1,8), (1,5), (1,7), (2,4), (2,6), (2,5), (2,7), (2,8), (4,6), (4,8), (4,5), (4,7), (5,6), (5,7), (6,8), (6,7), (7,8)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveOppP9 : List (SparseTerm (Fin 10)) :=
  [([1,1,1,2,2,4,4,4,5,5,5,6],1),
  ([1,1,1,2,2,4,4,4,5,5,5,7],-1),
  ([1,1,1,2,2,4,4,4,5,5,6,8],1),
  ([1,1,1,2,2,4,4,4,5,5,7,8],-1),
  ([1,1,1,2,2,4,4,4,5,6,8,8],1),
  ([1,1,1,2,2,4,4,4,5,7,8,8],-1),
  ([1,1,1,2,2,4,4,4,6,8,8,8],1),
  ([1,1,1,2,2,4,4,4,7,8,8,8],-1),
  ([1,1,1,2,2,4,4,5,5,5,6,8],1),
  ([1,1,1,2,2,4,4,5,5,5,7,8],-1),
  ([1,1,1,2,2,4,4,5,5,6,8,8],1),
  ([1,1,1,2,2,4,4,5,5,7,8,8],-1),
  ([1,1,1,2,2,4,4,5,6,8,8,8],1),
  ([1,1,1,2,2,4,4,5,7,8,8,8],-1),
  ([1,1,1,2,2,4,5,5,5,6,8,8],1),
  ([1,1,1,2,2,4,5,5,5,7,8,8],-1),
  ([1,1,1,2,2,4,5,5,6,8,8,8],1),
  ([1,1,1,2,2,4,5,5,7,8,8,8],-1),
  ([1,1,1,2,2,5,5,5,6,8,8,8],1),
  ([1,1,1,2,2,5,5,5,7,8,8,8],-1),
  ([1,1,1,2,4,4,4,5,5,5,6,6],-1),
  ([1,1,1,2,4,4,4,5,5,5,7,7],1),
  ([1,1,1,2,4,4,4,5,5,6,6,8],-1),
  ([1,1,1,2,4,4,4,5,5,7,7,8],1),
  ([1,1,1,2,4,4,4,5,6,6,8,8],-1),
  ([1,1,1,2,4,4,4,5,7,7,8,8],1),
  ([1,1,1,2,4,4,4,6,6,8,8,8],-1),
  ([1,1,1,2,4,4,4,7,7,8,8,8],1),
  ([1,1,1,2,4,4,5,5,5,6,6,8],-1),
  ([1,1,1,2,4,4,5,5,5,7,7,8],1),
  ([1,1,1,2,4,4,5,5,6,6,8,8],-1),
  ([1,1,1,2,4,4,5,5,7,7,8,8],1),
  ([1,1,1,2,4,4,5,6,6,8,8,8],-1),
  ([1,1,1,2,4,4,5,7,7,8,8,8],1),
  ([1,1,1,2,4,5,5,5,6,6,8,8],-1),
  ([1,1,1,2,4,5,5,5,7,7,8,8],1),
  ([1,1,1,2,4,5,5,6,6,8,8,8],-1),
  ([1,1,1,2,4,5,5,7,7,8,8,8],1),
  ([1,1,1,2,5,5,5,6,6,8,8,8],-1),
  ([1,1,1,2,5,5,5,7,7,8,8,8],1),
  ([1,1,1,4,4,4,5,5,5,6,6,7],1),
  ([1,1,1,4,4,4,5,5,5,6,7,7],-1),
  ([1,1,1,4,4,4,5,5,6,6,7,8],1),
  ([1,1,1,4,4,4,5,5,6,7,7,8],-1),
  ([1,1,1,4,4,4,5,6,6,7,8,8],1),
  ([1,1,1,4,4,4,5,6,7,7,8,8],-1),
  ([1,1,1,4,4,4,6,6,7,8,8,8],1),
  ([1,1,1,4,4,4,6,7,7,8,8,8],-1),
  ([1,1,1,4,4,5,5,5,6,6,7,8],1),
  ([1,1,1,4,4,5,5,5,6,7,7,8],-1),
  ([1,1,1,4,4,5,5,6,6,7,8,8],1),
  ([1,1,1,4,4,5,5,6,7,7,8,8],-1),
  ([1,1,1,4,4,5,6,6,7,8,8,8],1),
  ([1,1,1,4,4,5,6,7,7,8,8,8],-1),
  ([1,1,1,4,5,5,5,6,6,7,8,8],1),
  ([1,1,1,4,5,5,5,6,7,7,8,8],-1),
  ([1,1,1,4,5,5,6,6,7,8,8,8],1),
  ([1,1,1,4,5,5,6,7,7,8,8,8],-1),
  ([1,1,1,5,5,5,6,6,7,8,8,8],1),
  ([1,1,1,5,5,5,6,7,7,8,8,8],-1),
  ([1,1,2,2,4,4,4,5,5,5,6,8],1),
  ([1,1,2,2,4,4,4,5,5,5,7,8],-1),
  ([1,1,2,2,4,4,4,5,5,6,8,8],1),
  ([1,1,2,2,4,4,4,5,5,7,8,8],-1),
  ([1,1,2,2,4,4,4,5,6,8,8,8],1),
  ([1,1,2,2,4,4,4,5,7,8,8,8],-1),
  ([1,1,2,2,4,4,5,5,5,6,8,8],1),
  ([1,1,2,2,4,4,5,5,5,7,8,8],-1),
  ([1,1,2,2,4,4,5,5,6,8,8,8],1),
  ([1,1,2,2,4,4,5,5,7,8,8,8],-1),
  ([1,1,2,2,4,5,5,5,6,8,8,8],1),
  ([1,1,2,2,4,5,5,5,7,8,8,8],-1),
  ([1,1,2,4,4,4,5,5,5,6,6,8],-1),
  ([1,1,2,4,4,4,5,5,5,7,7,8],1),
  ([1,1,2,4,4,4,5,5,6,6,8,8],-1),
  ([1,1,2,4,4,4,5,5,7,7,8,8],1),
  ([1,1,2,4,4,4,5,6,6,8,8,8],-1),
  ([1,1,2,4,4,4,5,7,7,8,8,8],1),
  ([1,1,2,4,4,5,5,5,6,6,8,8],-1),
  ([1,1,2,4,4,5,5,5,7,7,8,8],1),
  ([1,1,2,4,4,5,5,6,6,8,8,8],-1),
  ([1,1,2,4,4,5,5,7,7,8,8,8],1),
  ([1,1,2,4,5,5,5,6,6,8,8,8],-1),
  ([1,1,2,4,5,5,5,7,7,8,8,8],1),
  ([1,1,4,4,4,5,5,5,6,6,7,8],1),
  ([1,1,4,4,4,5,5,5,6,7,7,8],-1),
  ([1,1,4,4,4,5,5,6,6,7,8,8],1),
  ([1,1,4,4,4,5,5,6,7,7,8,8],-1),
  ([1,1,4,4,4,5,6,6,7,8,8,8],1),
  ([1,1,4,4,4,5,6,7,7,8,8,8],-1),
  ([1,1,4,4,5,5,5,6,6,7,8,8],1),
  ([1,1,4,4,5,5,5,6,7,7,8,8],-1),
  ([1,1,4,4,5,5,6,6,7,8,8,8],1),
  ([1,1,4,4,5,5,6,7,7,8,8,8],-1),
  ([1,1,4,5,5,5,6,6,7,8,8,8],1),
  ([1,1,4,5,5,5,6,7,7,8,8,8],-1),
  ([1,2,2,4,4,4,5,5,5,6,8,8],1),
  ([1,2,2,4,4,4,5,5,5,7,8,8],-1),
  ([1,2,2,4,4,4,5,5,6,8,8,8],1),
  ([1,2,2,4,4,4,5,5,7,8,8,8],-1),
  ([1,2,2,4,4,5,5,5,6,8,8,8],1),
  ([1,2,2,4,4,5,5,5,7,8,8,8],-1),
  ([1,2,4,4,4,5,5,5,6,6,8,8],-1),
  ([1,2,4,4,4,5,5,5,7,7,8,8],1),
  ([1,2,4,4,4,5,5,6,6,8,8,8],-1),
  ([1,2,4,4,4,5,5,7,7,8,8,8],1),
  ([1,2,4,4,5,5,5,6,6,8,8,8],-1),
  ([1,2,4,4,5,5,5,7,7,8,8,8],1),
  ([1,4,4,4,5,5,5,6,6,7,8,8],1),
  ([1,4,4,4,5,5,5,6,7,7,8,8],-1),
  ([1,4,4,4,5,5,6,6,7,8,8,8],1),
  ([1,4,4,4,5,5,6,7,7,8,8,8],-1),
  ([1,4,4,5,5,5,6,6,7,8,8,8],1),
  ([1,4,4,5,5,5,6,7,7,8,8,8],-1),
  ([2,2,4,4,4,5,5,5,6,8,8,8],1),
  ([2,2,4,4,4,5,5,5,7,8,8,8],-1),
  ([2,4,4,4,5,5,5,6,6,8,8,8],-1),
  ([2,4,4,4,5,5,5,7,7,8,8,8],1),
  ([4,4,4,5,5,5,6,6,7,8,8,8],1),
  ([4,4,4,5,5,5,6,7,7,8,8,8],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveOppStep9 :
    sparseStep (9 : Fin 10) 3 smallFiveOppP3 smallFiveOppE3 = (smallFiveOppP9, smallFiveOppE9) := by
  decide +kernel

private def smallFiveOppE1 : List (Fin 10 × Fin 10) :=
  [(2,4), (2,6), (2,5), (2,7), (2,8), (4,6), (4,8), (4,5), (4,7), (5,6), (5,7), (6,8), (6,7), (7,8)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveOppP1 : List (SparseTerm (Fin 10)) :=
  [([2,2,2,4,4,4,5,5,5,5,6,6,7],1),
  ([2,2,2,4,4,4,5,5,5,5,6,7,7],-1),
  ([2,2,2,4,4,4,5,5,5,6,6,7,8],1),
  ([2,2,2,4,4,4,5,5,5,6,7,7,8],-1),
  ([2,2,2,4,4,4,5,5,6,6,7,8,8],1),
  ([2,2,2,4,4,4,5,5,6,7,7,8,8],-1),
  ([2,2,2,4,4,4,5,6,6,7,8,8,8],1),
  ([2,2,2,4,4,4,5,6,7,7,8,8,8],-1),
  ([2,2,2,4,4,4,6,6,7,8,8,8,8],1),
  ([2,2,2,4,4,4,6,7,7,8,8,8,8],-1),
  ([2,2,2,4,4,5,5,5,5,6,6,7,8],1),
  ([2,2,2,4,4,5,5,5,5,6,7,7,8],-1),
  ([2,2,2,4,4,5,5,5,6,6,7,8,8],1),
  ([2,2,2,4,4,5,5,5,6,7,7,8,8],-1),
  ([2,2,2,4,4,5,5,6,6,7,8,8,8],1),
  ([2,2,2,4,4,5,5,6,7,7,8,8,8],-1),
  ([2,2,2,4,4,5,6,6,7,8,8,8,8],1),
  ([2,2,2,4,4,5,6,7,7,8,8,8,8],-1),
  ([2,2,2,4,5,5,5,5,6,6,7,8,8],1),
  ([2,2,2,4,5,5,5,5,6,7,7,8,8],-1),
  ([2,2,2,4,5,5,5,5,6,8,8,8,8],-1),
  ([2,2,2,4,5,5,5,5,7,8,8,8,8],1),
  ([2,2,2,4,5,5,5,6,6,7,8,8,8],1),
  ([2,2,2,4,5,5,5,6,7,7,8,8,8],-1),
  ([2,2,2,4,5,5,6,6,7,8,8,8,8],1),
  ([2,2,2,4,5,5,6,7,7,8,8,8,8],-1),
  ([2,2,2,5,5,5,5,6,6,7,8,8,8],1),
  ([2,2,2,5,5,5,5,6,6,8,8,8,8],1),
  ([2,2,2,5,5,5,5,6,7,7,8,8,8],-1),
  ([2,2,2,5,5,5,5,7,7,8,8,8,8],-1),
  ([2,2,2,5,5,5,6,6,7,8,8,8,8],1),
  ([2,2,2,5,5,5,6,7,7,8,8,8,8],-1),
  ([2,2,4,4,4,5,5,5,5,6,6,6,7],-1),
  ([2,2,4,4,4,5,5,5,5,6,7,7,7],1),
  ([2,2,4,4,4,5,5,5,6,6,6,7,8],-1),
  ([2,2,4,4,4,5,5,5,6,7,7,7,8],1),
  ([2,2,4,4,4,5,5,6,6,6,7,8,8],-1),
  ([2,2,4,4,4,5,5,6,7,7,7,8,8],1),
  ([2,2,4,4,4,5,6,6,6,7,8,8,8],-1),
  ([2,2,4,4,4,5,6,7,7,7,8,8,8],1),
  ([2,2,4,4,4,6,6,6,7,8,8,8,8],-1),
  ([2,2,4,4,4,6,7,7,7,8,8,8,8],1),
  ([2,2,4,4,5,5,5,5,6,6,6,7,8],-1),
  ([2,2,4,4,5,5,5,5,6,7,7,7,8],1),
  ([2,2,4,4,5,5,5,5,6,8,8,8,8],1),
  ([2,2,4,4,5,5,5,5,7,8,8,8,8],-1),
  ([2,2,4,4,5,5,5,6,6,6,7,8,8],-1),
  ([2,2,4,4,5,5,5,6,7,7,7,8,8],1),
  ([2,2,4,4,5,5,6,6,6,7,8,8,8],-1),
  ([2,2,4,4,5,5,6,7,7,7,8,8,8],1),
  ([2,2,4,4,5,6,6,6,7,8,8,8,8],-1),
  ([2,2,4,4,5,6,7,7,7,8,8,8,8],1),
  ([2,2,4,5,5,5,5,6,6,6,7,8,8],-1),
  ([2,2,4,5,5,5,5,6,7,7,7,8,8],1),
  ([2,2,4,5,5,5,6,6,6,7,8,8,8],-1),
  ([2,2,4,5,5,5,6,7,7,7,8,8,8],1),
  ([2,2,4,5,5,6,6,6,7,8,8,8,8],-1),
  ([2,2,4,5,5,6,7,7,7,8,8,8,8],1),
  ([2,2,5,5,5,5,6,6,6,7,8,8,8],-1),
  ([2,2,5,5,5,5,6,6,6,8,8,8,8],-1),
  ([2,2,5,5,5,5,6,7,7,7,8,8,8],1),
  ([2,2,5,5,5,5,7,7,7,8,8,8,8],1),
  ([2,2,5,5,5,6,6,6,7,8,8,8,8],-1),
  ([2,2,5,5,5,6,7,7,7,8,8,8,8],1),
  ([2,4,4,4,5,5,5,5,6,6,6,7,7],1),
  ([2,4,4,4,5,5,5,5,6,6,7,7,7],-1),
  ([2,4,4,4,5,5,5,6,6,6,7,7,8],1),
  ([2,4,4,4,5,5,5,6,6,7,7,7,8],-1),
  ([2,4,4,4,5,5,6,6,6,7,7,8,8],1),
  ([2,4,4,4,5,5,6,6,7,7,7,8,8],-1),
  ([2,4,4,4,5,6,6,6,7,7,8,8,8],1),
  ([2,4,4,4,5,6,6,7,7,7,8,8,8],-1),
  ([2,4,4,4,6,6,6,7,7,8,8,8,8],1),
  ([2,4,4,4,6,6,7,7,7,8,8,8,8],-1),
  ([2,4,4,5,5,5,5,6,6,6,7,7,8],1),
  ([2,4,4,5,5,5,5,6,6,7,7,7,8],-1),
  ([2,4,4,5,5,5,5,6,6,8,8,8,8],-1),
  ([2,4,4,5,5,5,5,7,7,8,8,8,8],1),
  ([2,4,4,5,5,5,6,6,6,7,7,8,8],1),
  ([2,4,4,5,5,5,6,6,7,7,7,8,8],-1),
  ([2,4,4,5,5,6,6,6,7,7,8,8,8],1),
  ([2,4,4,5,5,6,6,7,7,7,8,8,8],-1),
  ([2,4,4,5,6,6,6,7,7,8,8,8,8],1),
  ([2,4,4,5,6,6,7,7,7,8,8,8,8],-1),
  ([2,4,5,5,5,5,6,6,6,7,7,8,8],1),
  ([2,4,5,5,5,5,6,6,6,8,8,8,8],1),
  ([2,4,5,5,5,5,6,6,7,7,7,8,8],-1),
  ([2,4,5,5,5,5,7,7,7,8,8,8,8],-1),
  ([2,4,5,5,5,6,6,6,7,7,8,8,8],1),
  ([2,4,5,5,5,6,6,7,7,7,8,8,8],-1),
  ([2,4,5,5,6,6,6,7,7,8,8,8,8],1),
  ([2,4,5,5,6,6,7,7,7,8,8,8,8],-1),
  ([2,5,5,5,5,6,6,6,7,7,8,8,8],1),
  ([2,5,5,5,5,6,6,7,7,7,8,8,8],-1),
  ([2,5,5,5,6,6,6,7,7,8,8,8,8],1),
  ([2,5,5,5,6,6,7,7,7,8,8,8,8],-1),
  ([4,4,5,5,5,5,6,6,7,8,8,8,8],1),
  ([4,4,5,5,5,5,6,7,7,8,8,8,8],-1),
  ([4,5,5,5,5,6,6,6,7,8,8,8,8],-1),
  ([4,5,5,5,5,6,7,7,7,8,8,8,8],1),
  ([5,5,5,5,6,6,6,7,7,8,8,8,8],1),
  ([5,5,5,5,6,6,7,7,7,8,8,8,8],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveOppStep1 :
    sparseStep (1 : Fin 10) 4 smallFiveOppP9 smallFiveOppE9 = (smallFiveOppP1, smallFiveOppE1) := by
  decide +kernel

private def smallFiveOppE5 : List (Fin 10 × Fin 10) :=
  [(2,4), (2,6), (2,7), (2,8), (4,6), (4,8), (4,7), (6,8), (6,7), (7,8)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveOppP5 : List (SparseTerm (Fin 10)) :=
  [([2,2,2,2,4,4,4,4,6,6,6,7,7],1),
  ([2,2,2,2,4,4,4,4,6,6,6,7,8],-1),
  ([2,2,2,2,4,4,4,4,6,6,7,7,7],-1),
  ([2,2,2,2,4,4,4,4,6,6,7,8,8],1),
  ([2,2,2,2,4,4,4,4,6,7,7,7,8],1),
  ([2,2,2,2,4,4,4,4,6,7,7,8,8],-1),
  ([2,2,2,2,4,4,6,6,7,8,8,8,8],-1),
  ([2,2,2,2,4,4,6,7,7,8,8,8,8],1),
  ([2,2,2,2,4,6,6,6,7,8,8,8,8],1),
  ([2,2,2,2,4,6,7,7,7,8,8,8,8],-1),
  ([2,2,2,2,6,6,6,7,7,8,8,8,8],-1),
  ([2,2,2,2,6,6,7,7,7,8,8,8,8],1),
  ([2,2,2,4,4,4,4,6,6,6,6,7,7],-1),
  ([2,2,2,4,4,4,4,6,6,6,6,7,8],1),
  ([2,2,2,4,4,4,4,6,6,7,7,7,7],1),
  ([2,2,2,4,4,4,4,6,6,7,8,8,8],-1),
  ([2,2,2,4,4,4,4,6,7,7,7,7,8],-1),
  ([2,2,2,4,4,4,4,6,7,7,8,8,8],1),
  ([2,2,2,4,4,4,6,6,7,8,8,8,8],1),
  ([2,2,2,4,4,4,6,7,7,8,8,8,8],-1),
  ([2,2,2,4,6,6,6,6,7,8,8,8,8],-1),
  ([2,2,2,4,6,7,7,7,7,8,8,8,8],1),
  ([2,2,2,6,6,6,6,7,7,8,8,8,8],1),
  ([2,2,2,6,6,7,7,7,7,8,8,8,8],-1),
  ([2,2,4,4,4,4,6,6,6,6,7,7,7],1),
  ([2,2,4,4,4,4,6,6,6,6,7,8,8],-1),
  ([2,2,4,4,4,4,6,6,6,7,7,7,7],-1),
  ([2,2,4,4,4,4,6,6,6,7,8,8,8],1),
  ([2,2,4,4,4,4,6,7,7,7,7,8,8],1),
  ([2,2,4,4,4,4,6,7,7,7,8,8,8],-1),
  ([2,2,4,4,4,6,6,6,7,8,8,8,8],-1),
  ([2,2,4,4,4,6,7,7,7,8,8,8,8],1),
  ([2,2,4,4,6,6,6,6,7,8,8,8,8],1),
  ([2,2,4,4,6,7,7,7,7,8,8,8,8],-1),
  ([2,2,6,6,6,6,7,7,7,8,8,8,8],-1),
  ([2,2,6,6,6,7,7,7,7,8,8,8,8],1),
  ([2,4,4,4,4,6,6,6,6,7,7,7,8],-1),
  ([2,4,4,4,4,6,6,6,6,7,7,8,8],1),
  ([2,4,4,4,4,6,6,6,7,7,7,7,8],1),
  ([2,4,4,4,4,6,6,6,7,7,8,8,8],-1),
  ([2,4,4,4,4,6,6,7,7,7,7,8,8],-1),
  ([2,4,4,4,4,6,6,7,7,7,8,8,8],1),
  ([2,4,4,4,6,6,6,7,7,8,8,8,8],1),
  ([2,4,4,4,6,6,7,7,7,8,8,8,8],-1),
  ([2,4,4,6,6,6,6,7,7,8,8,8,8],-1),
  ([2,4,4,6,6,7,7,7,7,8,8,8,8],1),
  ([2,4,6,6,6,6,7,7,7,8,8,8,8],1),
  ([2,4,6,6,6,7,7,7,7,8,8,8,8],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveOppStep5 :
    sparseStep (5 : Fin 10) 4 smallFiveOppP1 smallFiveOppE1 = (smallFiveOppP5, smallFiveOppE5) := by
  decide +kernel

private def smallFiveOppE7 : List (Fin 10 × Fin 10) :=
  [(2,4), (2,6), (2,8), (4,6), (4,8), (6,8)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveOppP7 : List (SparseTerm (Fin 10)) :=
  [([2,2,2,2,2,4,4,4,4,4,6,6,6,6],1),
  ([2,2,2,2,2,4,4,4,4,4,6,6,6,8],3),
  ([2,2,2,2,2,4,4,4,4,4,6,6,8,8],-3),
  ([2,2,2,2,2,4,4,4,4,4,6,8,8,8],-1),
  ([2,2,2,2,2,4,4,4,4,6,6,6,6,8],2),
  ([2,2,2,2,2,4,4,4,4,6,6,8,8,8],-2),
  ([2,2,2,2,2,4,4,4,6,6,8,8,8,8],2),
  ([2,2,2,2,2,4,4,4,6,8,8,8,8,8],1),
  ([2,2,2,2,2,4,4,6,6,8,8,8,8,8],3),
  ([2,2,2,2,2,4,6,6,6,6,8,8,8,8],-2),
  ([2,2,2,2,2,4,6,6,6,8,8,8,8,8],-3),
  ([2,2,2,2,2,6,6,6,6,8,8,8,8,8],-1),
  ([2,2,2,2,4,4,4,4,4,6,6,6,6,6],-1),
  ([2,2,2,2,4,4,4,4,4,6,8,8,8,8],1),
  ([2,2,2,2,4,4,4,4,6,6,6,6,6,8],-2),
  ([2,2,2,2,4,4,4,4,6,8,8,8,8,8],-1),
  ([2,2,2,2,4,6,6,6,6,6,8,8,8,8],2),
  ([2,2,2,2,6,6,6,6,6,8,8,8,8,8],1),
  ([2,2,2,4,4,4,4,4,6,6,6,6,6,8],-3),
  ([2,2,2,4,4,4,4,4,6,6,8,8,8,8],3),
  ([2,2,2,4,4,4,4,6,6,8,8,8,8,8],-3),
  ([2,2,2,4,6,6,6,6,6,8,8,8,8,8],3),
  ([2,2,4,4,4,4,4,6,6,6,6,6,8,8],3),
  ([2,2,4,4,4,4,4,6,6,6,8,8,8,8],-3),
  ([2,2,4,4,4,4,6,6,6,6,6,8,8,8],2),
  ([2,2,4,4,4,4,6,6,6,8,8,8,8,8],3),
  ([2,2,4,4,4,6,6,6,6,6,8,8,8,8],-2),
  ([2,2,4,4,6,6,6,6,6,8,8,8,8,8],-3),
  ([2,4,4,4,4,4,6,6,6,6,6,8,8,8],1),
  ([2,4,4,4,4,4,6,6,6,6,8,8,8,8],-1),
  ([2,4,4,4,4,6,6,6,6,8,8,8,8,8],1),
  ([2,4,4,4,6,6,6,6,6,8,8,8,8,8],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveOppStep7 :
    sparseStep (7 : Fin 10) 3 smallFiveOppP5 smallFiveOppE5 = (smallFiveOppP7, smallFiveOppE7) := by
  decide +kernel

private def smallFiveOppE2 : List (Fin 10 × Fin 10) :=
  [(4,6), (4,8), (6,8)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveOppP2 : List (SparseTerm (Fin 10)) :=
  [([4,4,4,4,4,4,6,6,6,6,6,6],-1),
  ([4,4,4,4,4,4,6,6,6,6,6,8],1),
  ([4,4,4,4,4,4,6,6,6,6,8,8],-3),
  ([4,4,4,4,4,4,6,6,6,8,8,8],3),
  ([4,4,4,4,4,4,6,6,8,8,8,8],-1),
  ([4,4,4,4,4,4,6,8,8,8,8,8],1),
  ([4,4,4,4,4,6,6,6,6,6,8,8],2),
  ([4,4,4,4,4,6,6,6,8,8,8,8],-4),
  ([4,4,4,4,4,6,8,8,8,8,8,8],-1),
  ([4,4,4,4,6,6,6,6,6,6,8,8],-2),
  ([4,4,4,4,6,6,6,6,6,8,8,8],2),
  ([4,4,4,4,6,6,6,8,8,8,8,8],4),
  ([4,4,4,4,6,6,8,8,8,8,8,8],1),
  ([4,4,4,6,6,6,6,6,8,8,8,8],-2),
  ([4,4,4,6,6,6,8,8,8,8,8,8],-3),
  ([4,4,6,6,6,6,6,6,8,8,8,8],2),
  ([4,4,6,6,6,6,6,8,8,8,8,8],-2),
  ([4,4,6,6,6,6,8,8,8,8,8,8],3),
  ([4,6,6,6,6,6,8,8,8,8,8,8],-1),
  ([6,6,6,6,6,6,8,8,8,8,8,8],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveOppStep2 :
    sparseStep (2 : Fin 10) 5 smallFiveOppP7 smallFiveOppE7 = (smallFiveOppP2, smallFiveOppE2) := by
  decide +kernel

private def smallFiveOppE4 : List (Fin 10 × Fin 10) :=
  [(6,8)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveOppP4 : List (SparseTerm (Fin 10)) :=
  [([6,6,6,6,6,6,6,8,8],2),
  ([6,6,6,6,6,6,8,8,8],2),
  ([6,6,6,6,6,8,8,8,8],-4),
  ([6,6,6,6,8,8,8,8,8],-8),
  ([6,6,6,8,8,8,8,8,8],-8),
  ([6,6,8,8,8,8,8,8,8],-2)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveOppStep4 :
    sparseStep (4 : Fin 10) 5 smallFiveOppP2 smallFiveOppE2 = (smallFiveOppP4, smallFiveOppE4) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveOppP6 : List (SparseTerm (Fin 10)) :=
  [([8,8,8,8,8],-4)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveOppStep6 :
    sparseStep (6 : Fin 10) 5 smallFiveOppP4 smallFiveOppE4 = (smallFiveOppP6, []) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallFiveOppP8 : List (SparseTerm (Fin 10)) :=
  [([],-4)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveOppStep8 :
    sparseStep (8 : Fin 10) 5 smallFiveOppP6 [] = (smallFiveOppP8, []) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallFiveOppCoeff :
    (differenceProduct (orderedPairs (cyclePairs 5 ++ oppositeFive))).coeff (Finsupp.equivFunOnFinite.symm shortFiveOpp) = -4 := by
  apply coefficient_from_sparse (ops := ([(0,3), (3,3), (9,3), (1,4), (5,4), (7,3), (2,5), (4,5), (6,5), (8,5)] : List (Fin 10 × ℕ)))
  · decide +kernel
  change sparseRun ([(0,3), (3,3), (9,3), (1,4), (5,4), (7,3), (2,5), (4,5), (6,5), (8,5)] : List (Fin 10 × ℕ)) [([],1)] (orderedPairs (cyclePairs 5 ++ oppositeFive)) = ([([],-4)], [])
  rw [sparseRun_cons_of_step _ smallFiveOppStep0]
  rw [sparseRun_cons_of_step _ smallFiveOppStep3]
  rw [sparseRun_cons_of_step _ smallFiveOppStep9]
  rw [sparseRun_cons_of_step _ smallFiveOppStep1]
  rw [sparseRun_cons_of_step _ smallFiveOppStep5]
  rw [sparseRun_cons_of_step _ smallFiveOppStep7]
  rw [sparseRun_cons_of_step _ smallFiveOppStep2]
  rw [sparseRun_cons_of_step _ smallFiveOppStep4]
  rw [sparseRun_cons_of_step _ smallFiveOppStep6]
  rw [sparseRun_cons_of_step _ smallFiveOppStep8]
  rfl

private def smallSixE1 : List (Fin 12 × Fin 12) :=
  [(0,2), (0,4), (0,3), (0,5), (0,8), (0,10), (0,11), (2,4), (2,6), (2,3), (2,5), (2,7), (2,10), (3,4), (3,5), (3,10), (3,9), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (5,11), (6,8), (6,10), (6,7), (6,9), (6,11), (7,8), (7,9), (8,10), (8,9), (8,11), (9,10), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP1 : List (SparseTerm (Fin 12)) :=
  [([0,2,3,7,8],1),
  ([0,2,3,7,10],1),
  ([0,2,3,7,11],1),
  ([0,2,3,8,10],1),
  ([0,2,3,8,11],1),
  ([0,2,3,10,11],1),
  ([0,2,7,8,10],1),
  ([0,2,7,8,11],1),
  ([0,2,7,10,11],1),
  ([0,2,8,10,11],1),
  ([0,3,7,8,10],1),
  ([0,3,7,8,11],1),
  ([0,3,7,10,11],1),
  ([0,3,8,10,11],1),
  ([0,7,8,10,11],1),
  ([2,3,7,8,10],1),
  ([2,3,7,8,11],1),
  ([2,3,7,10,11],1),
  ([2,3,8,10,11],1),
  ([2,7,8,10,11],1),
  ([3,7,8,10,11],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep1 :
    sparseStep (1 : Fin 12) 2 [([],1)] (orderedPairs (cyclePairs 6 ++ oppositeSix)) = (smallSixP1, smallSixE1) := by
  decide +kernel

private def smallSixE0 : List (Fin 12 × Fin 12) :=
  [(2,4), (2,6), (2,3), (2,5), (2,7), (2,10), (3,4), (3,5), (3,10), (3,9), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (5,11), (6,8), (6,10), (6,7), (6,9), (6,11), (7,8), (7,9), (8,10), (8,9), (8,11), (9,10), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP0 : List (SparseTerm (Fin 12)) :=
  [([2,2,3,3,4,5,7,8,8],-1),
  ([2,2,3,3,4,5,7,8,10],-1),
  ([2,2,3,3,4,5,7,8,11],-1),
  ([2,2,3,3,4,5,7,10,10],-1),
  ([2,2,3,3,4,5,7,10,11],-1),
  ([2,2,3,3,4,5,7,11,11],-1),
  ([2,2,3,3,4,5,8,8,10],-1),
  ([2,2,3,3,4,5,8,8,11],-1),
  ([2,2,3,3,4,5,8,10,10],-1),
  ([2,2,3,3,4,5,8,10,11],-2),
  ([2,2,3,3,4,5,8,11,11],-1),
  ([2,2,3,3,4,5,10,10,11],-1),
  ([2,2,3,3,4,5,10,11,11],-1),
  ([2,2,3,3,4,8,8,10,10],-1),
  ([2,2,3,3,4,8,8,10,11],-1),
  ([2,2,3,3,4,8,8,11,11],-1),
  ([2,2,3,3,4,8,10,10,11],-1),
  ([2,2,3,3,4,8,10,11,11],-1),
  ([2,2,3,3,4,10,10,11,11],-1),
  ([2,2,3,3,5,8,8,10,10],-1),
  ([2,2,3,3,5,8,8,10,11],-1),
  ([2,2,3,3,5,8,8,11,11],-1),
  ([2,2,3,3,5,8,10,10,11],-1),
  ([2,2,3,3,5,8,10,11,11],-1),
  ([2,2,3,3,5,10,10,11,11],-1),
  ([2,2,3,3,7,8,8,10,10],1),
  ([2,2,3,3,7,8,8,10,11],1),
  ([2,2,3,3,7,8,8,11,11],1),
  ([2,2,3,3,7,8,10,10,11],1),
  ([2,2,3,3,7,8,10,11,11],1),
  ([2,2,3,3,7,10,10,11,11],1),
  ([2,2,3,4,5,7,8,8,10],-1),
  ([2,2,3,4,5,7,8,8,11],-1),
  ([2,2,3,4,5,7,8,10,10],-1),
  ([2,2,3,4,5,7,8,10,11],-2),
  ([2,2,3,4,5,7,8,11,11],-1),
  ([2,2,3,4,5,7,10,10,11],-1),
  ([2,2,3,4,5,7,10,11,11],-1),
  ([2,2,3,4,5,8,8,10,10],-1),
  ([2,2,3,4,5,8,8,10,11],-2),
  ([2,2,3,4,5,8,8,11,11],-1),
  ([2,2,3,4,5,8,10,10,11],-2),
  ([2,2,3,4,5,8,10,11,11],-2),
  ([2,2,3,4,5,10,10,11,11],-1),
  ([2,2,3,4,8,8,10,10,11],-1),
  ([2,2,3,4,8,8,10,11,11],-1),
  ([2,2,3,4,8,10,10,11,11],-1),
  ([2,2,3,5,8,8,10,10,11],-1),
  ([2,2,3,5,8,8,10,11,11],-1),
  ([2,2,3,5,8,10,10,11,11],-1),
  ([2,2,3,7,8,8,10,10,11],1),
  ([2,2,3,7,8,8,10,11,11],1),
  ([2,2,3,7,8,10,10,11,11],1),
  ([2,2,4,5,7,8,8,10,10],-1),
  ([2,2,4,5,7,8,8,10,11],-1),
  ([2,2,4,5,7,8,8,11,11],-1),
  ([2,2,4,5,7,8,10,10,11],-1),
  ([2,2,4,5,7,8,10,11,11],-1),
  ([2,2,4,5,7,10,10,11,11],-1),
  ([2,2,4,5,8,8,10,10,11],-1),
  ([2,2,4,5,8,8,10,11,11],-1),
  ([2,2,4,5,8,10,10,11,11],-1),
  ([2,2,4,8,8,10,10,11,11],-1),
  ([2,2,5,8,8,10,10,11,11],-1),
  ([2,2,7,8,8,10,10,11,11],1),
  ([2,3,3,4,5,7,8,8,10],-1),
  ([2,3,3,4,5,7,8,8,11],-1),
  ([2,3,3,4,5,7,8,10,10],-1),
  ([2,3,3,4,5,7,8,10,11],-2),
  ([2,3,3,4,5,7,8,11,11],-1),
  ([2,3,3,4,5,7,10,10,11],-1),
  ([2,3,3,4,5,7,10,11,11],-1),
  ([2,3,3,4,5,8,8,10,10],-1),
  ([2,3,3,4,5,8,8,10,11],-2),
  ([2,3,3,4,5,8,8,11,11],-1),
  ([2,3,3,4,5,8,10,10,11],-2),
  ([2,3,3,4,5,8,10,11,11],-2),
  ([2,3,3,4,5,10,10,11,11],-1),
  ([2,3,3,4,8,8,10,10,11],-1),
  ([2,3,3,4,8,8,10,11,11],-1),
  ([2,3,3,4,8,10,10,11,11],-1),
  ([2,3,3,5,8,8,10,10,11],-1),
  ([2,3,3,5,8,8,10,11,11],-1),
  ([2,3,3,5,8,10,10,11,11],-1),
  ([2,3,3,7,8,8,10,10,11],1),
  ([2,3,3,7,8,8,10,11,11],1),
  ([2,3,3,7,8,10,10,11,11],1),
  ([2,3,4,5,7,8,8,10,10],-1),
  ([2,3,4,5,7,8,8,10,11],-2),
  ([2,3,4,5,7,8,8,11,11],-1),
  ([2,3,4,5,7,8,10,10,11],-2),
  ([2,3,4,5,7,8,10,11,11],-2),
  ([2,3,4,5,7,10,10,11,11],-1),
  ([2,3,4,5,8,8,10,10,11],-2),
  ([2,3,4,5,8,8,10,11,11],-2),
  ([2,3,4,5,8,10,10,11,11],-2),
  ([2,3,4,8,8,10,10,11,11],-1),
  ([2,3,5,8,8,10,10,11,11],-1),
  ([2,3,7,8,8,10,10,11,11],1),
  ([2,4,5,7,8,8,10,10,11],-1),
  ([2,4,5,7,8,8,10,11,11],-1),
  ([2,4,5,7,8,10,10,11,11],-1),
  ([2,4,5,8,8,10,10,11,11],-1),
  ([3,3,4,5,7,8,8,10,10],-1),
  ([3,3,4,5,7,8,8,10,11],-1),
  ([3,3,4,5,7,8,8,11,11],-1),
  ([3,3,4,5,7,8,10,10,11],-1),
  ([3,3,4,5,7,8,10,11,11],-1),
  ([3,3,4,5,7,10,10,11,11],-1),
  ([3,3,4,5,8,8,10,10,11],-1),
  ([3,3,4,5,8,8,10,11,11],-1),
  ([3,3,4,5,8,10,10,11,11],-1),
  ([3,3,4,8,8,10,10,11,11],-1),
  ([3,3,5,8,8,10,10,11,11],-1),
  ([3,3,7,8,8,10,10,11,11],1),
  ([3,4,5,7,8,8,10,10,11],-1),
  ([3,4,5,7,8,8,10,11,11],-1),
  ([3,4,5,7,8,10,10,11,11],-1),
  ([3,4,5,8,8,10,10,11,11],-1),
  ([4,5,7,8,8,10,10,11,11],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep0 :
    sparseStep (0 : Fin 12) 3 smallSixP1 smallSixE1 = (smallSixP0, smallSixE0) := by
  decide +kernel

private def smallSixE3 : List (Fin 12 × Fin 12) :=
  [(2,4), (2,6), (2,5), (2,7), (2,10), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (5,11), (6,8), (6,10), (6,7), (6,9), (6,11), (7,8), (7,9), (8,10), (8,9), (8,11), (9,10), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP3 : List (SparseTerm (Fin 12)) :=
  [([2,2,2,4,4,5,5,7,8,8,9],1),
  ([2,2,2,4,4,5,5,7,8,8,11],-1),
  ([2,2,2,4,4,5,5,7,8,9,10],1),
  ([2,2,2,4,4,5,5,7,8,9,11],1),
  ([2,2,2,4,4,5,5,7,8,10,11],-1),
  ([2,2,2,4,4,5,5,7,8,11,11],-1),
  ([2,2,2,4,4,5,5,7,9,10,10],1),
  ([2,2,2,4,4,5,5,7,9,10,11],1),
  ([2,2,2,4,4,5,5,7,9,11,11],1),
  ([2,2,2,4,4,5,5,7,10,10,10],1),
  ([2,2,2,4,4,5,5,8,8,9,10],1),
  ([2,2,2,4,4,5,5,8,8,9,11],1),
  ([2,2,2,4,4,5,5,8,8,10,11],-1),
  ([2,2,2,4,4,5,5,8,8,11,11],-1),
  ([2,2,2,4,4,5,5,8,9,10,10],1),
  ([2,2,2,4,4,5,5,8,9,10,11],2),
  ([2,2,2,4,4,5,5,8,9,11,11],1),
  ([2,2,2,4,4,5,5,8,10,10,10],1),
  ([2,2,2,4,4,5,5,8,10,11,11],-1),
  ([2,2,2,4,4,5,5,9,10,10,11],1),
  ([2,2,2,4,4,5,5,9,10,11,11],1),
  ([2,2,2,4,4,5,5,10,10,10,11],1),
  ([2,2,2,4,4,5,7,8,8,9,11],-1),
  ([2,2,2,4,4,5,7,8,8,11,11],1),
  ([2,2,2,4,4,5,7,8,9,10,11],-1),
  ([2,2,2,4,4,5,7,8,9,11,11],-1),
  ([2,2,2,4,4,5,7,8,10,10,10],-1),
  ([2,2,2,4,4,5,7,8,10,10,11],-1),
  ([2,2,2,4,4,5,7,9,10,10,10],1),
  ([2,2,2,4,4,5,7,10,10,10,11],-1),
  ([2,2,2,4,4,5,8,8,9,10,10],1),
  ([2,2,2,4,4,5,8,8,10,10,11],-1),
  ([2,2,2,4,4,5,8,9,10,10,10],1),
  ([2,2,2,4,4,5,8,9,10,10,11],1),
  ([2,2,2,4,4,5,8,10,10,10,11],-1),
  ([2,2,2,4,4,5,8,10,10,11,11],-1),
  ([2,2,2,4,4,5,9,10,10,10,11],1),
  ([2,2,2,4,4,5,9,10,10,11,11],1),
  ([2,2,2,4,4,8,8,9,10,10,10],1),
  ([2,2,2,4,4,8,8,10,10,10,11],-1),
  ([2,2,2,4,4,8,9,10,10,10,11],1),
  ([2,2,2,4,4,8,10,10,10,11,11],-1),
  ([2,2,2,4,4,9,10,10,10,11,11],1),
  ([2,2,2,4,5,5,7,8,8,9,11],-1),
  ([2,2,2,4,5,5,7,8,8,11,11],1),
  ([2,2,2,4,5,5,7,8,9,10,11],-1),
  ([2,2,2,4,5,5,7,8,9,11,11],-1),
  ([2,2,2,4,5,5,7,8,10,10,10],-1),
  ([2,2,2,4,5,5,7,8,10,10,11],-1),
  ([2,2,2,4,5,5,7,9,10,10,10],1),
  ([2,2,2,4,5,5,7,10,10,10,11],-1),
  ([2,2,2,4,5,5,8,8,9,10,10],1),
  ([2,2,2,4,5,5,8,8,10,10,11],-1),
  ([2,2,2,4,5,5,8,9,10,10,10],1),
  ([2,2,2,4,5,5,8,9,10,10,11],1),
  ([2,2,2,4,5,5,8,10,10,10,11],-1),
  ([2,2,2,4,5,5,8,10,10,11,11],-1),
  ([2,2,2,4,5,5,9,10,10,10,11],1),
  ([2,2,2,4,5,5,9,10,10,11,11],1),
  ([2,2,2,4,5,7,8,8,9,10,10],-1),
  ([2,2,2,4,5,7,8,8,9,10,11],-1),
  ([2,2,2,4,5,7,8,8,10,10,11],1),
  ([2,2,2,4,5,7,8,8,10,11,11],1),
  ([2,2,2,4,5,7,8,9,10,10,10],-1),
  ([2,2,2,4,5,7,8,9,10,10,11],-2),
  ([2,2,2,4,5,7,8,9,10,11,11],-1),
  ([2,2,2,4,5,7,8,10,10,11,11],1),
  ([2,2,2,4,5,7,9,10,10,10,11],-1),
  ([2,2,2,4,5,7,9,10,10,11,11],-1),
  ([2,2,2,4,5,8,8,9,10,10,10],1),
  ([2,2,2,4,5,8,8,9,10,10,11],-1),
  ([2,2,2,4,5,8,8,10,10,10,11],-1),
  ([2,2,2,4,5,8,8,10,10,11,11],1),
  ([2,2,2,4,5,8,9,10,10,11,11],-1),
  ([2,2,2,4,5,8,10,10,10,11,11],-1),
  ([2,2,2,4,5,9,10,10,10,11,11],1),
  ([2,2,2,4,7,8,8,9,10,10,10],-1),
  ([2,2,2,4,7,8,8,10,10,10,11],1),
  ([2,2,2,4,7,8,9,10,10,10,11],-1),
  ([2,2,2,4,7,8,10,10,10,11,11],1),
  ([2,2,2,4,7,9,10,10,10,11,11],-1),
  ([2,2,2,4,8,8,9,10,10,10,11],-1),
  ([2,2,2,4,8,8,10,10,10,11,11],1),
  ([2,2,2,4,8,9,10,10,10,11,11],-1),
  ([2,2,2,5,5,8,8,9,10,10,10],1),
  ([2,2,2,5,5,8,8,10,10,10,11],-1),
  ([2,2,2,5,5,8,9,10,10,10,11],1),
  ([2,2,2,5,5,8,10,10,10,11,11],-1),
  ([2,2,2,5,5,9,10,10,10,11,11],1),
  ([2,2,2,5,7,8,8,9,10,10,10],-1),
  ([2,2,2,5,7,8,8,10,10,10,11],1),
  ([2,2,2,5,7,8,9,10,10,10,11],-1),
  ([2,2,2,5,7,8,10,10,10,11,11],1),
  ([2,2,2,5,7,9,10,10,10,11,11],-1),
  ([2,2,2,5,8,8,9,10,10,10,11],-1),
  ([2,2,2,5,8,8,10,10,10,11,11],1),
  ([2,2,2,5,8,9,10,10,10,11,11],-1),
  ([2,2,2,7,8,8,9,10,10,10,11],1),
  ([2,2,2,7,8,8,10,10,10,11,11],-1),
  ([2,2,2,7,8,9,10,10,10,11,11],1),
  ([2,2,4,4,5,5,7,8,8,9,10],1),
  ([2,2,4,4,5,5,7,8,8,10,11],-1),
  ([2,2,4,4,5,5,7,8,9,10,10],1),
  ([2,2,4,4,5,5,7,8,9,10,11],1),
  ([2,2,4,4,5,5,7,8,10,10,11],-1),
  ([2,2,4,4,5,5,7,8,10,11,11],-1),
  ([2,2,4,4,5,5,7,9,10,10,10],1),
  ([2,2,4,4,5,5,7,9,10,10,11],1),
  ([2,2,4,4,5,5,7,9,10,11,11],1),
  ([2,2,4,4,5,5,8,8,9,10,10],1),
  ([2,2,4,4,5,5,8,8,9,10,11],1),
  ([2,2,4,4,5,5,8,8,10,10,11],-1),
  ([2,2,4,4,5,5,8,8,10,11,11],-1),
  ([2,2,4,4,5,5,8,9,10,10,10],1),
  ([2,2,4,4,5,5,8,9,10,10,11],2),
  ([2,2,4,4,5,5,8,9,10,11,11],1),
  ([2,2,4,4,5,5,8,10,10,11,11],-1),
  ([2,2,4,4,5,5,9,10,10,10,11],1),
  ([2,2,4,4,5,5,9,10,10,11,11],1),
  ([2,2,4,4,5,7,8,8,9,10,11],-1),
  ([2,2,4,4,5,7,8,8,10,11,11],1),
  ([2,2,4,4,5,7,8,9,10,10,11],-1),
  ([2,2,4,4,5,7,8,9,10,11,11],-1),
  ([2,2,4,4,5,7,8,10,10,10,11],-1),
  ([2,2,4,4,5,8,8,9,10,10,10],1),
  ([2,2,4,4,5,8,8,10,10,10,11],-1),
  ([2,2,4,4,5,8,9,10,10,10,11],1),
  ([2,2,4,4,5,8,10,10,10,11,11],-1),
  ([2,2,4,4,5,9,10,10,10,11,11],1),
  ([2,2,4,5,5,7,8,8,9,10,11],-1),
  ([2,2,4,5,5,7,8,8,10,11,11],1),
  ([2,2,4,5,5,7,8,9,10,10,11],-1),
  ([2,2,4,5,5,7,8,9,10,11,11],-1),
  ([2,2,4,5,5,7,8,10,10,10,11],-1),
  ([2,2,4,5,5,8,8,9,10,10,10],1),
  ([2,2,4,5,5,8,8,10,10,10,11],-1),
  ([2,2,4,5,5,8,9,10,10,10,11],1),
  ([2,2,4,5,5,8,10,10,10,11,11],-1),
  ([2,2,4,5,5,9,10,10,10,11,11],1),
  ([2,2,4,5,7,8,8,9,10,10,10],-1),
  ([2,2,4,5,7,8,8,9,10,10,11],-1),
  ([2,2,4,5,7,8,8,10,10,10,11],1),
  ([2,2,4,5,7,8,8,10,10,11,11],1),
  ([2,2,4,5,7,8,9,10,10,10,11],-2),
  ([2,2,4,5,7,8,9,10,10,11,11],-1),
  ([2,2,4,5,7,8,10,10,10,11,11],1),
  ([2,2,4,5,7,9,10,10,10,11,11],-1),
  ([2,2,4,5,8,8,9,10,10,10,11],-1),
  ([2,2,4,5,8,8,10,10,10,11,11],1),
  ([2,2,4,5,8,9,10,10,10,11,11],-1),
  ([2,4,4,5,5,7,8,8,9,10,10],1),
  ([2,4,4,5,5,7,8,8,10,10,11],-1),
  ([2,4,4,5,5,7,8,9,10,10,10],1),
  ([2,4,4,5,5,7,8,9,10,10,11],1),
  ([2,4,4,5,5,7,8,10,10,10,11],-1),
  ([2,4,4,5,5,7,8,10,10,11,11],-1),
  ([2,4,4,5,5,7,9,10,10,10,11],1),
  ([2,4,4,5,5,7,9,10,10,11,11],1),
  ([2,4,4,5,5,8,8,9,10,10,10],1),
  ([2,4,4,5,5,8,8,9,10,10,11],1),
  ([2,4,4,5,5,8,8,10,10,10,11],-1),
  ([2,4,4,5,5,8,8,10,10,11,11],-1),
  ([2,4,4,5,5,8,9,10,10,10,11],2),
  ([2,4,4,5,5,8,9,10,10,11,11],1),
  ([2,4,4,5,5,8,10,10,10,11,11],-1),
  ([2,4,4,5,5,9,10,10,10,11,11],1),
  ([2,4,4,5,7,8,8,9,10,10,11],-1),
  ([2,4,4,5,7,8,8,10,10,11,11],1),
  ([2,4,4,5,7,8,9,10,10,10,11],-1),
  ([2,4,4,5,7,8,9,10,10,11,11],-1),
  ([2,4,5,5,7,8,8,9,10,10,11],-1),
  ([2,4,5,5,7,8,8,10,10,11,11],1),
  ([2,4,5,5,7,8,9,10,10,10,11],-1),
  ([2,4,5,5,7,8,9,10,10,11,11],-1),
  ([2,4,5,7,8,8,9,10,10,10,11],-1),
  ([2,4,5,7,8,8,10,10,10,11,11],1),
  ([2,4,5,7,8,9,10,10,10,11,11],-1),
  ([4,4,5,5,7,8,8,9,10,10,10],1),
  ([4,4,5,5,7,8,8,10,10,10,11],-1),
  ([4,4,5,5,7,8,9,10,10,10,11],1),
  ([4,4,5,5,7,8,10,10,10,11,11],-1),
  ([4,4,5,5,7,9,10,10,10,11,11],1),
  ([4,4,5,5,8,8,9,10,10,10,11],1),
  ([4,4,5,5,8,8,10,10,10,11,11],-1),
  ([4,4,5,5,8,9,10,10,10,11,11],1),
  ([4,4,5,7,8,8,9,10,10,10,11],-1),
  ([4,4,5,7,8,8,10,10,10,11,11],1),
  ([4,4,5,7,8,9,10,10,10,11,11],-1),
  ([4,5,5,7,8,8,9,10,10,10,11],-1),
  ([4,5,5,7,8,8,10,10,10,11,11],1),
  ([4,5,5,7,8,9,10,10,10,11,11],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep3 :
    sparseStep (3 : Fin 12) 3 smallSixP0 smallSixE0 = (smallSixP3, smallSixE3) := by
  decide +kernel

private def smallSixE11 : List (Fin 12 × Fin 12) :=
  [(2,4), (2,6), (2,5), (2,7), (2,10), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (6,8), (6,10), (6,7), (6,9), (7,8), (7,9), (8,10), (8,9), (9,10)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP11 : List (SparseTerm (Fin 12)) :=
  [([2,2,2,4,4,5,5,5,6,7,8,8,8],-1),
  ([2,2,2,4,4,5,5,5,6,7,8,8,10],-1),
  ([2,2,2,4,4,5,5,5,6,7,8,10,10],-1),
  ([2,2,2,4,4,5,5,5,6,7,10,10,10],-1),
  ([2,2,2,4,4,5,5,5,6,8,8,8,9],2),
  ([2,2,2,4,4,5,5,5,6,8,8,9,10],2),
  ([2,2,2,4,4,5,5,5,6,8,9,10,10],2),
  ([2,2,2,4,4,5,5,5,6,9,10,10,10],2),
  ([2,2,2,4,4,5,5,5,6,10,10,10,10],1),
  ([2,2,2,4,4,5,5,5,7,8,8,8,9],-2),
  ([2,2,2,4,4,5,5,5,7,8,8,8,10],-1),
  ([2,2,2,4,4,5,5,5,7,8,8,9,10],-2),
  ([2,2,2,4,4,5,5,5,7,8,8,10,10],-1),
  ([2,2,2,4,4,5,5,5,7,8,9,10,10],-2),
  ([2,2,2,4,4,5,5,5,7,8,10,10,10],-1),
  ([2,2,2,4,4,5,5,5,7,9,10,10,10],-2),
  ([2,2,2,4,4,5,5,5,7,10,10,10,10],-1),
  ([2,2,2,4,4,5,5,5,8,8,8,9,9],1),
  ([2,2,2,4,4,5,5,5,8,8,8,10,10],-1),
  ([2,2,2,4,4,5,5,5,8,8,9,9,10],1),
  ([2,2,2,4,4,5,5,5,8,8,10,10,10],-1),
  ([2,2,2,4,4,5,5,5,8,9,9,10,10],1),
  ([2,2,2,4,4,5,5,5,9,9,10,10,10],1),
  ([2,2,2,4,4,5,5,5,9,10,10,10,10],1),
  ([2,2,2,4,4,5,5,6,7,8,8,8,9],-4),
  ([2,2,2,4,4,5,5,6,7,8,8,8,10],-2),
  ([2,2,2,4,4,5,5,6,7,8,8,9,10],-4),
  ([2,2,2,4,4,5,5,6,7,8,8,10,10],-2),
  ([2,2,2,4,4,5,5,6,7,8,9,10,10],-4),
  ([2,2,2,4,4,5,5,6,7,8,10,10,10],-2),
  ([2,2,2,4,4,5,5,6,7,9,10,10,10],-4),
  ([2,2,2,4,4,5,5,6,7,10,10,10,10],-2),
  ([2,2,2,4,4,5,5,6,8,8,8,9,9],1),
  ([2,2,2,4,4,5,5,6,8,8,8,10,10],-2),
  ([2,2,2,4,4,5,5,6,8,8,9,9,10],1),
  ([2,2,2,4,4,5,5,6,8,8,10,10,10],-2),
  ([2,2,2,4,4,5,5,6,8,9,9,10,10],1),
  ([2,2,2,4,4,5,5,6,8,10,10,10,10],-1),
  ([2,2,2,4,4,5,5,6,9,9,10,10,10],1),
  ([2,2,2,4,4,5,5,6,9,10,10,10,10],2),
  ([2,2,2,4,4,5,5,7,8,8,8,9,9],-2),
  ([2,2,2,4,4,5,5,7,8,8,8,9,10],-4),
  ([2,2,2,4,4,5,5,7,8,8,9,9,10],-2),
  ([2,2,2,4,4,5,5,7,8,8,9,10,10],-4),
  ([2,2,2,4,4,5,5,7,8,9,9,10,10],-2),
  ([2,2,2,4,4,5,5,7,8,9,10,10,10],-4),
  ([2,2,2,4,4,5,5,7,8,10,10,10,10],-1),
  ([2,2,2,4,4,5,5,7,9,9,10,10,10],-2),
  ([2,2,2,4,4,5,5,7,9,10,10,10,10],-3),
  ([2,2,2,4,4,5,5,8,8,8,9,10,10],-4),
  ([2,2,2,4,4,5,5,8,8,8,10,10,10],-1),
  ([2,2,2,4,4,5,5,8,8,9,10,10,10],-4),
  ([2,2,2,4,4,5,5,8,8,10,10,10,10],-2),
  ([2,2,2,4,4,5,5,8,9,10,10,10,10],-1),
  ([2,2,2,4,4,5,5,9,9,10,10,10,10],1),
  ([2,2,2,4,4,5,6,7,8,8,8,9,9],-1),
  ([2,2,2,4,4,5,6,7,8,8,8,9,10],-2),
  ([2,2,2,4,4,5,6,7,8,8,9,9,10],-1),
  ([2,2,2,4,4,5,6,7,8,8,9,10,10],-2),
  ([2,2,2,4,4,5,6,7,8,9,9,10,10],-1),
  ([2,2,2,4,4,5,6,7,8,9,10,10,10],-2),
  ([2,2,2,4,4,5,6,7,9,9,10,10,10],-1),
  ([2,2,2,4,4,5,6,7,9,10,10,10,10],-2),
  ([2,2,2,4,4,5,6,8,8,8,9,10,10],-2),
  ([2,2,2,4,4,5,6,8,8,8,10,10,10],-2),
  ([2,2,2,4,4,5,6,8,8,9,10,10,10],-2),
  ([2,2,2,4,4,5,6,8,8,10,10,10,10],-1),
  ([2,2,2,4,4,5,7,8,8,8,9,9,10],-1),
  ([2,2,2,4,4,5,7,8,8,9,9,10,10],-1),
  ([2,2,2,4,4,5,7,8,8,10,10,10,10],1),
  ([2,2,2,4,4,5,7,8,9,9,10,10,10],-1),
  ([2,2,2,4,4,5,7,8,9,10,10,10,10],-1),
  ([2,2,2,4,4,5,7,9,9,10,10,10,10],-1),
  ([2,2,2,4,4,5,8,8,8,9,9,10,10],-1),
  ([2,2,2,4,4,5,8,8,8,9,10,10,10],-4),
  ([2,2,2,4,4,5,8,8,8,10,10,10,10],-1),
  ([2,2,2,4,4,5,8,8,9,9,10,10,10],-1),
  ([2,2,2,4,4,5,8,8,9,10,10,10,10],-2),
  ([2,2,2,4,4,6,8,8,8,9,10,10,10],-2),
  ([2,2,2,4,4,6,8,8,8,10,10,10,10],-1),
  ([2,2,2,4,4,8,8,8,9,9,10,10,10],-1),
  ([2,2,2,4,4,8,8,8,9,10,10,10,10],-2),
  ([2,2,2,4,5,5,5,6,7,8,8,8,9],-2),
  ([2,2,2,4,5,5,5,6,7,8,8,8,10],-1),
  ([2,2,2,4,5,5,5,6,7,8,8,9,10],-2),
  ([2,2,2,4,5,5,5,6,7,8,8,10,10],-1),
  ([2,2,2,4,5,5,5,6,7,8,9,10,10],-2),
  ([2,2,2,4,5,5,5,6,7,8,10,10,10],-1),
  ([2,2,2,4,5,5,5,6,7,9,10,10,10],-2),
  ([2,2,2,4,5,5,5,6,7,10,10,10,10],-1),
  ([2,2,2,4,5,5,5,6,8,8,8,10,10],-1),
  ([2,2,2,4,5,5,5,6,8,8,10,10,10],-1),
  ([2,2,2,4,5,5,5,6,8,10,10,10,10],-1),
  ([2,2,2,4,5,5,5,6,9,10,10,10,10],1),
  ([2,2,2,4,5,5,5,7,8,8,8,9,9],-1),
  ([2,2,2,4,5,5,5,7,8,8,8,9,10],-2),
  ([2,2,2,4,5,5,5,7,8,8,9,9,10],-1),
  ([2,2,2,4,5,5,5,7,8,8,9,10,10],-2),
  ([2,2,2,4,5,5,5,7,8,9,9,10,10],-1),
  ([2,2,2,4,5,5,5,7,8,9,10,10,10],-2),
  ([2,2,2,4,5,5,5,7,9,9,10,10,10],-1),
  ([2,2,2,4,5,5,5,7,9,10,10,10,10],-2),
  ([2,2,2,4,5,5,5,8,8,8,9,10,10],-2),
  ([2,2,2,4,5,5,5,8,8,8,10,10,10],-1),
  ([2,2,2,4,5,5,5,8,8,9,10,10,10],-2),
  ([2,2,2,4,5,5,5,8,8,10,10,10,10],-1),
  ([2,2,2,4,5,5,5,8,9,10,10,10,10],-1),
  ([2,2,2,4,5,5,5,9,9,10,10,10,10],1),
  ([2,2,2,4,5,5,6,7,8,8,8,9,9],-1),
  ([2,2,2,4,5,5,6,7,8,8,8,9,10],-4),
  ([2,2,2,4,5,5,6,7,8,8,9,9,10],-1),
  ([2,2,2,4,5,5,6,7,8,8,9,10,10],-4),
  ([2,2,2,4,5,5,6,7,8,9,9,10,10],-1),
  ([2,2,2,4,5,5,6,7,8,9,10,10,10],-4),
  ([2,2,2,4,5,5,6,7,9,9,10,10,10],-1),
  ([2,2,2,4,5,5,6,7,9,10,10,10,10],-3),
  ([2,2,2,4,5,5,6,8,8,8,9,10,10],-4),
  ([2,2,2,4,5,5,6,8,8,8,10,10,10],-3),
  ([2,2,2,4,5,5,6,8,8,9,10,10,10],-4),
  ([2,2,2,4,5,5,6,8,8,10,10,10,10],-1),
  ([2,2,2,4,5,5,6,8,9,10,10,10,10],-1),
  ([2,2,2,4,5,5,7,8,8,8,9,9,10],-2),
  ([2,2,2,4,5,5,7,8,8,8,10,10,10],1),
  ([2,2,2,4,5,5,7,8,8,9,9,10,10],-2),
  ([2,2,2,4,5,5,7,8,8,10,10,10,10],1),
  ([2,2,2,4,5,5,7,8,9,9,10,10,10],-2),
  ([2,2,2,4,5,5,7,8,9,10,10,10,10],-1),
  ([2,2,2,4,5,5,7,9,9,10,10,10,10],-2),
  ([2,2,2,4,5,5,8,8,8,9,9,10,10],-2),
  ([2,2,2,4,5,5,8,8,8,9,10,10,10],-6),
  ([2,2,2,4,5,5,8,8,8,10,10,10,10],-1),
  ([2,2,2,4,5,5,8,8,9,9,10,10,10],-2),
  ([2,2,2,4,5,5,8,8,9,10,10,10,10],-3),
  ([2,2,2,4,5,5,8,9,9,10,10,10,10],-1),
  ([2,2,2,4,5,6,7,8,8,8,9,9,10],-1),
  ([2,2,2,4,5,6,7,8,8,8,10,10,10],2),
  ([2,2,2,4,5,6,7,8,8,9,9,10,10],-1),
  ([2,2,2,4,5,6,7,8,9,9,10,10,10],-1),
  ([2,2,2,4,5,6,7,8,9,10,10,10,10],-1),
  ([2,2,2,4,5,6,8,8,8,9,9,10,10],-1),
  ([2,2,2,4,5,6,8,8,8,9,10,10,10],-6),
  ([2,2,2,4,5,6,8,8,8,10,10,10,10],-2),
  ([2,2,2,4,5,6,8,8,9,9,10,10,10],-1),
  ([2,2,2,4,5,6,8,8,9,10,10,10,10],-2),
  ([2,2,2,4,5,7,8,8,8,9,10,10,10],4),
  ([2,2,2,4,5,7,8,8,8,10,10,10,10],1),
  ([2,2,2,4,5,7,8,8,9,10,10,10,10],1),
  ([2,2,2,4,5,8,8,8,9,9,10,10,10],-3),
  ([2,2,2,4,5,8,8,8,9,10,10,10,10],-4),
  ([2,2,2,4,5,8,8,9,9,10,10,10,10],-1),
  ([2,2,2,4,6,7,8,8,8,9,10,10,10],2),
  ([2,2,2,4,6,7,8,8,8,10,10,10,10],1),
  ([2,2,2,4,6,8,8,8,9,9,10,10,10],-1),
  ([2,2,2,4,6,8,8,8,9,10,10,10,10],-2),
  ([2,2,2,4,7,8,8,8,9,9,10,10,10],1),
  ([2,2,2,4,7,8,8,8,9,10,10,10,10],2),
  ([2,2,2,4,8,8,8,9,9,10,10,10,10],-1),
  ([2,2,2,5,5,5,6,8,8,8,10,10,10],-1),
  ([2,2,2,5,5,5,6,8,9,10,10,10,10],1),
  ([2,2,2,5,5,5,6,9,9,10,10,10,10],-1),
  ([2,2,2,5,5,5,8,8,8,9,10,10,10],-2),
  ([2,2,2,5,5,5,8,8,8,10,10,10,10],-1),
  ([2,2,2,5,5,6,7,8,8,8,10,10,10],1),
  ([2,2,2,5,5,6,7,8,9,10,10,10,10],-1),
  ([2,2,2,5,5,6,7,9,9,10,10,10,10],1),
  ([2,2,2,5,5,6,8,8,8,9,10,10,10],-4),
  ([2,2,2,5,5,6,8,8,8,10,10,10,10],-2),
  ([2,2,2,5,5,6,8,8,9,10,10,10,10],-1),
  ([2,2,2,5,5,6,8,9,9,10,10,10,10],1),
  ([2,2,2,5,5,7,8,8,8,9,10,10,10],2),
  ([2,2,2,5,5,7,8,8,8,10,10,10,10],1),
  ([2,2,2,5,5,8,8,8,9,9,10,10,10],-2),
  ([2,2,2,5,5,8,8,8,9,10,10,10,10],-4),
  ([2,2,2,5,6,7,8,8,8,9,10,10,10],4),
  ([2,2,2,5,6,7,8,8,8,10,10,10,10],2),
  ([2,2,2,5,6,7,8,8,9,10,10,10,10],1),
  ([2,2,2,5,6,7,8,9,9,10,10,10,10],-1),
  ([2,2,2,5,6,8,8,8,9,9,10,10,10],-1),
  ([2,2,2,5,6,8,8,8,9,10,10,10,10],-2),
  ([2,2,2,5,7,8,8,8,9,9,10,10,10],2),
  ([2,2,2,5,7,8,8,8,9,10,10,10,10],4),
  ([2,2,2,5,8,8,8,9,9,10,10,10,10],-1),
  ([2,2,2,6,7,8,8,8,9,9,10,10,10],1),
  ([2,2,2,6,7,8,8,8,9,10,10,10,10],2),
  ([2,2,2,7,8,8,8,9,9,10,10,10,10],1),
  ([2,2,4,4,5,5,5,6,7,8,8,8,10],-1),
  ([2,2,4,4,5,5,5,6,7,8,8,10,10],-1),
  ([2,2,4,4,5,5,5,6,7,8,10,10,10],-1),
  ([2,2,4,4,5,5,5,6,8,8,8,9,10],2),
  ([2,2,4,4,5,5,5,6,8,8,9,10,10],2),
  ([2,2,4,4,5,5,5,6,8,9,10,10,10],2),
  ([2,2,4,4,5,5,5,6,9,10,10,10,10],1),
  ([2,2,4,4,5,5,5,7,8,8,8,9,10],-2),
  ([2,2,4,4,5,5,5,7,8,8,8,10,10],-1),
  ([2,2,4,4,5,5,5,7,8,8,9,10,10],-2),
  ([2,2,4,4,5,5,5,7,8,8,10,10,10],-1),
  ([2,2,4,4,5,5,5,7,8,9,10,10,10],-2),
  ([2,2,4,4,5,5,5,7,9,10,10,10,10],-1),
  ([2,2,4,4,5,5,5,8,8,8,9,9,10],1),
  ([2,2,4,4,5,5,5,8,8,8,10,10,10],-1),
  ([2,2,4,4,5,5,5,8,8,9,9,10,10],1),
  ([2,2,4,4,5,5,5,8,9,9,10,10,10],1),
  ([2,2,4,4,5,5,5,9,9,10,10,10,10],1),
  ([2,2,4,4,5,5,6,7,8,8,8,9,10],-4),
  ([2,2,4,4,5,5,6,7,8,8,8,10,10],-2),
  ([2,2,4,4,5,5,6,7,8,8,9,10,10],-4),
  ([2,2,4,4,5,5,6,7,8,8,10,10,10],-2),
  ([2,2,4,4,5,5,6,7,8,9,10,10,10],-4),
  ([2,2,4,4,5,5,6,7,8,10,10,10,10],-1),
  ([2,2,4,4,5,5,6,7,9,10,10,10,10],-1),
  ([2,2,4,4,5,5,6,8,8,8,9,9,10],1),
  ([2,2,4,4,5,5,6,8,8,8,10,10,10],-2),
  ([2,2,4,4,5,5,6,8,8,9,9,10,10],1),
  ([2,2,4,4,5,5,6,8,9,9,10,10,10],1),
  ([2,2,4,4,5,5,6,8,9,10,10,10,10],1),
  ([2,2,4,4,5,5,7,8,8,8,9,9,10],-2),
  ([2,2,4,4,5,5,7,8,8,8,9,10,10],-4),
  ([2,2,4,4,5,5,7,8,8,9,9,10,10],-2),
  ([2,2,4,4,5,5,7,8,8,9,10,10,10],-4),
  ([2,2,4,4,5,5,7,8,8,10,10,10,10],-1),
  ([2,2,4,4,5,5,7,8,9,9,10,10,10],-2),
  ([2,2,4,4,5,5,7,8,9,10,10,10,10],-2),
  ([2,2,4,4,5,5,7,9,9,10,10,10,10],-1),
  ([2,2,4,4,5,5,8,8,8,9,10,10,10],-4),
  ([2,2,4,4,5,5,8,8,8,10,10,10,10],-1),
  ([2,2,4,4,5,5,8,8,9,10,10,10,10],-1),
  ([2,2,4,4,5,6,7,8,8,8,9,9,10],-1),
  ([2,2,4,4,5,6,7,8,8,8,9,10,10],-2),
  ([2,2,4,4,5,6,7,8,8,9,9,10,10],-1),
  ([2,2,4,4,5,6,7,8,8,9,10,10,10],-2),
  ([2,2,4,4,5,6,7,8,8,10,10,10,10],-1),
  ([2,2,4,4,5,6,7,8,9,9,10,10,10],-1),
  ([2,2,4,4,5,6,7,8,9,10,10,10,10],-1),
  ([2,2,4,4,5,6,8,8,8,9,10,10,10],-2),
  ([2,2,4,4,5,6,8,8,8,10,10,10,10],-1),
  ([2,2,4,4,5,7,8,8,8,9,9,10,10],-1),
  ([2,2,4,4,5,7,8,8,9,9,10,10,10],-1),
  ([2,2,4,4,5,7,8,8,9,10,10,10,10],-1),
  ([2,2,4,4,5,8,8,8,9,9,10,10,10],-1),
  ([2,2,4,4,5,8,8,8,9,10,10,10,10],-2),
  ([2,2,4,5,5,5,6,7,8,8,8,9,10],-2),
  ([2,2,4,5,5,5,6,7,8,8,8,10,10],-1),
  ([2,2,4,5,5,5,6,7,8,8,9,10,10],-2),
  ([2,2,4,5,5,5,6,7,8,8,10,10,10],-1),
  ([2,2,4,5,5,5,6,7,8,9,10,10,10],-2),
  ([2,2,4,5,5,5,6,7,8,10,10,10,10],-1),
  ([2,2,4,5,5,5,6,8,8,8,10,10,10],-1),
  ([2,2,4,5,5,5,6,8,9,10,10,10,10],1),
  ([2,2,4,5,5,5,6,9,9,10,10,10,10],-1),
  ([2,2,4,5,5,5,7,8,8,8,9,9,10],-1),
  ([2,2,4,5,5,5,7,8,8,8,9,10,10],-2),
  ([2,2,4,5,5,5,7,8,8,9,9,10,10],-1),
  ([2,2,4,5,5,5,7,8,8,9,10,10,10],-2),
  ([2,2,4,5,5,5,7,8,8,10,10,10,10],-1),
  ([2,2,4,5,5,5,7,8,9,9,10,10,10],-1),
  ([2,2,4,5,5,5,7,8,9,10,10,10,10],-1),
  ([2,2,4,5,5,5,8,8,8,9,10,10,10],-2),
  ([2,2,4,5,5,5,8,8,8,10,10,10,10],-1),
  ([2,2,4,5,5,6,7,8,8,8,9,9,10],-1),
  ([2,2,4,5,5,6,7,8,8,8,9,10,10],-4),
  ([2,2,4,5,5,6,7,8,8,9,9,10,10],-1),
  ([2,2,4,5,5,6,7,8,8,9,10,10,10],-4),
  ([2,2,4,5,5,6,7,8,8,10,10,10,10],-1),
  ([2,2,4,5,5,6,7,8,9,9,10,10,10],-1),
  ([2,2,4,5,5,6,7,8,9,10,10,10,10],-3),
  ([2,2,4,5,5,6,7,9,9,10,10,10,10],1),
  ([2,2,4,5,5,6,8,8,8,9,10,10,10],-4),
  ([2,2,4,5,5,6,8,8,8,10,10,10,10],-2),
  ([2,2,4,5,5,6,8,8,9,10,10,10,10],-1),
  ([2,2,4,5,5,6,8,9,9,10,10,10,10],1),
  ([2,2,4,5,5,7,8,8,8,9,9,10,10],-2),
  ([2,2,4,5,5,7,8,8,8,10,10,10,10],1),
  ([2,2,4,5,5,7,8,8,9,9,10,10,10],-2),
  ([2,2,4,5,5,7,8,8,9,10,10,10,10],-2),
  ([2,2,4,5,5,7,8,9,9,10,10,10,10],-1),
  ([2,2,4,5,5,8,8,8,9,9,10,10,10],-2),
  ([2,2,4,5,5,8,8,8,9,10,10,10,10],-4),
  ([2,2,4,5,6,7,8,8,8,9,9,10,10],-1),
  ([2,2,4,5,6,7,8,8,8,10,10,10,10],1),
  ([2,2,4,5,6,7,8,8,9,9,10,10,10],-1),
  ([2,2,4,5,6,7,8,8,9,10,10,10,10],-1),
  ([2,2,4,5,6,7,8,9,9,10,10,10,10],-1),
  ([2,2,4,5,6,8,8,8,9,9,10,10,10],-1),
  ([2,2,4,5,6,8,8,8,9,10,10,10,10],-2),
  ([2,2,4,5,7,8,8,8,9,10,10,10,10],2),
  ([2,2,4,5,7,8,8,9,9,10,10,10,10],-1),
  ([2,2,4,5,8,8,8,9,9,10,10,10,10],-1),
  ([2,4,4,5,5,5,6,7,8,8,8,10,10],-1),
  ([2,4,4,5,5,5,6,7,8,8,10,10,10],-1),
  ([2,4,4,5,5,5,6,7,8,10,10,10,10],-1),
  ([2,4,4,5,5,5,6,7,9,10,10,10,10],1),
  ([2,4,4,5,5,5,6,8,8,8,9,10,10],2),
  ([2,4,4,5,5,5,6,8,8,9,10,10,10],2),
  ([2,4,4,5,5,5,6,8,9,10,10,10,10],2),
  ([2,4,4,5,5,5,6,9,9,10,10,10,10],-1),
  ([2,4,4,5,5,5,7,8,8,8,9,10,10],-2),
  ([2,4,4,5,5,5,7,8,8,8,10,10,10],-1),
  ([2,4,4,5,5,5,7,8,8,9,10,10,10],-2),
  ([2,4,4,5,5,5,7,8,8,10,10,10,10],-1),
  ([2,4,4,5,5,5,7,8,9,10,10,10,10],-1),
  ([2,4,4,5,5,5,7,9,9,10,10,10,10],1),
  ([2,4,4,5,5,5,8,8,8,9,9,10,10],1),
  ([2,4,4,5,5,5,8,8,8,10,10,10,10],-1),
  ([2,4,4,5,5,5,8,8,9,9,10,10,10],1),
  ([2,4,4,5,5,5,8,8,9,10,10,10,10],1),
  ([2,4,4,5,5,5,8,9,9,10,10,10,10],1),
  ([2,4,4,5,5,6,7,8,8,8,9,10,10],-4),
  ([2,4,4,5,5,6,7,8,8,8,10,10,10],-2),
  ([2,4,4,5,5,6,7,8,8,9,10,10,10],-4),
  ([2,4,4,5,5,6,7,8,8,10,10,10,10],-1),
  ([2,4,4,5,5,6,7,8,9,10,10,10,10],-2),
  ([2,4,4,5,5,6,7,9,9,10,10,10,10],1),
  ([2,4,4,5,5,6,8,8,8,9,9,10,10],1),
  ([2,4,4,5,5,6,8,8,8,10,10,10,10],-1),
  ([2,4,4,5,5,6,8,8,9,9,10,10,10],1),
  ([2,4,4,5,5,6,8,8,9,10,10,10,10],1),
  ([2,4,4,5,5,6,8,9,9,10,10,10,10],1),
  ([2,4,4,5,5,7,8,8,8,9,9,10,10],-2),
  ([2,4,4,5,5,7,8,8,8,9,10,10,10],-4),
  ([2,4,4,5,5,7,8,8,9,9,10,10,10],-2),
  ([2,4,4,5,5,7,8,8,9,10,10,10,10],-3),
  ([2,4,4,5,5,7,8,9,9,10,10,10,10],-1),
  ([2,4,4,5,5,8,8,8,9,10,10,10,10],-2),
  ([2,4,4,5,5,8,8,9,9,10,10,10,10],1),
  ([2,4,4,5,6,7,8,8,8,9,9,10,10],-1),
  ([2,4,4,5,6,7,8,8,8,9,10,10,10],-2),
  ([2,4,4,5,6,7,8,8,9,9,10,10,10],-1),
  ([2,4,4,5,6,7,8,8,9,10,10,10,10],-1),
  ([2,4,4,5,6,7,8,9,9,10,10,10,10],-1),
  ([2,4,4,5,7,8,8,8,9,9,10,10,10],-1),
  ([2,4,4,5,7,8,8,9,9,10,10,10,10],-1),
  ([2,4,5,5,5,6,7,8,8,8,9,10,10],-2),
  ([2,4,5,5,5,6,7,8,8,8,10,10,10],-1),
  ([2,4,5,5,5,6,7,8,8,9,10,10,10],-2),
  ([2,4,5,5,5,6,7,8,9,10,10,10,10],-1),
  ([2,4,5,5,5,7,8,8,8,9,9,10,10],-1),
  ([2,4,5,5,5,7,8,8,8,9,10,10,10],-2),
  ([2,4,5,5,5,7,8,8,9,9,10,10,10],-1),
  ([2,4,5,5,5,7,8,8,9,10,10,10,10],-1),
  ([2,4,5,5,5,7,8,9,9,10,10,10,10],-1),
  ([2,4,5,5,6,7,8,8,8,9,9,10,10],-1),
  ([2,4,5,5,6,7,8,8,8,9,10,10,10],-4),
  ([2,4,5,5,6,7,8,8,8,10,10,10,10],-1),
  ([2,4,5,5,6,7,8,8,9,9,10,10,10],-1),
  ([2,4,5,5,6,7,8,8,9,10,10,10,10],-2),
  ([2,4,5,5,7,8,8,8,9,9,10,10,10],-2),
  ([2,4,5,5,7,8,8,8,9,10,10,10,10],-2),
  ([2,4,5,5,7,8,8,9,9,10,10,10,10],-1),
  ([2,4,5,6,7,8,8,8,9,9,10,10,10],-1),
  ([2,4,5,6,7,8,8,8,9,10,10,10,10],-2),
  ([2,4,5,7,8,8,8,9,9,10,10,10,10],-1),
  ([4,4,5,5,5,6,7,8,8,8,10,10,10],-1),
  ([4,4,5,5,5,6,7,8,9,10,10,10,10],1),
  ([4,4,5,5,5,6,7,9,9,10,10,10,10],-1),
  ([4,4,5,5,5,6,8,8,8,9,10,10,10],2),
  ([4,4,5,5,5,6,8,8,8,10,10,10,10],1),
  ([4,4,5,5,5,6,8,8,9,10,10,10,10],1),
  ([4,4,5,5,5,6,8,9,9,10,10,10,10],-1),
  ([4,4,5,5,5,7,8,8,8,9,10,10,10],-2),
  ([4,4,5,5,5,7,8,8,8,10,10,10,10],-1),
  ([4,4,5,5,5,8,8,8,9,9,10,10,10],1),
  ([4,4,5,5,5,8,8,8,9,10,10,10,10],2),
  ([4,4,5,5,6,7,8,8,8,9,10,10,10],-4),
  ([4,4,5,5,6,7,8,8,8,10,10,10,10],-2),
  ([4,4,5,5,6,7,8,8,9,10,10,10,10],-1),
  ([4,4,5,5,6,7,8,9,9,10,10,10,10],1),
  ([4,4,5,5,6,8,8,8,9,9,10,10,10],1),
  ([4,4,5,5,6,8,8,8,9,10,10,10,10],2),
  ([4,4,5,5,7,8,8,8,9,9,10,10,10],-2),
  ([4,4,5,5,7,8,8,8,9,10,10,10,10],-4),
  ([4,4,5,5,8,8,8,9,9,10,10,10,10],1),
  ([4,4,5,6,7,8,8,8,9,9,10,10,10],-1),
  ([4,4,5,6,7,8,8,8,9,10,10,10,10],-2),
  ([4,4,5,7,8,8,8,9,9,10,10,10,10],-1),
  ([4,5,5,5,6,7,8,8,8,9,10,10,10],-2),
  ([4,5,5,5,6,7,8,8,8,10,10,10,10],-1),
  ([4,5,5,5,6,7,8,8,9,10,10,10,10],-1),
  ([4,5,5,5,6,7,8,9,9,10,10,10,10],1),
  ([4,5,5,5,7,8,8,8,9,9,10,10,10],-1),
  ([4,5,5,5,7,8,8,8,9,10,10,10,10],-2),
  ([4,5,5,6,7,8,8,8,9,9,10,10,10],-1),
  ([4,5,5,6,7,8,8,8,9,10,10,10,10],-2),
  ([4,5,5,7,8,8,8,9,9,10,10,10,10],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep11 :
    sparseStep (11 : Fin 12) 3 smallSixP3 smallSixE3 = (smallSixP11, smallSixE11) := by
  decide +kernel

private def smallSixE10 : List (Fin 12 × Fin 12) :=
  [(2,4), (2,6), (2,5), (2,7), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (6,8), (6,7), (6,9), (7,8), (7,9), (8,9)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP10 : List (SparseTerm (Fin 12)) :=
  [([2,2,2,2,4,4,5,5,5,6,6,7],-1),
  ([2,2,2,2,4,4,5,5,5,6,6,8],-1),
  ([2,2,2,2,4,4,5,5,5,6,6,9],1),
  ([2,2,2,2,4,4,5,5,5,6,7,9],-2),
  ([2,2,2,2,4,4,5,5,5,6,8,8],-1),
  ([2,2,2,2,4,4,5,5,5,6,8,9],-2),
  ([2,2,2,2,4,4,5,5,5,6,9,9],2),
  ([2,2,2,2,4,4,5,5,5,7,9,9],-2),
  ([2,2,2,2,4,4,5,5,5,8,8,9],-1),
  ([2,2,2,2,4,4,5,5,5,8,9,9],-1),
  ([2,2,2,2,4,4,5,5,5,9,9,9],1),
  ([2,2,2,2,4,4,5,5,6,6,7,9],-2),
  ([2,2,2,2,4,4,5,5,6,6,8,8],-1),
  ([2,2,2,2,4,4,5,5,6,6,8,9],-1),
  ([2,2,2,2,4,4,5,5,6,6,9,9],-1),
  ([2,2,2,2,4,4,5,5,6,7,8,8],1),
  ([2,2,2,2,4,4,5,5,6,7,9,9],-3),
  ([2,2,2,2,4,4,5,5,6,8,8,8],1),
  ([2,2,2,2,4,4,5,5,6,8,8,9],-2),
  ([2,2,2,2,4,4,5,5,6,8,9,9],-2),
  ([2,2,2,2,4,4,5,5,7,8,8,9],1),
  ([2,2,2,2,4,4,5,5,7,8,9,9],-1),
  ([2,2,2,2,4,4,5,5,7,9,9,9],-2),
  ([2,2,2,2,4,4,5,5,8,8,8,8],-1),
  ([2,2,2,2,4,4,5,5,8,8,8,9],1),
  ([2,2,2,2,4,4,5,5,8,8,9,9],-3),
  ([2,2,2,2,4,4,5,5,8,9,9,9],-1),
  ([2,2,2,2,4,4,5,6,6,7,9,9],1),
  ([2,2,2,2,4,4,5,6,6,8,8,8],-1),
  ([2,2,2,2,4,4,5,6,6,8,8,9],-1),
  ([2,2,2,2,4,4,5,6,7,8,8,8],-1),
  ([2,2,2,2,4,4,5,6,7,8,9,9],1),
  ([2,2,2,2,4,4,5,6,8,8,8,8],-1),
  ([2,2,2,2,4,4,5,6,8,8,8,9],-2),
  ([2,2,2,2,4,4,5,6,8,8,9,9],-1),
  ([2,2,2,2,4,4,5,7,8,8,8,9],-1),
  ([2,2,2,2,4,4,5,7,8,8,9,9],1),
  ([2,2,2,2,4,4,5,8,8,8,8,9],-3),
  ([2,2,2,2,4,4,5,8,8,8,9,9],-2),
  ([2,2,2,2,4,4,5,8,8,9,9,9],-1),
  ([2,2,2,2,4,4,6,6,8,8,8,8],1),
  ([2,2,2,2,4,4,6,6,8,8,8,9],-1),
  ([2,2,2,2,4,4,6,8,8,8,8,9],1),
  ([2,2,2,2,4,4,6,8,8,8,9,9],-1),
  ([2,2,2,2,4,4,8,8,8,8,9,9],1),
  ([2,2,2,2,4,4,8,8,8,9,9,9],-1),
  ([2,2,2,2,4,5,5,5,6,6,7,9],-1),
  ([2,2,2,2,4,5,5,5,6,6,9,9],-1),
  ([2,2,2,2,4,5,5,5,6,7,9,9],-1),
  ([2,2,2,2,4,5,5,5,6,8,9,9],-1),
  ([2,2,2,2,4,5,5,5,6,9,9,9],-1),
  ([2,2,2,2,4,5,5,5,7,9,9,9],-1),
  ([2,2,2,2,4,5,5,5,8,8,8,8],-1),
  ([2,2,2,2,4,5,5,5,8,8,9,9],-1),
  ([2,2,2,2,4,5,5,5,8,9,9,9],-1),
  ([2,2,2,2,4,5,5,6,6,7,8,9],-1),
  ([2,2,2,2,4,5,5,6,6,7,9,9],2),
  ([2,2,2,2,4,5,5,6,6,8,8,8],-2),
  ([2,2,2,2,4,5,5,6,6,8,8,9],-2),
  ([2,2,2,2,4,5,5,6,6,8,9,9],1),
  ([2,2,2,2,4,5,5,6,7,9,9,9],1),
  ([2,2,2,2,4,5,5,6,8,8,8,8],-2),
  ([2,2,2,2,4,5,5,6,8,8,8,9],-4),
  ([2,2,2,2,4,5,5,6,8,8,9,9],-1),
  ([2,2,2,2,4,5,5,6,8,9,9,9],1),
  ([2,2,2,2,4,5,5,7,8,8,8,8],1),
  ([2,2,2,2,4,5,5,7,8,8,9,9],1),
  ([2,2,2,2,4,5,5,8,8,8,8,9],-5),
  ([2,2,2,2,4,5,5,8,8,8,9,9],-3),
  ([2,2,2,2,4,5,5,8,8,9,9,9],-1),
  ([2,2,2,2,4,5,6,6,7,8,8,8],2),
  ([2,2,2,2,4,5,6,6,7,8,8,9],1),
  ([2,2,2,2,4,5,6,6,8,8,8,8],2),
  ([2,2,2,2,4,5,6,6,8,8,8,9],-2),
  ([2,2,2,2,4,5,6,6,8,8,9,9],1),
  ([2,2,2,2,4,5,6,7,8,8,8,8],1),
  ([2,2,2,2,4,5,6,7,8,8,8,9],4),
  ([2,2,2,2,4,5,6,7,8,9,9,9],-1),
  ([2,2,2,2,4,5,6,8,8,8,9,9],-2),
  ([2,2,2,2,4,5,7,8,8,8,8,9],3),
  ([2,2,2,2,4,5,7,8,8,8,9,9],3),
  ([2,2,2,2,4,5,8,8,8,8,9,9],1),
  ([2,2,2,2,4,5,8,8,8,9,9,9],-2),
  ([2,2,2,2,4,6,6,7,8,8,8,8],-1),
  ([2,2,2,2,4,6,6,7,8,8,8,9],1),
  ([2,2,2,2,4,6,6,8,8,8,8,9],2),
  ([2,2,2,2,4,6,6,8,8,8,9,9],1),
  ([2,2,2,2,4,6,7,8,8,8,8,9],-1),
  ([2,2,2,2,4,6,7,8,8,8,9,9],1),
  ([2,2,2,2,4,6,8,8,8,8,9,9],2),
  ([2,2,2,2,4,7,8,8,8,8,9,9],-1),
  ([2,2,2,2,4,7,8,8,8,9,9,9],1),
  ([2,2,2,2,4,8,8,8,8,9,9,9],1),
  ([2,2,2,2,5,5,5,6,6,8,8,8],-1),
  ([2,2,2,2,5,5,5,6,6,8,8,9],-1),
  ([2,2,2,2,5,5,5,6,6,9,9,9],1),
  ([2,2,2,2,5,5,5,6,8,8,8,9],-2),
  ([2,2,2,2,5,5,5,6,8,8,9,9],-1),
  ([2,2,2,2,5,5,5,6,8,9,9,9],1),
  ([2,2,2,2,5,5,5,8,8,8,8,9],-1),
  ([2,2,2,2,5,5,5,8,8,8,9,9],-2),
  ([2,2,2,2,5,5,6,6,7,8,8,8],1),
  ([2,2,2,2,5,5,6,6,7,8,8,9],1),
  ([2,2,2,2,5,5,6,6,7,9,9,9],-1),
  ([2,2,2,2,5,5,6,6,8,8,8,8],2),
  ([2,2,2,2,5,5,6,6,8,8,8,9],-1),
  ([2,2,2,2,5,5,6,6,8,9,9,9],-1),
  ([2,2,2,2,5,5,6,7,8,8,8,9],2),
  ([2,2,2,2,5,5,6,7,8,8,9,9],1),
  ([2,2,2,2,5,5,6,7,8,9,9,9],-1),
  ([2,2,2,2,5,5,6,8,8,8,8,9],2),
  ([2,2,2,2,5,5,6,8,8,8,9,9],-1),
  ([2,2,2,2,5,5,6,8,8,9,9,9],-1),
  ([2,2,2,2,5,5,7,8,8,8,8,9],1),
  ([2,2,2,2,5,5,7,8,8,8,9,9],2),
  ([2,2,2,2,5,5,8,8,8,8,9,9],2),
  ([2,2,2,2,5,5,8,8,8,9,9,9],-2),
  ([2,2,2,2,5,6,6,7,8,8,8,8],-2),
  ([2,2,2,2,5,6,6,7,8,8,8,9],1),
  ([2,2,2,2,5,6,6,7,8,9,9,9],1),
  ([2,2,2,2,5,6,6,8,8,8,8,9],2),
  ([2,2,2,2,5,6,6,8,8,8,9,9],1),
  ([2,2,2,2,5,6,7,8,8,8,8,9],-2),
  ([2,2,2,2,5,6,7,8,8,8,9,9],1),
  ([2,2,2,2,5,6,7,8,8,9,9,9],1),
  ([2,2,2,2,5,6,8,8,8,8,9,9],2),
  ([2,2,2,2,5,7,8,8,8,8,9,9],-2),
  ([2,2,2,2,5,7,8,8,8,9,9,9],2),
  ([2,2,2,2,5,8,8,8,8,9,9,9],1),
  ([2,2,2,2,6,6,7,8,8,8,8,9],-2),
  ([2,2,2,2,6,6,7,8,8,8,9,9],-1),
  ([2,2,2,2,6,7,8,8,8,8,9,9],-2),
  ([2,2,2,2,7,8,8,8,8,9,9,9],-1),
  ([2,2,2,4,4,5,5,5,6,6,7,8],-1),
  ([2,2,2,4,4,5,5,5,6,6,7,9],-1),
  ([2,2,2,4,4,5,5,5,6,6,9,9],1),
  ([2,2,2,4,4,5,5,5,6,7,8,8],-1),
  ([2,2,2,4,4,5,5,5,6,7,8,9],-2),
  ([2,2,2,4,4,5,5,5,6,7,9,9],-1),
  ([2,2,2,4,4,5,5,5,6,8,8,8],-1),
  ([2,2,2,4,4,5,5,5,6,8,8,9],-1),
  ([2,2,2,4,4,5,5,5,7,8,8,9],-1),
  ([2,2,2,4,4,5,5,5,7,8,9,9],-1),
  ([2,2,2,4,4,5,5,5,8,8,8,9],-1),
  ([2,2,2,4,4,5,5,6,6,7,8,8],-1),
  ([2,2,2,4,4,5,5,6,6,7,8,9],-2),
  ([2,2,2,4,4,5,5,6,6,7,9,9],-3),
  ([2,2,2,4,4,5,5,6,6,8,8,8],-2),
  ([2,2,2,4,4,5,5,6,6,8,8,9],-2),
  ([2,2,2,4,4,5,5,6,6,8,9,9],-2),
  ([2,2,2,4,4,5,5,6,6,9,9,9],1),
  ([2,2,2,4,4,5,5,6,7,8,8,8],1),
  ([2,2,2,4,4,5,5,6,7,8,8,9],-1),
  ([2,2,2,4,4,5,5,6,7,8,9,9],-3),
  ([2,2,2,4,4,5,5,6,7,9,9,9],-1),
  ([2,2,2,4,4,5,5,6,8,8,8,9],-3),
  ([2,2,2,4,4,5,5,6,8,8,9,9],-3),
  ([2,2,2,4,4,5,5,7,8,8,8,9],1),
  ([2,2,2,4,4,5,5,7,8,8,9,9],-2),
  ([2,2,2,4,4,5,5,7,8,9,9,9],-1),
  ([2,2,2,4,4,5,5,8,8,8,9,9],-3),
  ([2,2,2,4,4,5,6,6,7,8,8,8],1),
  ([2,2,2,4,4,5,6,6,7,9,9,9],-1),
  ([2,2,2,4,4,5,6,6,8,8,8,8],-1),
  ([2,2,2,4,4,5,6,6,8,8,8,9],-2),
  ([2,2,2,4,4,5,6,6,8,8,9,9],-2),
  ([2,2,2,4,4,5,6,7,8,8,8,9],1),
  ([2,2,2,4,4,5,6,7,8,9,9,9],-1),
  ([2,2,2,4,4,5,6,8,8,8,8,9],-2),
  ([2,2,2,4,4,5,6,8,8,8,9,9],-3),
  ([2,2,2,4,4,5,6,8,8,9,9,9],-1),
  ([2,2,2,4,4,5,7,8,8,8,9,9],1),
  ([2,2,2,4,4,5,7,8,8,9,9,9],-1),
  ([2,2,2,4,4,5,8,8,8,8,9,9],-2),
  ([2,2,2,4,4,5,8,8,8,9,9,9],-1),
  ([2,2,2,4,4,6,6,8,8,8,8,9],-1),
  ([2,2,2,4,4,6,6,8,8,8,9,9],-2),
  ([2,2,2,4,4,6,8,8,8,8,9,9],-1),
  ([2,2,2,4,4,6,8,8,8,9,9,9],-1),
  ([2,2,2,4,4,8,8,8,8,9,9,9],-1),
  ([2,2,2,4,5,5,5,6,6,7,8,9],-1),
  ([2,2,2,4,5,5,5,6,6,7,9,9],-2),
  ([2,2,2,4,5,5,5,6,6,8,8,8],-1),
  ([2,2,2,4,5,5,5,6,6,8,8,9],-1),
  ([2,2,2,4,5,5,5,6,6,8,9,9],-1),
  ([2,2,2,4,5,5,5,6,6,9,9,9],1),
  ([2,2,2,4,5,5,5,6,7,8,8,8],1),
  ([2,2,2,4,5,5,5,6,7,8,9,9],-2),
  ([2,2,2,4,5,5,5,6,7,9,9,9],-1),
  ([2,2,2,4,5,5,5,6,8,8,8,9],-2),
  ([2,2,2,4,5,5,5,6,8,8,9,9],-2),
  ([2,2,2,4,5,5,5,7,8,8,8,9],1),
  ([2,2,2,4,5,5,5,7,8,8,9,9],-1),
  ([2,2,2,4,5,5,5,7,8,9,9,9],-1),
  ([2,2,2,4,5,5,5,8,8,8,9,9],-2),
  ([2,2,2,4,5,5,6,6,7,8,8,8],1),
  ([2,2,2,4,5,5,6,6,7,9,9,9],-2),
  ([2,2,2,4,5,5,6,6,8,8,8,8],-1),
  ([2,2,2,4,5,5,6,6,8,8,8,9],-3),
  ([2,2,2,4,5,5,6,6,8,8,9,9],-3),
  ([2,2,2,4,5,5,6,6,8,9,9,9],-1),
  ([2,2,2,4,5,5,6,7,8,8,8,9],2),
  ([2,2,2,4,5,5,6,7,8,8,9,9],1),
  ([2,2,2,4,5,5,6,7,8,9,9,9],-1),
  ([2,2,2,4,5,5,6,8,8,8,8,9],-2),
  ([2,2,2,4,5,5,6,8,8,8,9,9],-4),
  ([2,2,2,4,5,5,6,8,8,9,9,9],-2),
  ([2,2,2,4,5,5,7,8,8,8,9,9],2),
  ([2,2,2,4,5,5,7,8,8,9,9,9],-1),
  ([2,2,2,4,5,5,8,8,8,8,9,9],-2),
  ([2,2,2,4,5,5,8,8,8,9,9,9],-2),
  ([2,2,2,4,5,6,6,7,8,8,8,8],1),
  ([2,2,2,4,5,6,6,7,8,8,8,9],2),
  ([2,2,2,4,5,6,6,7,8,8,9,9],2),
  ([2,2,2,4,5,6,6,8,8,8,8,9],-2),
  ([2,2,2,4,5,6,6,8,8,8,9,9],-3),
  ([2,2,2,4,5,6,6,8,8,9,9,9],-1),
  ([2,2,2,4,5,6,7,8,8,8,8,9],2),
  ([2,2,2,4,5,6,7,8,8,8,9,9],3),
  ([2,2,2,4,5,6,7,8,8,9,9,9],1),
  ([2,2,2,4,5,6,8,8,8,8,9,9],-2),
  ([2,2,2,4,5,6,8,8,8,9,9,9],-2),
  ([2,2,2,4,5,7,8,8,8,8,9,9],2),
  ([2,2,2,4,5,7,8,8,8,9,9,9],1),
  ([2,2,2,4,5,8,8,8,8,9,9,9],-2),
  ([2,2,2,4,6,6,7,8,8,8,8,9],1),
  ([2,2,2,4,6,6,7,8,8,8,9,9],2),
  ([2,2,2,4,6,6,8,8,8,8,9,9],1),
  ([2,2,2,4,6,6,8,8,8,9,9,9],-1),
  ([2,2,2,4,6,7,8,8,8,8,9,9],1),
  ([2,2,2,4,6,7,8,8,8,9,9,9],1),
  ([2,2,2,4,7,8,8,8,8,9,9,9],1),
  ([2,2,2,5,5,5,6,6,8,8,8,8],-1),
  ([2,2,2,5,5,5,6,6,8,8,8,9],-1),
  ([2,2,2,5,5,5,6,6,8,8,9,9],-1),
  ([2,2,2,5,5,5,6,6,8,9,9,9],1),
  ([2,2,2,5,5,5,6,8,8,8,8,9],-2),
  ([2,2,2,5,5,5,6,8,8,8,9,9],-2),
  ([2,2,2,5,5,5,8,8,8,8,9,9],-2),
  ([2,2,2,5,5,6,6,7,8,8,8,8],1),
  ([2,2,2,5,5,6,6,7,8,8,8,9],1),
  ([2,2,2,5,5,6,6,7,8,8,9,9],1),
  ([2,2,2,5,5,6,6,7,8,9,9,9],-1),
  ([2,2,2,5,5,6,6,8,8,8,8,9],-2),
  ([2,2,2,5,5,6,6,8,8,8,9,9],-3),
  ([2,2,2,5,5,6,6,8,8,9,9,9],-1),
  ([2,2,2,5,5,6,7,8,8,8,8,9],2),
  ([2,2,2,5,5,6,7,8,8,8,9,9],2),
  ([2,2,2,5,5,6,8,8,8,8,9,9],-2),
  ([2,2,2,5,5,6,8,8,8,9,9,9],-2),
  ([2,2,2,5,5,7,8,8,8,8,9,9],2),
  ([2,2,2,5,5,8,8,8,8,9,9,9],-2),
  ([2,2,2,5,6,6,7,8,8,8,8,9],2),
  ([2,2,2,5,6,6,7,8,8,8,9,9],3),
  ([2,2,2,5,6,6,7,8,8,9,9,9],1),
  ([2,2,2,5,6,6,8,8,8,8,9,9],1),
  ([2,2,2,5,6,6,8,8,8,9,9,9],-1),
  ([2,2,2,5,6,7,8,8,8,8,9,9],2),
  ([2,2,2,5,6,7,8,8,8,9,9,9],2),
  ([2,2,2,5,7,8,8,8,8,9,9,9],2),
  ([2,2,2,6,6,7,8,8,8,8,9,9],-1),
  ([2,2,2,6,6,7,8,8,8,9,9,9],1),
  ([2,2,4,4,5,5,5,6,6,7,8,9],-1),
  ([2,2,4,4,5,5,5,6,6,7,9,9],-1),
  ([2,2,4,4,5,5,5,6,6,9,9,9],1),
  ([2,2,4,4,5,5,5,6,7,8,8,9],-1),
  ([2,2,4,4,5,5,5,6,7,8,9,9],-2),
  ([2,2,4,4,5,5,5,6,7,9,9,9],-1),
  ([2,2,4,4,5,5,5,6,8,8,8,9],-1),
  ([2,2,4,4,5,5,5,6,8,8,9,9],-1),
  ([2,2,4,4,5,5,5,7,8,8,9,9],-1),
  ([2,2,4,4,5,5,5,7,8,9,9,9],-1),
  ([2,2,4,4,5,5,5,8,8,8,9,9],-1),
  ([2,2,4,4,5,5,6,6,7,8,8,8],-1),
  ([2,2,4,4,5,5,6,6,7,8,8,9],-2),
  ([2,2,4,4,5,5,6,6,7,8,9,9],-2),
  ([2,2,4,4,5,5,6,6,7,9,9,9],-1),
  ([2,2,4,4,5,5,6,6,8,8,8,8],-1),
  ([2,2,4,4,5,5,6,6,8,8,8,9],-2),
  ([2,2,4,4,5,5,6,6,8,8,9,9],-2),
  ([2,2,4,4,5,5,6,7,8,8,8,9],-1),
  ([2,2,4,4,5,5,6,7,8,8,9,9],-2),
  ([2,2,4,4,5,5,6,7,8,9,9,9],-1),
  ([2,2,4,4,5,5,6,8,8,8,8,9],-2),
  ([2,2,4,4,5,5,6,8,8,8,9,9],-3),
  ([2,2,4,4,5,5,6,8,8,9,9,9],-1),
  ([2,2,4,4,5,5,7,8,8,8,9,9],-1),
  ([2,2,4,4,5,5,7,8,8,9,9,9],-1),
  ([2,2,4,4,5,5,8,8,8,8,9,9],-2),
  ([2,2,4,4,5,5,8,8,8,9,9,9],-1),
  ([2,2,4,4,5,6,6,8,8,8,8,9],-1),
  ([2,2,4,4,5,6,6,8,8,8,9,9],-2),
  ([2,2,4,4,5,6,8,8,8,8,9,9],-1),
  ([2,2,4,4,5,6,8,8,8,9,9,9],-1),
  ([2,2,4,4,5,8,8,8,8,9,9,9],-1),
  ([2,2,4,5,5,5,6,6,7,8,8,8],-1),
  ([2,2,4,5,5,5,6,6,7,8,8,9],-1),
  ([2,2,4,5,5,5,6,6,7,8,9,9],-1),
  ([2,2,4,5,5,5,6,6,8,8,8,8],-1),
  ([2,2,4,5,5,5,6,6,8,8,8,9],-1),
  ([2,2,4,5,5,5,6,6,8,8,9,9],-1),
  ([2,2,4,5,5,5,6,6,8,9,9,9],1),
  ([2,2,4,5,5,5,6,7,8,8,8,9],-1),
  ([2,2,4,5,5,5,6,7,8,8,9,9],-1),
  ([2,2,4,5,5,5,6,8,8,8,8,9],-2),
  ([2,2,4,5,5,5,6,8,8,8,9,9],-2),
  ([2,2,4,5,5,5,7,8,8,8,9,9],-1),
  ([2,2,4,5,5,5,8,8,8,8,9,9],-2),
  ([2,2,4,5,5,6,6,7,8,8,8,8],1),
  ([2,2,4,5,5,6,6,7,8,9,9,9],-2),
  ([2,2,4,5,5,6,6,8,8,8,8,9],-2),
  ([2,2,4,5,5,6,6,8,8,8,9,9],-3),
  ([2,2,4,5,5,6,6,8,8,9,9,9],-1),
  ([2,2,4,5,5,6,7,8,8,8,8,9],2),
  ([2,2,4,5,5,6,7,8,8,8,9,9],1),
  ([2,2,4,5,5,6,7,8,8,9,9,9],-1),
  ([2,2,4,5,5,6,8,8,8,8,9,9],-2),
  ([2,2,4,5,5,6,8,8,8,9,9,9],-2),
  ([2,2,4,5,5,7,8,8,8,8,9,9],2),
  ([2,2,4,5,5,7,8,8,8,9,9,9],-1),
  ([2,2,4,5,5,8,8,8,8,9,9,9],-2),
  ([2,2,4,5,6,6,7,8,8,8,8,9],1),
  ([2,2,4,5,6,6,7,8,8,8,9,9],2),
  ([2,2,4,5,6,6,8,8,8,8,9,9],1),
  ([2,2,4,5,6,6,8,8,8,9,9,9],-1),
  ([2,2,4,5,6,7,8,8,8,8,9,9],1),
  ([2,2,4,5,6,7,8,8,8,9,9,9],1),
  ([2,2,4,5,7,8,8,8,8,9,9,9],1),
  ([2,4,4,5,5,5,6,6,7,8,8,8],-1),
  ([2,4,4,5,5,5,6,6,7,8,8,9],-1),
  ([2,4,4,5,5,5,6,6,7,8,9,9],-1),
  ([2,4,4,5,5,5,6,6,7,9,9,9],1),
  ([2,4,4,5,5,5,6,6,8,8,8,8],-1),
  ([2,4,4,5,5,5,6,6,8,9,9,9],2),
  ([2,4,4,5,5,5,6,7,8,8,8,9],-2),
  ([2,4,4,5,5,5,6,7,8,8,9,9],-2),
  ([2,4,4,5,5,5,6,8,8,8,8,9],-2),
  ([2,4,4,5,5,5,6,8,8,8,9,9],-1),
  ([2,4,4,5,5,5,6,8,8,9,9,9],1),
  ([2,4,4,5,5,5,7,8,8,8,9,9],-2),
  ([2,4,4,5,5,5,8,8,8,8,9,9],-2),
  ([2,4,4,5,5,5,8,8,8,9,9,9],1),
  ([2,4,4,5,5,6,6,7,8,8,8,9],-2),
  ([2,4,4,5,5,6,6,7,8,8,9,9],-2),
  ([2,4,4,5,5,6,6,7,8,9,9,9],-2),
  ([2,4,4,5,5,6,6,8,8,8,8,9],-1),
  ([2,4,4,5,5,6,6,8,8,8,9,9],-2),
  ([2,4,4,5,5,6,7,8,8,8,9,9],-2),
  ([2,4,4,5,5,6,7,8,8,9,9,9],-2),
  ([2,4,4,5,5,6,8,8,8,8,9,9],-1),
  ([2,4,4,5,5,6,8,8,8,9,9,9],-1),
  ([2,4,4,5,5,7,8,8,8,9,9,9],-2),
  ([2,4,4,5,5,8,8,8,8,9,9,9],-1),
  ([2,4,5,5,5,6,6,7,8,8,8,9],-1),
  ([2,4,5,5,5,6,6,7,8,8,9,9],-1),
  ([2,4,5,5,5,6,6,7,8,9,9,9],-1),
  ([2,4,5,5,5,6,7,8,8,8,9,9],-1),
  ([2,4,5,5,5,6,7,8,8,9,9,9],-1),
  ([2,4,5,5,5,7,8,8,8,9,9,9],-1),
  ([2,4,5,5,6,6,7,8,8,8,8,9],-1),
  ([2,4,5,5,6,6,7,8,8,8,9,9],-1),
  ([2,4,5,5,6,6,7,8,8,9,9,9],-1),
  ([2,4,5,5,6,7,8,8,8,8,9,9],-1),
  ([2,4,5,5,6,7,8,8,8,9,9,9],-1),
  ([2,4,5,5,7,8,8,8,8,9,9,9],-1),
  ([2,4,5,6,6,7,8,8,8,8,9,9],1),
  ([2,4,5,6,6,7,8,8,8,9,9,9],-1),
  ([4,4,5,5,5,6,6,7,8,8,8,8],-1),
  ([4,4,5,5,5,6,6,7,8,8,8,9],-1),
  ([4,4,5,5,5,6,6,7,8,8,9,9],-1),
  ([4,4,5,5,5,6,6,7,8,9,9,9],1),
  ([4,4,5,5,5,6,6,8,8,8,8,9],1),
  ([4,4,5,5,5,6,6,8,8,8,9,9],1),
  ([4,4,5,5,5,6,6,8,8,9,9,9],1),
  ([4,4,5,5,5,6,7,8,8,8,8,9],-2),
  ([4,4,5,5,5,6,7,8,8,8,9,9],-2),
  ([4,4,5,5,5,6,8,8,8,8,9,9],1),
  ([4,4,5,5,5,6,8,8,8,9,9,9],1),
  ([4,4,5,5,5,7,8,8,8,8,9,9],-2),
  ([4,4,5,5,5,8,8,8,8,9,9,9],1),
  ([4,4,5,5,6,6,7,8,8,8,8,9],-2),
  ([4,4,5,5,6,6,7,8,8,8,9,9],-3),
  ([4,4,5,5,6,6,7,8,8,9,9,9],-1),
  ([4,4,5,5,6,6,8,8,8,8,9,9],-1),
  ([4,4,5,5,6,6,8,8,8,9,9,9],1),
  ([4,4,5,5,6,7,8,8,8,8,9,9],-2),
  ([4,4,5,5,6,7,8,8,8,9,9,9],-2),
  ([4,4,5,5,7,8,8,8,8,9,9,9],-2),
  ([4,4,5,6,6,7,8,8,8,8,9,9],1),
  ([4,4,5,6,6,7,8,8,8,9,9,9],-1),
  ([4,5,5,5,6,6,7,8,8,8,8,9],-1),
  ([4,5,5,5,6,6,7,8,8,8,9,9],-1),
  ([4,5,5,5,6,6,7,8,8,9,9,9],-1),
  ([4,5,5,5,6,7,8,8,8,8,9,9],-1),
  ([4,5,5,5,6,7,8,8,8,9,9,9],-1),
  ([4,5,5,5,7,8,8,8,8,9,9,9],-1),
  ([4,5,5,6,6,7,8,8,8,8,9,9],1),
  ([4,5,5,6,6,7,8,8,8,9,9,9],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep10 :
    sparseStep (10 : Fin 12) 5 smallSixP11 smallSixE11 = (smallSixP10, smallSixE10) := by
  decide +kernel

private def smallSixE9 : List (Fin 12 × Fin 12) :=
  [(2,4), (2,6), (2,5), (2,7), (4,6), (4,8), (4,5), (4,7), (5,6), (5,7), (6,8), (6,7), (7,8)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP9 : List (SparseTerm (Fin 12)) :=
  [([2,2,2,2,4,4,4,5,5,5,6,6,6],1),
  ([2,2,2,2,4,4,4,5,5,5,6,6,7],-2),
  ([2,2,2,2,4,4,4,5,5,5,6,6,8],-2),
  ([2,2,2,2,4,4,4,5,5,5,6,7,8],-2),
  ([2,2,2,2,4,4,4,5,5,5,6,8,8],-1),
  ([2,2,2,2,4,4,4,5,5,5,7,7,8],2),
  ([2,2,2,2,4,4,4,5,5,5,8,8,8],-1),
  ([2,2,2,2,4,4,4,5,5,6,6,6,7],-1),
  ([2,2,2,2,4,4,4,5,5,6,6,7,7],1),
  ([2,2,2,2,4,4,4,5,5,6,6,7,8],3),
  ([2,2,2,2,4,4,4,5,5,6,7,7,8],2),
  ([2,2,2,2,4,4,4,5,5,6,7,8,8],3),
  ([2,2,2,2,4,4,4,5,5,6,8,8,8],1),
  ([2,2,2,2,4,4,4,5,5,7,7,8,8],2),
  ([2,2,2,2,4,4,4,5,5,7,8,8,8],5),
  ([2,2,2,2,4,4,4,5,5,8,8,8,8],2),
  ([2,2,2,2,4,4,4,5,6,6,6,7,7],-1),
  ([2,2,2,2,4,4,4,5,6,6,6,7,8],-1),
  ([2,2,2,2,4,4,4,5,6,6,6,8,8],-1),
  ([2,2,2,2,4,4,4,5,6,6,7,7,8],-2),
  ([2,2,2,2,4,4,4,5,6,6,7,8,8],-1),
  ([2,2,2,2,4,4,4,5,6,6,8,8,8],-1),
  ([2,2,2,2,4,4,4,5,6,7,7,8,8],-2),
  ([2,2,2,2,4,4,4,5,6,7,8,8,8],-1),
  ([2,2,2,2,4,4,4,5,6,8,8,8,8],-2),
  ([2,2,2,2,4,4,4,5,7,7,8,8,8],-2),
  ([2,2,2,2,4,4,4,5,7,8,8,8,8],-2),
  ([2,2,2,2,4,4,4,5,8,8,8,8,8],-3),
  ([2,2,2,2,4,4,4,6,6,6,8,8,8],-1),
  ([2,2,2,2,4,4,4,7,8,8,8,8,8],-1),
  ([2,2,2,2,4,4,5,5,5,6,6,6,7],2),
  ([2,2,2,2,4,4,5,5,5,6,6,6,8],3),
  ([2,2,2,2,4,4,5,5,5,6,6,7,7],-1),
  ([2,2,2,2,4,4,5,5,5,6,6,7,8],-2),
  ([2,2,2,2,4,4,5,5,5,6,6,8,8],1),
  ([2,2,2,2,4,4,5,5,5,6,8,8,8],1),
  ([2,2,2,2,4,4,5,5,5,8,8,8,8],1),
  ([2,2,2,2,4,4,5,5,6,6,6,7,7],-4),
  ([2,2,2,2,4,4,5,5,6,6,6,7,8],-6),
  ([2,2,2,2,4,4,5,5,6,6,6,8,8],-3),
  ([2,2,2,2,4,4,5,5,6,6,7,7,8],-1),
  ([2,2,2,2,4,4,5,5,6,6,7,8,8],-3),
  ([2,2,2,2,4,4,5,5,6,6,8,8,8],-5),
  ([2,2,2,2,4,4,5,5,6,7,8,8,8],-1),
  ([2,2,2,2,4,4,5,5,6,8,8,8,8],-3),
  ([2,2,2,2,4,4,5,5,7,8,8,8,8],-1),
  ([2,2,2,2,4,4,5,5,8,8,8,8,8],-4),
  ([2,2,2,2,4,4,5,6,6,6,7,7,8],-1),
  ([2,2,2,2,4,4,5,6,6,6,7,8,8],-1),
  ([2,2,2,2,4,4,5,6,6,6,8,8,8],-3),
  ([2,2,2,2,4,4,5,6,6,7,7,8,8],-1),
  ([2,2,2,2,4,4,5,6,6,7,8,8,8],2),
  ([2,2,2,2,4,4,5,6,6,8,8,8,8],-2),
  ([2,2,2,2,4,4,5,6,8,8,8,8,8],-3),
  ([2,2,2,2,4,4,5,7,7,8,8,8,8],-1),
  ([2,2,2,2,4,4,5,7,8,8,8,8,8],-1),
  ([2,2,2,2,4,4,6,6,6,7,8,8,8],-1),
  ([2,2,2,2,4,4,6,6,6,8,8,8,8],-1),
  ([2,2,2,2,4,4,6,6,7,8,8,8,8],-1),
  ([2,2,2,2,4,4,6,7,8,8,8,8,8],-1),
  ([2,2,2,2,4,4,7,7,8,8,8,8,8],1),
  ([2,2,2,2,4,5,5,5,6,6,6,7,7],-1),
  ([2,2,2,2,4,5,5,5,6,6,6,7,8],1),
  ([2,2,2,2,4,5,5,5,6,6,6,8,8],-1),
  ([2,2,2,2,4,5,5,5,6,6,7,8,8],2),
  ([2,2,2,2,4,5,5,5,6,6,8,8,8],-1),
  ([2,2,2,2,4,5,5,5,6,7,8,8,8],2),
  ([2,2,2,2,4,5,5,5,7,8,8,8,8],2),
  ([2,2,2,2,4,5,5,6,6,6,7,7,8],-4),
  ([2,2,2,2,4,5,5,6,6,6,7,8,8],-4),
  ([2,2,2,2,4,5,5,6,6,6,8,8,8],-1),
  ([2,2,2,2,4,5,5,6,6,7,7,8,8],-2),
  ([2,2,2,2,4,5,5,6,6,7,8,8,8],-3),
  ([2,2,2,2,4,5,5,6,7,7,8,8,8],-2),
  ([2,2,2,2,4,5,5,6,7,8,8,8,8],-5),
  ([2,2,2,2,4,5,5,6,8,8,8,8,8],-3),
  ([2,2,2,2,4,5,5,7,7,8,8,8,8],-2),
  ([2,2,2,2,4,5,5,7,8,8,8,8,8],-7),
  ([2,2,2,2,4,5,6,6,6,7,7,8,8],2),
  ([2,2,2,2,4,5,6,6,6,7,8,8,8],-4),
  ([2,2,2,2,4,5,6,6,6,8,8,8,8],-3),
  ([2,2,2,2,4,5,6,6,7,7,8,8,8],4),
  ([2,2,2,2,4,5,6,6,7,8,8,8,8],-2),
  ([2,2,2,2,4,5,6,6,8,8,8,8,8],-2),
  ([2,2,2,2,4,5,6,7,7,8,8,8,8],4),
  ([2,2,2,2,4,5,7,7,8,8,8,8,8],5),
  ([2,2,2,2,4,6,6,6,7,7,8,8,8],2),
  ([2,2,2,2,4,6,6,6,7,8,8,8,8],2),
  ([2,2,2,2,4,6,6,6,8,8,8,8,8],2),
  ([2,2,2,2,4,6,6,7,7,8,8,8,8],1),
  ([2,2,2,2,4,6,7,7,8,8,8,8,8],1),
  ([2,2,2,2,5,5,5,6,6,6,7,8,8],-1),
  ([2,2,2,2,5,5,5,6,6,7,8,8,8],-1),
  ([2,2,2,2,5,5,5,6,6,8,8,8,8],-1),
  ([2,2,2,2,5,5,5,6,7,8,8,8,8],-1),
  ([2,2,2,2,5,5,5,6,8,8,8,8,8],-1),
  ([2,2,2,2,5,5,5,7,8,8,8,8,8],-1),
  ([2,2,2,2,5,5,6,6,6,7,7,8,8],1),
  ([2,2,2,2,5,5,6,6,6,7,8,8,8],-1),
  ([2,2,2,2,5,5,6,6,6,8,8,8,8],-3),
  ([2,2,2,2,5,5,6,6,7,7,8,8,8],1),
  ([2,2,2,2,5,5,6,6,7,8,8,8,8],1),
  ([2,2,2,2,5,5,6,7,7,8,8,8,8],1),
  ([2,2,2,2,5,5,6,7,8,8,8,8,8],1),
  ([2,2,2,2,5,5,7,7,8,8,8,8,8],1),
  ([2,2,2,2,5,6,6,6,7,7,8,8,8],1),
  ([2,2,2,2,5,6,6,6,7,8,8,8,8],4),
  ([2,2,2,2,5,6,6,6,8,8,8,8,8],2),
  ([2,2,2,2,6,6,6,7,7,8,8,8,8],-1),
  ([2,2,2,2,6,6,6,7,8,8,8,8,8],-2),
  ([2,2,2,4,4,4,5,5,5,6,6,6,7],-2),
  ([2,2,2,4,4,4,5,5,5,6,6,6,8],-1),
  ([2,2,2,4,4,4,5,5,5,6,6,7,8],-2),
  ([2,2,2,4,4,4,5,5,5,6,6,8,8],-1),
  ([2,2,2,4,4,4,5,5,5,6,7,8,8],-2),
  ([2,2,2,4,4,4,5,5,5,6,8,8,8],-1),
  ([2,2,2,4,4,4,5,5,5,7,8,8,8],-2),
  ([2,2,2,4,4,4,5,5,5,8,8,8,8],-1),
  ([2,2,2,4,4,4,5,5,6,6,6,7,7],3),
  ([2,2,2,4,4,4,5,5,6,6,6,7,8],4),
  ([2,2,2,4,4,4,5,5,6,6,7,7,8],3),
  ([2,2,2,4,4,4,5,5,6,6,7,8,8],4),
  ([2,2,2,4,4,4,5,5,6,7,7,8,8],3),
  ([2,2,2,4,4,4,5,5,6,7,8,8,8],4),
  ([2,2,2,4,4,4,5,5,7,7,8,8,8],3),
  ([2,2,2,4,4,4,5,5,7,8,8,8,8],4),
  ([2,2,2,4,4,4,5,6,6,6,7,7,8],-1),
  ([2,2,2,4,4,4,5,6,6,6,7,8,8],2),
  ([2,2,2,4,4,4,5,6,6,7,7,8,8],-1),
  ([2,2,2,4,4,4,5,6,6,7,8,8,8],2),
  ([2,2,2,4,4,4,5,6,7,7,8,8,8],-1),
  ([2,2,2,4,4,4,5,6,7,8,8,8,8],2),
  ([2,2,2,4,4,4,5,7,7,8,8,8,8],-1),
  ([2,2,2,4,4,4,5,7,8,8,8,8,8],2),
  ([2,2,2,4,4,4,6,6,6,7,8,8,8],2),
  ([2,2,2,4,4,4,6,6,6,8,8,8,8],1),
  ([2,2,2,4,4,4,6,6,7,8,8,8,8],1),
  ([2,2,2,4,4,5,5,5,6,6,6,7,7],1),
  ([2,2,2,4,4,5,5,5,6,6,6,7,8],2),
  ([2,2,2,4,4,5,5,5,6,6,7,7,8],1),
  ([2,2,2,4,4,5,5,5,6,6,7,8,8],2),
  ([2,2,2,4,4,5,5,5,6,7,7,8,8],1),
  ([2,2,2,4,4,5,5,5,6,7,8,8,8],2),
  ([2,2,2,4,4,5,5,5,7,7,8,8,8],1),
  ([2,2,2,4,4,5,5,5,7,8,8,8,8],2),
  ([2,2,2,4,4,5,5,6,6,6,7,7,8],-1),
  ([2,2,2,4,4,5,5,6,6,6,7,8,8],1),
  ([2,2,2,4,4,5,5,6,6,7,7,8,8],-1),
  ([2,2,2,4,4,5,5,6,6,7,8,8,8],1),
  ([2,2,2,4,4,5,5,6,6,8,8,8,8],-1),
  ([2,2,2,4,4,5,5,6,7,7,8,8,8],-1),
  ([2,2,2,4,4,5,5,6,7,8,8,8,8],2),
  ([2,2,2,4,4,5,5,7,7,8,8,8,8],-1),
  ([2,2,2,4,4,5,5,7,8,8,8,8,8],2),
  ([2,2,2,4,4,5,6,6,6,7,7,8,8],-2),
  ([2,2,2,4,4,5,6,6,6,7,8,8,8],1),
  ([2,2,2,4,4,5,6,6,7,7,8,8,8],-2),
  ([2,2,2,4,4,5,6,6,7,8,8,8,8],1),
  ([2,2,2,4,4,5,6,6,8,8,8,8,8],-1),
  ([2,2,2,4,4,5,6,7,7,8,8,8,8],-2),
  ([2,2,2,4,4,5,7,7,8,8,8,8,8],-2),
  ([2,2,2,4,4,6,6,6,7,7,8,8,8],-2),
  ([2,2,2,4,4,6,6,6,7,8,8,8,8],-2),
  ([2,2,2,4,4,6,6,6,8,8,8,8,8],-2),
  ([2,2,2,4,4,6,6,7,7,8,8,8,8],-1),
  ([2,2,2,4,4,6,6,7,8,8,8,8,8],-1),
  ([2,2,2,4,5,5,5,6,6,6,7,7,8],1),
  ([2,2,2,4,5,5,5,6,6,6,7,8,8],1),
  ([2,2,2,4,5,5,5,6,6,7,7,8,8],1),
  ([2,2,2,4,5,5,5,6,6,7,8,8,8],1),
  ([2,2,2,4,5,5,5,6,6,8,8,8,8],-1),
  ([2,2,2,4,5,5,5,6,7,7,8,8,8],1),
  ([2,2,2,4,5,5,5,6,7,8,8,8,8],2),
  ([2,2,2,4,5,5,5,7,7,8,8,8,8],1),
  ([2,2,2,4,5,5,5,7,8,8,8,8,8],2),
  ([2,2,2,4,5,5,6,6,6,7,7,8,8],-2),
  ([2,2,2,4,5,5,6,6,6,7,8,8,8],1),
  ([2,2,2,4,5,5,6,6,6,8,8,8,8],-1),
  ([2,2,2,4,5,5,6,6,7,7,8,8,8],-2),
  ([2,2,2,4,5,5,6,6,7,8,8,8,8],2),
  ([2,2,2,4,5,5,6,6,8,8,8,8,8],-1),
  ([2,2,2,4,5,5,6,7,7,8,8,8,8],-2),
  ([2,2,2,4,5,5,7,7,8,8,8,8,8],-2),
  ([2,2,2,4,5,6,6,6,7,7,8,8,8],-2),
  ([2,2,2,4,5,6,6,6,7,8,8,8,8],-1),
  ([2,2,2,4,5,6,6,6,8,8,8,8,8],-3),
  ([2,2,2,4,5,6,6,7,7,8,8,8,8],-1),
  ([2,2,2,4,6,6,6,7,7,8,8,8,8],1),
  ([2,2,2,4,6,6,6,7,8,8,8,8,8],1),
  ([2,2,2,4,6,6,7,7,8,8,8,8,8],1),
  ([2,2,2,5,5,5,6,6,8,8,8,8,8],-1),
  ([2,2,2,5,5,6,6,6,7,8,8,8,8],1),
  ([2,2,2,5,5,6,6,6,8,8,8,8,8],-2),
  ([2,2,2,5,5,6,6,7,8,8,8,8,8],1),
  ([2,2,2,5,6,6,6,7,7,8,8,8,8],-1),
  ([2,2,2,5,6,6,6,7,8,8,8,8,8],1),
  ([2,2,2,6,6,6,7,7,8,8,8,8,8],1),
  ([2,2,4,4,4,5,5,5,6,6,6,7,7],1),
  ([2,2,4,4,4,5,5,5,6,6,6,7,8],1),
  ([2,2,4,4,4,5,5,5,6,6,7,7,8],1),
  ([2,2,4,4,4,5,5,5,6,6,7,8,8],1),
  ([2,2,4,4,4,5,5,5,6,7,7,8,8],1),
  ([2,2,4,4,4,5,5,5,6,7,8,8,8],1),
  ([2,2,4,4,4,5,5,5,7,7,8,8,8],1),
  ([2,2,4,4,4,5,5,5,7,8,8,8,8],1),
  ([2,2,4,4,4,5,5,6,6,6,7,7,8],1),
  ([2,2,4,4,4,5,5,6,6,6,7,8,8],2),
  ([2,2,4,4,4,5,5,6,6,7,7,8,8],1),
  ([2,2,4,4,4,5,5,6,6,7,8,8,8],2),
  ([2,2,4,4,4,5,5,6,7,7,8,8,8],1),
  ([2,2,4,4,4,5,5,6,7,8,8,8,8],2),
  ([2,2,4,4,4,5,5,7,7,8,8,8,8],1),
  ([2,2,4,4,4,5,5,7,8,8,8,8,8],2),
  ([2,2,4,4,4,5,6,6,6,7,8,8,8],2),
  ([2,2,4,4,4,5,6,6,6,8,8,8,8],1),
  ([2,2,4,4,4,5,6,6,7,8,8,8,8],1),
  ([2,2,4,4,5,5,5,6,6,6,7,7,8],1),
  ([2,2,4,4,5,5,5,6,6,6,7,8,8],1),
  ([2,2,4,4,5,5,5,6,6,7,7,8,8],1),
  ([2,2,4,4,5,5,5,6,6,7,8,8,8],1),
  ([2,2,4,4,5,5,5,6,6,8,8,8,8],-1),
  ([2,2,4,4,5,5,5,6,7,7,8,8,8],1),
  ([2,2,4,4,5,5,5,6,7,8,8,8,8],2),
  ([2,2,4,4,5,5,5,7,7,8,8,8,8],1),
  ([2,2,4,4,5,5,5,7,8,8,8,8,8],2),
  ([2,2,4,4,5,5,6,6,6,7,7,8,8],-2),
  ([2,2,4,4,5,5,6,6,6,7,8,8,8],1),
  ([2,2,4,4,5,5,6,6,7,7,8,8,8],-2),
  ([2,2,4,4,5,5,6,6,7,8,8,8,8],1),
  ([2,2,4,4,5,5,6,6,8,8,8,8,8],-1),
  ([2,2,4,4,5,5,6,7,7,8,8,8,8],-2),
  ([2,2,4,4,5,5,7,7,8,8,8,8,8],-2),
  ([2,2,4,4,5,6,6,6,7,7,8,8,8],-2),
  ([2,2,4,4,5,6,6,6,7,8,8,8,8],-2),
  ([2,2,4,4,5,6,6,6,8,8,8,8,8],-2),
  ([2,2,4,4,5,6,6,7,7,8,8,8,8],-1),
  ([2,2,4,4,5,6,6,7,8,8,8,8,8],-1),
  ([2,2,4,5,5,5,6,6,8,8,8,8,8],-1),
  ([2,2,4,5,5,6,6,6,8,8,8,8,8],-2),
  ([2,2,4,5,5,6,6,7,8,8,8,8,8],1),
  ([2,2,4,5,6,6,6,7,7,8,8,8,8],-1),
  ([2,4,4,4,5,5,5,6,6,6,7,7,8],2),
  ([2,4,4,4,5,5,5,6,6,6,7,8,8],2),
  ([2,4,4,4,5,5,5,6,6,7,7,8,8],2),
  ([2,4,4,4,5,5,5,6,6,7,8,8,8],2),
  ([2,4,4,4,5,5,5,6,7,7,8,8,8],2),
  ([2,4,4,4,5,5,5,6,7,8,8,8,8],2),
  ([2,4,4,4,5,5,5,7,7,8,8,8,8],2),
  ([2,4,4,4,5,5,5,7,8,8,8,8,8],2),
  ([2,4,4,4,5,5,6,6,6,7,8,8,8],2),
  ([2,4,4,4,5,5,6,6,6,8,8,8,8],1),
  ([2,4,4,4,5,5,6,6,7,8,8,8,8],1),
  ([2,4,4,5,5,5,6,6,6,8,8,8,8],1),
  ([2,4,4,5,5,5,6,6,7,8,8,8,8],-1),
  ([2,4,4,5,5,5,6,6,8,8,8,8,8],-1),
  ([2,4,4,5,5,6,6,6,7,8,8,8,8],-1),
  ([2,4,4,5,5,6,6,6,8,8,8,8,8],-1),
  ([2,4,4,5,6,6,6,7,7,8,8,8,8],-2),
  ([2,4,4,5,6,6,6,7,8,8,8,8,8],-1),
  ([2,4,4,5,6,6,7,7,8,8,8,8,8],-1),
  ([2,4,5,5,5,6,6,6,7,8,8,8,8],-1),
  ([2,4,5,5,6,6,6,7,8,8,8,8,8],-1),
  ([2,4,5,6,6,6,7,7,8,8,8,8,8],-1),
  ([4,4,4,5,5,5,6,6,6,7,7,8,8],2),
  ([4,4,4,5,5,5,6,6,7,7,8,8,8],2),
  ([4,4,4,5,5,5,6,7,7,8,8,8,8],2),
  ([4,4,4,5,5,5,7,7,8,8,8,8,8],2),
  ([4,4,4,5,5,6,6,6,7,7,8,8,8],2),
  ([4,4,4,5,5,6,6,6,7,8,8,8,8],3),
  ([4,4,4,5,5,6,6,6,8,8,8,8,8],1),
  ([4,4,4,5,5,6,6,7,7,8,8,8,8],1),
  ([4,4,4,5,5,6,6,7,8,8,8,8,8],1),
  ([4,4,4,5,6,6,6,7,7,8,8,8,8],-2),
  ([4,4,4,5,6,6,6,7,8,8,8,8,8],-1),
  ([4,4,4,5,6,6,7,7,8,8,8,8,8],-1),
  ([4,4,5,5,5,6,6,6,8,8,8,8,8],1),
  ([4,4,5,5,5,6,6,7,8,8,8,8,8],-1),
  ([4,4,5,5,6,6,6,7,7,8,8,8,8],-1),
  ([4,4,5,5,6,6,6,7,8,8,8,8,8],-2),
  ([4,4,5,5,6,6,7,7,8,8,8,8,8],-1),
  ([4,4,5,6,6,6,7,7,8,8,8,8,8],-1),
  ([4,5,5,5,6,6,6,7,8,8,8,8,8],-1),
  ([4,5,5,6,6,6,7,7,8,8,8,8,8],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep9 :
    sparseStep (9 : Fin 12) 3 smallSixP10 smallSixE10 = (smallSixP9, smallSixE9) := by
  decide +kernel

private def smallSixE8 : List (Fin 12 × Fin 12) :=
  [(2,4), (2,6), (2,5), (2,7), (4,6), (4,5), (4,7), (5,6), (5,7), (6,7)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP8 : List (SparseTerm (Fin 12)) :=
  [([2,2,2,2,4,4,4,4,5,5,5],-1),
  ([2,2,2,2,4,4,4,4,5,5,6],-1),
  ([2,2,2,2,4,4,4,4,5,5,7],3),
  ([2,2,2,2,4,4,4,4,5,6,6],1),
  ([2,2,2,2,4,4,4,4,6,6,6],-1),
  ([2,2,2,2,4,4,4,4,6,7,7],-1),
  ([2,2,2,2,4,4,4,5,5,5,7],-2),
  ([2,2,2,2,4,4,4,5,5,6,6],-1),
  ([2,2,2,2,4,4,4,5,5,7,7],4),
  ([2,2,2,2,4,4,4,5,6,6,6],-1),
  ([2,2,2,2,4,4,4,5,6,6,7],2),
  ([2,2,2,2,4,4,4,5,6,7,7],1),
  ([2,2,2,2,4,4,4,5,7,7,7],-1),
  ([2,2,2,2,4,4,4,6,7,7,7],1),
  ([2,2,2,2,4,4,5,5,5,6,6],-1),
  ([2,2,2,2,4,4,5,5,5,7,7],-2),
  ([2,2,2,2,4,4,5,5,6,6,6],-3),
  ([2,2,2,2,4,4,5,5,6,6,7],-1),
  ([2,2,2,2,4,4,5,5,6,7,7],-2),
  ([2,2,2,2,4,4,5,5,7,7,7],2),
  ([2,2,2,2,4,4,5,6,6,6,7],1),
  ([2,2,2,2,4,4,5,6,6,7,7],5),
  ([2,2,2,2,4,4,5,6,7,7,7],2),
  ([2,2,2,2,4,4,6,6,6,7,7],-1),
  ([2,2,2,2,4,5,5,5,6,6,6],1),
  ([2,2,2,2,4,5,5,5,6,6,7],-1),
  ([2,2,2,2,4,5,5,6,6,6,6],2),
  ([2,2,2,2,4,5,5,6,6,6,7],1),
  ([2,2,2,2,4,5,5,6,6,7,7],2),
  ([2,2,2,2,4,5,6,6,6,6,7],-3),
  ([2,2,2,2,4,5,6,6,6,7,7],-3),
  ([2,2,2,2,4,6,6,6,6,7,7],-1),
  ([2,2,2,2,4,6,6,6,7,7,7],2),
  ([2,2,2,2,5,5,5,6,6,6,7],1),
  ([2,2,2,2,5,5,6,6,6,6,7],2),
  ([2,2,2,2,5,5,6,6,6,7,7],-2),
  ([2,2,2,2,5,6,6,6,6,7,7],-3),
  ([2,2,2,2,5,6,6,6,7,7,7],1),
  ([2,2,2,2,6,6,6,6,7,7,7],1),
  ([2,2,2,4,4,4,4,5,5,5,7],-1),
  ([2,2,2,4,4,4,4,5,5,7,7],-1),
  ([2,2,2,4,4,4,4,5,7,7,7],1),
  ([2,2,2,4,4,4,4,6,6,6,6],-1),
  ([2,2,2,4,4,4,4,6,6,7,7],-1),
  ([2,2,2,4,4,4,5,5,5,7,7],-3),
  ([2,2,2,4,4,4,5,5,6,6,6],1),
  ([2,2,2,4,4,4,5,5,7,7,7],4),
  ([2,2,2,4,4,4,5,6,6,6,7],-1),
  ([2,2,2,4,4,4,5,6,6,7,7],-1),
  ([2,2,2,4,4,4,6,6,6,6,7],1),
  ([2,2,2,4,4,4,6,6,6,7,7],1),
  ([2,2,2,4,4,4,6,6,7,7,7],1),
  ([2,2,2,4,4,5,5,5,6,6,6],1),
  ([2,2,2,4,4,5,5,6,6,6,6],1),
  ([2,2,2,4,4,5,5,6,6,7,7],-3),
  ([2,2,2,4,4,5,6,6,6,6,7],-1),
  ([2,2,2,4,4,5,6,6,7,7,7],1),
  ([2,2,2,4,4,6,6,6,7,7,7],-1),
  ([2,2,2,4,5,5,5,6,6,7,7],-1),
  ([2,2,2,4,5,5,6,6,6,6,7],-1),
  ([2,2,2,4,5,5,6,6,6,7,7],-1),
  ([2,2,2,4,5,6,6,6,6,7,7],1),
  ([2,2,2,5,5,6,6,6,6,7,7],-1),
  ([2,2,2,5,6,6,6,6,7,7,7],1),
  ([2,2,4,4,4,4,5,5,7,7,7],-1),
  ([2,2,4,4,4,4,5,6,6,6,6],-1),
  ([2,2,4,4,4,4,5,6,6,7,7],-1),
  ([2,2,4,4,4,5,5,5,6,6,6],1),
  ([2,2,4,4,4,5,5,6,6,6,7],-1),
  ([2,2,4,4,4,5,5,6,6,7,7],-1),
  ([2,2,4,4,4,5,6,6,6,6,7],1),
  ([2,2,4,4,4,5,6,6,6,7,7],1),
  ([2,2,4,4,4,5,6,6,7,7,7],1),
  ([2,2,4,4,5,5,5,6,6,7,7],-1),
  ([2,2,4,4,5,5,6,6,6,6,7],-1),
  ([2,2,4,4,5,5,6,6,6,7,7],1),
  ([2,2,4,4,5,6,6,6,6,7,7],1),
  ([2,2,4,5,6,6,6,6,7,7,7],1),
  ([2,4,4,4,4,5,5,5,7,7,7],-2),
  ([2,4,4,4,4,5,5,6,6,6,6],-1),
  ([2,4,4,4,4,5,5,6,6,7,7],-1),
  ([2,4,4,4,5,5,5,6,6,6,6],-1),
  ([2,4,4,4,5,5,5,6,6,6,7],-1),
  ([2,4,4,4,5,5,5,6,6,7,7],1),
  ([2,4,4,4,5,5,6,6,6,6,7],1),
  ([2,4,4,4,5,5,6,6,6,7,7],2),
  ([2,4,4,4,5,6,6,6,6,7,7],1),
  ([2,4,4,4,5,6,6,6,7,7,7],1),
  ([2,4,4,5,5,5,6,6,6,7,7],2),
  ([2,4,4,5,6,6,6,6,7,7,7],1),
  ([2,4,5,5,5,6,6,6,6,7,7],1),
  ([4,4,4,4,5,5,6,6,6,6,7],-2),
  ([4,4,4,4,5,5,6,6,6,7,7],-1),
  ([4,4,4,4,5,5,6,6,7,7,7],-1),
  ([4,4,4,4,5,6,6,6,6,7,7],1),
  ([4,4,4,4,5,6,6,6,7,7,7],1),
  ([4,4,4,5,5,5,6,6,6,6,7],1),
  ([4,4,4,5,5,5,6,6,6,7,7],-1),
  ([4,4,4,5,5,6,6,6,6,7,7],-2),
  ([4,4,4,5,5,6,6,6,7,7,7],1),
  ([4,4,4,5,6,6,6,6,7,7,7],1),
  ([4,4,5,5,5,6,6,6,6,7,7],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep8 :
    sparseStep (8 : Fin 12) 5 smallSixP9 smallSixE9 = (smallSixP8, smallSixE8) := by
  decide +kernel

private def smallSixE7 : List (Fin 12 × Fin 12) :=
  [(2,4), (2,6), (2,5), (4,6), (4,5), (5,6)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP7 : List (SparseTerm (Fin 12)) :=
  [([2,2,2,2,2,4,4,4,4,4,5,5],3),
  ([2,2,2,2,2,4,4,4,4,4,5,6],1),
  ([2,2,2,2,2,4,4,4,4,4,6,6],1),
  ([2,2,2,2,2,4,4,4,4,5,5,5],-2),
  ([2,2,2,2,2,4,4,4,4,5,5,6],-2),
  ([2,2,2,2,2,4,4,4,4,5,6,6],2),
  ([2,2,2,2,2,4,4,4,4,6,6,6],1),
  ([2,2,2,2,2,4,4,4,6,6,6,6],1),
  ([2,2,2,2,2,4,4,5,5,5,5,6],2),
  ([2,2,2,2,2,4,4,5,5,5,6,6],-1),
  ([2,2,2,2,2,4,4,5,6,6,6,6],5),
  ([2,2,2,2,2,4,4,6,6,6,6,6],1),
  ([2,2,2,2,2,4,5,5,5,5,6,6],-1),
  ([2,2,2,2,2,4,5,5,6,6,6,6],7),
  ([2,2,2,2,2,4,5,6,6,6,6,6],2),
  ([2,2,2,2,2,5,5,5,5,6,6,6],1),
  ([2,2,2,2,2,5,5,5,6,6,6,6],5),
  ([2,2,2,2,2,5,5,6,6,6,6,6],5),
  ([2,2,2,2,4,4,4,4,4,5,5,5],4),
  ([2,2,2,2,4,4,4,4,4,5,5,6],6),
  ([2,2,2,2,4,4,4,4,4,5,6,6],1),
  ([2,2,2,2,4,4,4,4,4,6,6,6],2),
  ([2,2,2,2,4,4,4,4,5,5,5,5],1),
  ([2,2,2,2,4,4,4,4,5,5,5,6],6),
  ([2,2,2,2,4,4,4,4,5,5,6,6],3),
  ([2,2,2,2,4,4,4,4,5,6,6,6],4),
  ([2,2,2,2,4,4,4,4,6,6,6,6],2),
  ([2,2,2,2,4,4,4,5,5,5,5,6],3),
  ([2,2,2,2,4,4,4,5,5,5,6,6],6),
  ([2,2,2,2,4,4,4,5,5,6,6,6],5),
  ([2,2,2,2,4,4,4,6,6,6,6,6],1),
  ([2,2,2,2,4,4,5,5,5,5,6,6],1),
  ([2,2,2,2,4,4,5,5,5,6,6,6],4),
  ([2,2,2,2,4,4,5,6,6,6,6,6],-4),
  ([2,2,2,2,4,5,5,5,6,6,6,6],4),
  ([2,2,2,2,5,5,5,5,6,6,6,6],1),
  ([2,2,2,2,5,5,5,6,6,6,6,6],3),
  ([2,2,2,4,4,4,4,4,5,5,5,5],-1),
  ([2,2,2,4,4,4,4,4,5,5,5,6],-1),
  ([2,2,2,4,4,4,4,4,5,5,6,6],1),
  ([2,2,2,4,4,4,4,4,5,6,6,6],2),
  ([2,2,2,4,4,4,4,4,6,6,6,6],1),
  ([2,2,2,4,4,4,4,5,5,5,5,6],2),
  ([2,2,2,4,4,4,4,5,5,5,6,6],1),
  ([2,2,2,4,4,4,4,5,6,6,6,6],1),
  ([2,2,2,4,4,4,4,6,6,6,6,6],2),
  ([2,2,2,4,4,4,5,5,5,5,6,6],1),
  ([2,2,2,4,4,4,5,5,6,6,6,6],-8),
  ([2,2,2,4,4,5,5,5,5,6,6,6],1),
  ([2,2,2,4,4,5,5,5,6,6,6,6],-4),
  ([2,2,2,4,4,5,5,6,6,6,6,6],-5),
  ([2,2,4,4,4,4,4,5,5,5,5,6],-2),
  ([2,2,4,4,4,4,4,5,5,5,6,6],1),
  ([2,2,4,4,4,4,4,5,5,6,6,6],2),
  ([2,2,4,4,4,4,4,5,6,6,6,6],1),
  ([2,2,4,4,4,4,5,5,5,5,6,6],-1),
  ([2,2,4,4,4,4,5,5,5,6,6,6],-4),
  ([2,2,4,4,4,4,5,6,6,6,6,6],1),
  ([2,2,4,4,4,5,5,5,5,6,6,6],-4),
  ([2,2,4,4,4,5,5,5,6,6,6,6],-7),
  ([2,2,4,4,5,5,5,5,6,6,6,6],-3),
  ([2,2,4,4,5,5,5,6,6,6,6,6],-2),
  ([2,2,4,5,5,5,5,6,6,6,6,6],-1),
  ([2,4,4,4,4,4,5,5,5,6,6,6],1),
  ([2,4,4,4,4,4,5,6,6,6,6,6],-1),
  ([2,4,4,4,4,5,5,5,5,6,6,6],-1),
  ([2,4,4,4,4,5,5,5,6,6,6,6],4),
  ([2,4,4,4,4,5,5,6,6,6,6,6],1),
  ([2,4,4,4,5,5,5,5,6,6,6,6],1),
  ([2,4,4,4,5,5,5,6,6,6,6,6],6),
  ([4,4,4,4,4,5,5,5,6,6,6,6],-1),
  ([4,4,4,4,4,5,5,6,6,6,6,6],-3),
  ([4,4,4,4,5,5,5,5,6,6,6,6],2),
  ([4,4,4,4,5,5,5,6,6,6,6,6],1),
  ([4,4,4,5,5,5,5,6,6,6,6,6],2)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep7 :
    sparseStep (7 : Fin 12) 3 smallSixP8 smallSixE8 = (smallSixP7, smallSixE7) := by
  decide +kernel

private def smallSixE5 : List (Fin 12 × Fin 12) :=
  [(2,4), (2,6), (4,6)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP5 : List (SparseTerm (Fin 12)) :=
  [([2,2,2,2,2,2,4,4,4,4,4,4],3),
  ([2,2,2,2,2,2,4,4,4,4,4,6],2),
  ([2,2,2,2,2,2,4,4,4,4,6,6],-4),
  ([2,2,2,2,2,2,4,4,4,6,6,6],1),
  ([2,2,2,2,2,2,4,4,6,6,6,6],2),
  ([2,2,2,2,2,2,4,6,6,6,6,6],5),
  ([2,2,2,2,2,2,6,6,6,6,6,6],5),
  ([2,2,2,2,2,4,4,4,4,4,4,6],4),
  ([2,2,2,2,2,4,4,4,4,4,6,6],-2),
  ([2,2,2,2,2,4,4,4,4,6,6,6],-3),
  ([2,2,2,2,2,4,4,4,6,6,6,6],-3),
  ([2,2,2,2,2,4,4,6,6,6,6,6],1),
  ([2,2,2,2,4,4,4,4,4,4,6,6],7),
  ([2,2,2,2,4,4,4,4,4,6,6,6],-2),
  ([2,2,2,2,4,4,4,4,6,6,6,6],-6),
  ([2,2,2,2,4,4,4,6,6,6,6,6],-4),
  ([2,2,2,2,4,4,6,6,6,6,6,6],-1),
  ([2,2,2,4,4,4,4,4,6,6,6,6],3),
  ([2,2,2,4,4,4,4,6,6,6,6,6],-1),
  ([2,2,2,4,4,4,6,6,6,6,6,6],-3),
  ([2,2,4,4,4,4,4,6,6,6,6,6],-4),
  ([2,2,4,4,4,4,6,6,6,6,6,6],-6),
  ([2,4,4,4,4,4,4,6,6,6,6,6],-1),
  ([2,4,4,4,4,4,6,6,6,6,6,6],-2),
  ([4,4,4,4,4,4,6,6,6,6,6,6],-3)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep5 :
    sparseStep (5 : Fin 12) 3 smallSixP7 smallSixE7 = (smallSixP5, smallSixE5) := by
  decide +kernel

private def smallSixE6 : List (Fin 12 × Fin 12) :=
  [(2,4)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP6 : List (SparseTerm (Fin 12)) :=
  [([2,2,2,2,2,2,2,4,4],3),
  ([2,2,2,2,2,2,4,4,4],3),
  ([2,2,2,2,2,4,4,4,4],2),
  ([2,2,2,4,4,4,4,4,4],-7),
  ([2,2,4,4,4,4,4,4,4],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep6 :
    sparseStep (6 : Fin 12) 5 smallSixP5 smallSixE5 = (smallSixP6, smallSixE6) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP2 : List (SparseTerm (Fin 12)) :=
  [([4,4,4,4,4],-2)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep2 :
    sparseStep (2 : Fin 12) 5 smallSixP6 smallSixE6 = (smallSixP2, []) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSixP4 : List (SparseTerm (Fin 12)) :=
  [([],-2)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixStep4 :
    sparseStep (4 : Fin 12) 5 smallSixP2 [] = (smallSixP4, []) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSixCoeff :
    (differenceProduct (orderedPairs (cyclePairs 6 ++ oppositeSix))).coeff (Finsupp.equivFunOnFinite.symm shortSix) = -2 := by
  apply coefficient_from_sparse (ops := ([(1,2), (0,3), (3,3), (11,3), (10,5), (9,3), (8,5), (7,3), (5,3), (6,5), (2,5), (4,5)] : List (Fin 12 × ℕ)))
  · decide +kernel
  change sparseRun ([(1,2), (0,3), (3,3), (11,3), (10,5), (9,3), (8,5), (7,3), (5,3), (6,5), (2,5), (4,5)] : List (Fin 12 × ℕ)) [([],1)] (orderedPairs (cyclePairs 6 ++ oppositeSix)) = ([([],-2)], [])
  rw [sparseRun_cons_of_step _ smallSixStep1]
  rw [sparseRun_cons_of_step _ smallSixStep0]
  rw [sparseRun_cons_of_step _ smallSixStep3]
  rw [sparseRun_cons_of_step _ smallSixStep11]
  rw [sparseRun_cons_of_step _ smallSixStep10]
  rw [sparseRun_cons_of_step _ smallSixStep9]
  rw [sparseRun_cons_of_step _ smallSixStep8]
  rw [sparseRun_cons_of_step _ smallSixStep7]
  rw [sparseRun_cons_of_step _ smallSixStep5]
  rw [sparseRun_cons_of_step _ smallSixStep6]
  rw [sparseRun_cons_of_step _ smallSixStep2]
  rw [sparseRun_cons_of_step _ smallSixStep4]
  rfl

private def smallSevenE3 : List (Fin 14 × Fin 14) :=
  [(0,2), (0,4), (0,1), (0,5), (0,10), (0,12), (0,13), (1,2), (1,10), (1,12), (1,13), (2,4), (2,6), (2,5), (2,7), (2,12), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (6,8), (6,10), (6,7), (6,9), (6,11), (7,8), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (9,10), (9,11), (10,12), (10,11), (10,13), (11,12), (11,13), (12,13)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP3 : List (SparseTerm (Fin 14)) :=
  [([0,1,2,4],-1),
  ([0,1,2,5],-1),
  ([0,1,2,12],-1),
  ([0,1,4,5],-1),
  ([0,1,4,12],-1),
  ([0,1,5,12],-1),
  ([0,2,4,5],-1),
  ([0,2,4,12],-1),
  ([0,2,5,12],-1),
  ([0,4,5,12],-1),
  ([1,2,4,5],-1),
  ([1,2,4,12],-1),
  ([1,2,5,12],-1),
  ([1,4,5,12],-1),
  ([2,4,5,12],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep3 :
    sparseStep (3 : Fin 14) 2 [([],1)] (orderedPairs (cyclePairs 7)) = (smallSevenP3, smallSevenE3) := by
  decide +kernel

private def smallSevenE2 : List (Fin 14 × Fin 14) :=
  [(0,4), (0,1), (0,5), (0,10), (0,12), (0,13), (1,10), (1,12), (1,13), (4,6), (4,8), (4,5), (4,7), (4,9), (5,6), (5,7), (6,8), (6,10), (6,7), (6,9), (6,11), (7,8), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (9,10), (9,11), (10,12), (10,11), (10,13), (11,12), (11,13), (12,13)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP2 : List (SparseTerm (Fin 14)) :=
  [([0,0,1,1,4,4,5,5,6],1),
  ([0,0,1,1,4,4,5,5,7],1),
  ([0,0,1,1,4,4,5,5,12],1),
  ([0,0,1,1,4,4,5,6,12],1),
  ([0,0,1,1,4,4,5,7,12],1),
  ([0,0,1,1,4,4,5,12,12],1),
  ([0,0,1,1,4,4,6,12,12],1),
  ([0,0,1,1,4,4,7,12,12],1),
  ([0,0,1,1,4,5,5,6,12],1),
  ([0,0,1,1,4,5,5,7,12],1),
  ([0,0,1,1,4,5,5,12,12],1),
  ([0,0,1,1,4,5,6,12,12],1),
  ([0,0,1,1,4,5,7,12,12],1),
  ([0,0,1,1,5,5,6,12,12],1),
  ([0,0,1,1,5,5,7,12,12],1),
  ([0,0,1,4,4,5,5,6,12],1),
  ([0,0,1,4,4,5,5,7,12],1),
  ([0,0,1,4,4,5,5,12,12],1),
  ([0,0,1,4,4,5,6,12,12],1),
  ([0,0,1,4,4,5,7,12,12],1),
  ([0,0,1,4,5,5,6,12,12],1),
  ([0,0,1,4,5,5,7,12,12],1),
  ([0,0,4,4,5,5,6,12,12],1),
  ([0,0,4,4,5,5,7,12,12],1),
  ([0,1,1,4,4,5,5,6,12],1),
  ([0,1,1,4,4,5,5,7,12],1),
  ([0,1,1,4,4,5,5,12,12],1),
  ([0,1,1,4,4,5,6,12,12],1),
  ([0,1,1,4,4,5,7,12,12],1),
  ([0,1,1,4,5,5,6,12,12],1),
  ([0,1,1,4,5,5,7,12,12],1),
  ([0,1,4,4,5,5,6,12,12],1),
  ([0,1,4,4,5,5,7,12,12],1),
  ([1,1,4,4,5,5,6,12,12],1),
  ([1,1,4,4,5,5,7,12,12],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep2 :
    sparseStep (2 : Fin 14) 2 smallSevenP3 smallSevenE3 = (smallSevenP2, smallSevenE2) := by
  decide +kernel

private def smallSevenE5 : List (Fin 14 × Fin 14) :=
  [(0,4), (0,1), (0,10), (0,12), (0,13), (1,10), (1,12), (1,13), (4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (7,8), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (9,10), (9,11), (10,12), (10,11), (10,13), (11,12), (11,13), (12,13)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP5 : List (SparseTerm (Fin 14)) :=
  [([0,0,0,1,1,4,4,4,6,6],-1),
  ([0,0,0,1,1,4,4,4,6,7],-2),
  ([0,0,0,1,1,4,4,4,7,7],-1),
  ([0,0,0,1,1,4,4,4,12,12],1),
  ([0,0,0,1,1,4,4,6,6,7],-1),
  ([0,0,0,1,1,4,4,6,7,7],-1),
  ([0,0,0,1,1,4,4,6,7,12],-1),
  ([0,0,0,1,1,4,6,6,7,12],-1),
  ([0,0,0,1,1,4,6,7,7,12],-1),
  ([0,0,0,1,1,4,6,7,12,12],-1),
  ([0,0,0,1,1,6,6,7,12,12],-1),
  ([0,0,0,1,1,6,7,7,12,12],-1),
  ([0,0,0,1,4,4,4,6,6,12],-1),
  ([0,0,0,1,4,4,4,6,7,12],-2),
  ([0,0,0,1,4,4,4,7,7,12],-1),
  ([0,0,0,1,4,4,6,6,7,12],-1),
  ([0,0,0,1,4,4,6,7,7,12],-1),
  ([0,0,0,1,4,4,6,7,12,12],-1),
  ([0,0,0,1,4,6,6,7,12,12],-1),
  ([0,0,0,1,4,6,7,7,12,12],-1),
  ([0,0,0,4,4,4,6,6,12,12],-1),
  ([0,0,0,4,4,4,6,7,12,12],-2),
  ([0,0,0,4,4,4,7,7,12,12],-1),
  ([0,0,0,4,4,6,6,7,12,12],-1),
  ([0,0,0,4,4,6,7,7,12,12],-1),
  ([0,0,1,1,4,4,4,6,6,7],-1),
  ([0,0,1,1,4,4,4,6,7,7],-1),
  ([0,0,1,1,4,4,4,6,7,12],-1),
  ([0,0,1,1,4,4,6,6,7,12],-1),
  ([0,0,1,1,4,4,6,7,7,12],-1),
  ([0,0,1,1,4,4,6,7,12,12],-1),
  ([0,0,1,1,4,6,6,7,12,12],-1),
  ([0,0,1,1,4,6,7,7,12,12],-1),
  ([0,0,1,4,4,4,6,6,7,12],-1),
  ([0,0,1,4,4,4,6,7,7,12],-1),
  ([0,0,1,4,4,4,6,7,12,12],-1),
  ([0,0,1,4,4,6,6,7,12,12],-1),
  ([0,0,1,4,4,6,7,7,12,12],-1),
  ([0,0,4,4,4,6,6,7,12,12],-1),
  ([0,0,4,4,4,6,7,7,12,12],-1),
  ([0,1,1,4,4,4,6,6,7,12],-1),
  ([0,1,1,4,4,4,6,7,7,12],-1),
  ([0,1,1,4,4,4,6,7,12,12],-1),
  ([0,1,1,4,4,6,6,7,12,12],-1),
  ([0,1,1,4,4,6,7,7,12,12],-1),
  ([0,1,4,4,4,6,6,7,12,12],-1),
  ([0,1,4,4,4,6,7,7,12,12],-1),
  ([1,1,4,4,4,6,6,7,12,12],-1),
  ([1,1,4,4,4,6,7,7,12,12],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep5 :
    sparseStep (5 : Fin 14) 3 smallSevenP2 smallSevenE2 = (smallSevenP5, smallSevenE5) := by
  decide +kernel

private def smallSevenE1 : List (Fin 14 × Fin 14) :=
  [(0,4), (0,10), (0,12), (0,13), (4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (7,8), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (9,10), (9,11), (10,12), (10,11), (10,13), (11,12), (11,13), (12,13)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP1 : List (SparseTerm (Fin 14)) :=
  [([0,0,0,0,4,4,4,6,6,10,13],-1),
  ([0,0,0,0,4,4,4,6,7,10,13],-2),
  ([0,0,0,0,4,4,4,7,7,10,13],-1),
  ([0,0,0,0,4,4,4,10,12,12,12],1),
  ([0,0,0,0,4,4,4,10,12,12,13],1),
  ([0,0,0,0,4,4,4,12,12,12,13],1),
  ([0,0,0,0,4,4,6,6,7,10,13],-1),
  ([0,0,0,0,4,4,6,7,7,10,13],-1),
  ([0,0,0,0,4,4,6,7,10,12,13],-1),
  ([0,0,0,0,4,4,6,7,12,12,12],1),
  ([0,0,0,0,4,6,6,7,10,12,13],-1),
  ([0,0,0,0,4,6,6,7,12,12,12],1),
  ([0,0,0,0,4,6,7,7,10,12,13],-1),
  ([0,0,0,0,4,6,7,7,12,12,12],1),
  ([0,0,0,0,4,6,7,10,12,12,12],-1),
  ([0,0,0,0,4,6,7,10,12,12,13],-1),
  ([0,0,0,0,4,6,7,12,12,12,13],-1),
  ([0,0,0,0,6,6,7,10,12,12,12],-1),
  ([0,0,0,0,6,6,7,10,12,12,13],-1),
  ([0,0,0,0,6,6,7,12,12,12,13],-1),
  ([0,0,0,0,6,7,7,10,12,12,12],-1),
  ([0,0,0,0,6,7,7,10,12,12,13],-1),
  ([0,0,0,0,6,7,7,12,12,12,13],-1),
  ([0,0,0,4,4,4,6,6,7,10,13],-1),
  ([0,0,0,4,4,4,6,6,12,12,12],-1),
  ([0,0,0,4,4,4,6,7,7,10,13],-1),
  ([0,0,0,4,4,4,6,7,10,12,13],-1),
  ([0,0,0,4,4,4,6,7,12,12,12],-1),
  ([0,0,0,4,4,4,7,7,12,12,12],-1),
  ([0,0,0,4,4,4,10,12,12,12,13],1),
  ([0,0,0,4,4,6,6,7,10,12,13],-1),
  ([0,0,0,4,4,6,7,7,10,12,13],-1),
  ([0,0,0,4,4,6,7,10,12,12,13],-1),
  ([0,0,0,4,6,6,7,10,12,12,13],-1),
  ([0,0,0,4,6,7,7,10,12,12,13],-1),
  ([0,0,0,4,6,7,10,12,12,12,13],-1),
  ([0,0,0,6,6,7,10,12,12,12,13],-1),
  ([0,0,0,6,7,7,10,12,12,12,13],-1),
  ([0,0,4,4,4,6,6,7,10,12,13],-1),
  ([0,0,4,4,4,6,7,7,10,12,13],-1),
  ([0,0,4,4,4,6,7,10,12,12,13],-1),
  ([0,0,4,4,6,6,7,10,12,12,13],-1),
  ([0,0,4,4,6,7,7,10,12,12,13],-1),
  ([0,0,4,4,6,7,10,12,12,12,13],-1),
  ([0,0,4,6,6,7,10,12,12,12,13],-1),
  ([0,0,4,6,7,7,10,12,12,12,13],-1),
  ([0,4,4,4,6,6,7,10,12,12,13],-1),
  ([0,4,4,4,6,7,7,10,12,12,13],-1),
  ([0,4,4,4,6,7,10,12,12,12,13],-1),
  ([0,4,4,6,6,7,10,12,12,12,13],-1),
  ([0,4,4,6,7,7,10,12,12,12,13],-1),
  ([4,4,4,6,6,7,10,12,12,12,13],-1),
  ([4,4,4,6,7,7,10,12,12,12,13],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep1 :
    sparseStep (1 : Fin 14) 3 smallSevenP5 smallSevenE5 = (smallSevenP1, smallSevenE1) := by
  decide +kernel

private def smallSevenE0 : List (Fin 14 × Fin 14) :=
  [(4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (7,8), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (9,10), (9,11), (10,12), (10,11), (10,13), (11,12), (11,13), (12,13)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP0 : List (SparseTerm (Fin 14)) :=
  [([4,4,4,4,6,6,7,10,10,13,13],1),
  ([4,4,4,4,6,6,10,10,12,13,13],-1),
  ([4,4,4,4,6,6,10,12,12,12,12],1),
  ([4,4,4,4,6,6,10,12,12,12,13],1),
  ([4,4,4,4,6,6,12,12,12,12,13],1),
  ([4,4,4,4,6,7,7,10,10,13,13],1),
  ([4,4,4,4,6,7,10,10,12,13,13],-1),
  ([4,4,4,4,6,7,10,12,12,12,12],1),
  ([4,4,4,4,6,7,10,12,12,12,13],1),
  ([4,4,4,4,6,7,12,12,12,12,13],1),
  ([4,4,4,4,7,7,10,10,12,13,13],-1),
  ([4,4,4,4,7,7,10,12,12,12,12],1),
  ([4,4,4,4,7,7,10,12,12,12,13],1),
  ([4,4,4,4,7,7,12,12,12,12,13],1),
  ([4,4,4,6,6,10,12,12,12,12,13],1),
  ([4,4,4,6,7,10,12,12,12,12,13],2),
  ([4,4,4,7,7,10,12,12,12,12,13],1),
  ([4,4,4,10,10,12,12,12,12,13,13],-1),
  ([4,4,6,6,7,10,12,12,12,12,13],1),
  ([4,4,6,7,7,10,12,12,12,12,13],1),
  ([4,4,6,7,10,10,12,12,12,12,13],-1),
  ([4,4,6,7,10,12,12,12,12,13,13],-1),
  ([4,6,6,7,10,10,12,12,12,12,13],-1),
  ([4,6,6,7,10,12,12,12,12,13,13],-1),
  ([4,6,7,7,10,10,12,12,12,12,13],-1),
  ([4,6,7,7,10,12,12,12,12,13,13],-1),
  ([4,6,7,10,10,12,12,12,12,13,13],1),
  ([6,6,7,10,10,12,12,12,12,13,13],1),
  ([6,7,7,10,10,12,12,12,12,13,13],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep0 :
    sparseStep (0 : Fin 14) 4 smallSevenP1 smallSevenE1 = (smallSevenP0, smallSevenE0) := by
  decide +kernel

private def smallSevenE12 : List (Fin 14 × Fin 14) :=
  [(4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (7,8), (7,9), (8,10), (8,9), (8,11), (8,13), (9,10), (9,11), (10,11), (10,13), (11,13)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP12 : List (SparseTerm (Fin 14)) :=
  [([4,4,4,4,6,6,7,10,10,13,13],-1),
  ([4,4,4,4,6,6,10,10,10,13,13],-1),
  ([4,4,4,4,6,6,10,10,13,13,13],-1),
  ([4,4,4,4,6,7,7,10,10,13,13],-1),
  ([4,4,4,4,6,7,10,10,10,13,13],-1),
  ([4,4,4,4,6,7,10,10,13,13,13],-1),
  ([4,4,4,4,7,7,10,10,10,13,13],-1),
  ([4,4,4,4,7,7,10,10,13,13,13],-1),
  ([4,4,4,6,6,8,10,10,11,13,13],-1),
  ([4,4,4,6,7,8,10,10,11,13,13],-2),
  ([4,4,4,7,7,8,10,10,11,13,13],-1),
  ([4,4,4,8,10,10,10,11,13,13,13],1),
  ([4,4,6,6,7,8,10,10,11,13,13],-1),
  ([4,4,6,7,7,8,10,10,11,13,13],-1),
  ([4,4,6,7,8,10,10,10,11,13,13],1),
  ([4,4,6,7,8,10,10,11,13,13,13],1),
  ([4,6,6,7,8,10,10,10,11,13,13],1),
  ([4,6,6,7,8,10,10,11,13,13,13],1),
  ([4,6,7,7,8,10,10,10,11,13,13],1),
  ([4,6,7,7,8,10,10,11,13,13,13],1),
  ([4,6,7,8,10,10,10,11,13,13,13],-1),
  ([6,6,7,8,10,10,10,11,13,13,13],-1),
  ([6,7,7,8,10,10,10,11,13,13,13],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep12 :
    sparseStep (12 : Fin 14) 4 smallSevenP0 smallSevenE0 = (smallSevenP12, smallSevenE12) := by
  decide +kernel

private def smallSevenE13 : List (Fin 14 × Fin 14) :=
  [(4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (7,8), (7,9), (8,10), (8,9), (8,11), (9,10), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP13 : List (SparseTerm (Fin 14)) :=
  [([4,4,4,4,6,6,7,8,10,10,10],1),
  ([4,4,4,4,6,6,7,8,10,10,11],1),
  ([4,4,4,4,6,6,7,10,10,10,11],1),
  ([4,4,4,4,6,6,8,10,10,10,10],1),
  ([4,4,4,4,6,6,10,10,10,10,11],1),
  ([4,4,4,4,6,7,7,8,10,10,10],1),
  ([4,4,4,4,6,7,7,8,10,10,11],1),
  ([4,4,4,4,6,7,7,10,10,10,11],1),
  ([4,4,4,4,6,7,8,10,10,10,10],1),
  ([4,4,4,4,6,7,10,10,10,10,11],1),
  ([4,4,4,4,7,7,8,10,10,10,10],1),
  ([4,4,4,4,7,7,10,10,10,10,11],1),
  ([4,4,4,6,6,8,8,10,10,10,11],1),
  ([4,4,4,6,6,8,8,10,10,11,11],1),
  ([4,4,4,6,6,8,10,10,10,11,11],1),
  ([4,4,4,6,7,8,8,10,10,10,11],2),
  ([4,4,4,6,7,8,8,10,10,11,11],2),
  ([4,4,4,6,7,8,10,10,10,11,11],2),
  ([4,4,4,7,7,8,8,10,10,10,11],1),
  ([4,4,4,7,7,8,8,10,10,11,11],1),
  ([4,4,4,7,7,8,10,10,10,11,11],1),
  ([4,4,4,8,8,10,10,10,10,11,11],1),
  ([4,4,6,6,7,8,8,10,10,10,11],1),
  ([4,4,6,6,7,8,8,10,10,11,11],1),
  ([4,4,6,6,7,8,10,10,10,11,11],1),
  ([4,4,6,7,7,8,8,10,10,10,11],1),
  ([4,4,6,7,7,8,8,10,10,11,11],1),
  ([4,4,6,7,7,8,10,10,10,11,11],1),
  ([4,4,6,7,8,8,10,10,10,10,11],-1),
  ([4,4,6,7,8,10,10,10,10,11,11],-1),
  ([4,6,6,7,8,8,10,10,10,10,11],-1),
  ([4,6,6,7,8,10,10,10,10,11,11],-1),
  ([4,6,7,7,8,8,10,10,10,10,11],-1),
  ([4,6,7,7,8,10,10,10,10,11,11],-1),
  ([4,6,7,8,8,10,10,10,10,11,11],-1),
  ([6,6,7,8,8,10,10,10,10,11,11],-1),
  ([6,7,7,8,8,10,10,10,10,11,11],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep13 :
    sparseStep (13 : Fin 14) 3 smallSevenP12 smallSevenE12 = (smallSevenP13, smallSevenE13) := by
  decide +kernel

private def smallSevenE7 : List (Fin 14 × Fin 14) :=
  [(4,6), (4,8), (4,9), (6,8), (6,10), (6,9), (6,11), (8,10), (8,9), (8,11), (9,10), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP7 : List (SparseTerm (Fin 14)) :=
  [([4,4,4,4,4,6,6,6,8,10,10,10],1),
  ([4,4,4,4,4,6,6,6,8,10,10,11],1),
  ([4,4,4,4,4,6,6,6,10,10,10,11],1),
  ([4,4,4,4,4,6,8,8,9,10,10,10],-1),
  ([4,4,4,4,4,6,8,8,9,10,10,11],-1),
  ([4,4,4,4,4,6,8,9,10,10,10,11],-1),
  ([4,4,4,4,4,8,8,9,10,10,10,10],-1),
  ([4,4,4,4,4,8,9,10,10,10,10,11],-1),
  ([4,4,4,4,6,6,6,8,8,10,10,10],1),
  ([4,4,4,4,6,6,6,8,8,10,10,11],1),
  ([4,4,4,4,6,6,6,8,9,10,10,10],1),
  ([4,4,4,4,6,6,6,8,9,10,10,11],1),
  ([4,4,4,4,6,6,6,8,10,10,10,10],-1),
  ([4,4,4,4,6,6,6,8,10,10,10,11],1),
  ([4,4,4,4,6,6,6,9,10,10,10,11],1),
  ([4,4,4,4,6,6,6,10,10,10,10,11],-1),
  ([4,4,4,4,6,6,8,8,10,10,10,11],1),
  ([4,4,4,4,6,6,8,8,10,10,11,11],1),
  ([4,4,4,4,6,6,8,10,10,10,11,11],1),
  ([4,4,4,4,6,8,8,8,10,10,10,11],1),
  ([4,4,4,4,6,8,8,8,10,10,11,11],1),
  ([4,4,4,4,6,8,8,9,10,10,10,11],1),
  ([4,4,4,4,6,8,8,9,10,10,11,11],1),
  ([4,4,4,4,6,8,8,10,10,10,11,11],1),
  ([4,4,4,4,6,8,9,10,10,10,11,11],1),
  ([4,4,4,4,8,8,8,9,10,10,10,11],-1),
  ([4,4,4,4,8,8,8,9,10,10,11,11],-1),
  ([4,4,4,4,8,8,9,10,10,10,11,11],-1),
  ([4,4,4,4,8,8,10,10,10,10,11,11],-1),
  ([4,4,4,6,6,8,8,8,10,10,10,11],1),
  ([4,4,4,6,6,8,8,8,10,10,11,11],1),
  ([4,4,4,6,6,8,8,9,10,10,10,11],1),
  ([4,4,4,6,6,8,8,9,10,10,11,11],1),
  ([4,4,4,6,6,8,8,10,10,10,10,11],-1),
  ([4,4,4,6,6,8,8,10,10,10,11,11],1),
  ([4,4,4,6,6,8,9,10,10,10,11,11],1),
  ([4,4,4,6,6,8,10,10,10,10,11,11],-1),
  ([4,4,4,6,8,8,8,10,10,10,10,11],-1),
  ([4,4,4,6,8,8,9,10,10,10,10,11],-1),
  ([4,4,4,6,8,8,10,10,10,10,11,11],-2),
  ([4,4,4,6,8,9,10,10,10,10,11,11],-1),
  ([4,4,4,8,8,8,10,10,10,10,11,11],-1),
  ([4,4,4,8,8,9,10,10,10,10,11,11],-1),
  ([4,4,6,6,6,8,8,8,10,10,10,11],1),
  ([4,4,6,6,6,8,8,8,10,10,11,11],1),
  ([4,4,6,6,6,8,8,9,10,10,10,11],1),
  ([4,4,6,6,6,8,8,9,10,10,11,11],1),
  ([4,4,6,6,6,8,8,10,10,10,10,11],-1),
  ([4,4,6,6,6,8,8,10,10,10,11,11],1),
  ([4,4,6,6,6,8,9,10,10,10,11,11],1),
  ([4,4,6,6,6,8,10,10,10,10,11,11],-1),
  ([4,4,6,6,8,8,8,10,10,10,10,11],-1),
  ([4,4,6,6,8,8,9,10,10,10,10,11],-1),
  ([4,4,6,6,8,8,10,10,10,10,11,11],-2),
  ([4,4,6,6,8,9,10,10,10,10,11,11],-1),
  ([4,4,6,8,8,8,10,10,10,10,11,11],-1),
  ([4,4,6,8,8,9,10,10,10,10,11,11],-1),
  ([4,6,6,6,8,8,8,10,10,10,10,11],-1),
  ([4,6,6,6,8,8,9,10,10,10,10,11],-1),
  ([4,6,6,6,8,8,10,10,10,10,11,11],-2),
  ([4,6,6,6,8,9,10,10,10,10,11,11],-1),
  ([4,6,6,8,8,8,10,10,10,10,11,11],-1),
  ([4,6,6,8,8,9,10,10,10,10,11,11],-1),
  ([6,6,6,8,8,8,10,10,10,10,11,11],-1),
  ([6,6,6,8,8,9,10,10,10,10,11,11],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep7 :
    sparseStep (7 : Fin 14) 3 smallSevenP13 smallSevenE13 = (smallSevenP7, smallSevenE7) := by
  decide +kernel

private def smallSevenE4 : List (Fin 14 × Fin 14) :=
  [(6,8), (6,10), (6,9), (6,11), (8,10), (8,9), (8,11), (9,10), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP4 : List (SparseTerm (Fin 14)) :=
  [([6,6,6,6,8,8,8,10,10,10],1),
  ([6,6,6,6,8,8,8,10,10,11],1),
  ([6,6,6,6,8,8,9,10,10,10],1),
  ([6,6,6,6,8,8,9,10,10,11],1),
  ([6,6,6,6,8,8,10,10,10,10],-1),
  ([6,6,6,6,8,8,10,10,10,11],1),
  ([6,6,6,6,8,9,9,10,10,10],1),
  ([6,6,6,6,8,9,9,10,10,11],1),
  ([6,6,6,6,8,9,10,10,10,10],-1),
  ([6,6,6,6,8,9,10,10,10,11],1),
  ([6,6,6,6,8,10,10,10,10,11],-1),
  ([6,6,6,6,9,9,10,10,10,11],1),
  ([6,6,6,6,9,10,10,10,10,11],-1),
  ([6,6,6,8,8,8,9,10,10,10],1),
  ([6,6,6,8,8,8,9,10,10,11],1),
  ([6,6,6,8,8,8,10,10,10,11],1),
  ([6,6,6,8,8,8,10,10,11,11],1),
  ([6,6,6,8,8,9,9,10,10,10],1),
  ([6,6,6,8,8,9,9,10,10,11],1),
  ([6,6,6,8,8,9,10,10,10,10],-1),
  ([6,6,6,8,8,9,10,10,10,11],2),
  ([6,6,6,8,8,9,10,10,11,11],1),
  ([6,6,6,8,8,10,10,10,11,11],1),
  ([6,6,6,8,9,9,10,10,10,11],1),
  ([6,6,6,8,9,10,10,10,10,11],-1),
  ([6,6,6,8,9,10,10,10,11,11],1),
  ([6,6,8,8,8,9,9,10,10,10],1),
  ([6,6,8,8,8,9,9,10,10,11],1),
  ([6,6,8,8,8,9,10,10,10,11],1),
  ([6,6,8,8,8,9,10,10,11,11],1),
  ([6,6,8,8,8,10,10,10,10,11],1),
  ([6,6,8,8,9,9,10,10,10,11],1),
  ([6,6,8,8,9,10,10,10,10,11],1),
  ([6,6,8,8,9,10,10,10,11,11],1),
  ([6,6,8,8,10,10,10,10,11,11],1),
  ([6,6,8,9,10,10,10,10,11,11],1),
  ([6,8,8,8,8,10,10,10,10,11],1),
  ([6,8,8,8,9,9,10,10,10,10],1),
  ([6,8,8,8,9,10,10,10,10,11],2),
  ([6,8,8,8,10,10,10,10,11,11],1),
  ([6,8,8,9,9,10,10,10,10,11],2),
  ([6,8,8,9,10,10,10,10,11,11],2),
  ([6,8,9,9,10,10,10,10,11,11],1),
  ([8,8,8,8,9,9,10,10,10,11],-1),
  ([8,8,8,8,9,9,10,10,11,11],-1),
  ([8,8,8,8,10,10,10,10,11,11],1),
  ([8,8,8,9,9,10,10,10,11,11],-1),
  ([8,8,8,9,10,10,10,10,11,11],1),
  ([8,8,9,9,10,10,10,10,11,11],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep4 :
    sparseStep (4 : Fin 14) 5 smallSevenP7 smallSevenE7 = (smallSevenP4, smallSevenE4) := by
  decide +kernel

private def smallSevenE6 : List (Fin 14 × Fin 14) :=
  [(8,10), (8,9), (8,11), (9,10), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP6 : List (SparseTerm (Fin 14)) :=
  [([8,8,8,8,10,10,10,11,11],1),
  ([8,8,8,8,10,10,11,11,11],1),
  ([8,8,8,9,10,10,10,11,11],1),
  ([8,8,8,9,10,10,11,11,11],1),
  ([8,8,8,10,10,10,11,11,11],2),
  ([8,8,9,9,10,10,10,11,11],1),
  ([8,8,9,9,10,10,11,11,11],1),
  ([8,8,9,10,10,10,11,11,11],2),
  ([8,9,9,9,10,10,10,10,11],-1),
  ([8,9,9,9,10,10,10,11,11],-1),
  ([8,9,9,10,10,10,10,10,11],1),
  ([8,9,9,10,10,10,11,11,11],1),
  ([9,9,9,10,10,10,10,11,11],-1),
  ([9,9,10,10,10,10,10,11,11],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep6 :
    sparseStep (6 : Fin 14) 5 smallSevenP4 smallSevenE4 = (smallSevenP6, smallSevenE6) := by
  decide +kernel

private def smallSevenE8 : List (Fin 14 × Fin 14) :=
  [(9,10), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP8 : List (SparseTerm (Fin 14)) :=
  [([9,9,9,10,10,10,10,11],-1),
  ([9,9,9,10,10,10,11,11],-2),
  ([9,9,9,10,10,11,11,11],-1),
  ([9,9,10,10,10,10,10,11],1),
  ([9,9,10,10,10,11,11,11],-1),
  ([10,10,10,10,11,11,11,11],2)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep8 :
    sparseStep (8 : Fin 14) 4 smallSevenP6 smallSevenE6 = (smallSevenP8, smallSevenE8) := by
  decide +kernel

private def smallSevenE11 : List (Fin 14 × Fin 14) :=
  [(9,10)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP11 : List (SparseTerm (Fin 14)) :=
  [([9,9,9,9,10,10,10],1),
  ([9,9,10,10,10,10,10],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep11 :
    sparseStep (11 : Fin 14) 3 smallSevenP8 smallSevenE8 = (smallSevenP11, smallSevenE11) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP9 : List (SparseTerm (Fin 14)) :=
  [([10,10,10,10,10],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep9 :
    sparseStep (9 : Fin 14) 3 smallSevenP11 smallSevenE11 = (smallSevenP9, []) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallSevenP10 : List (SparseTerm (Fin 14)) :=
  [([],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenStep10 :
    sparseStep (10 : Fin 14) 5 smallSevenP9 [] = (smallSevenP10, []) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallSevenCoeff :
    (differenceProduct (orderedPairs (cyclePairs 7))).coeff (Finsupp.equivFunOnFinite.symm shortSeven) = 1 := by
  apply coefficient_from_sparse (ops := ([(3,2), (2,2), (5,3), (1,3), (0,4), (12,4), (13,3), (7,3), (4,5), (6,5), (8,4), (11,3), (9,3), (10,5)] : List (Fin 14 × ℕ)))
  · decide +kernel
  change sparseRun ([(3,2), (2,2), (5,3), (1,3), (0,4), (12,4), (13,3), (7,3), (4,5), (6,5), (8,4), (11,3), (9,3), (10,5)] : List (Fin 14 × ℕ)) [([],1)] (orderedPairs (cyclePairs 7)) = ([([],1)], [])
  rw [sparseRun_cons_of_step _ smallSevenStep3]
  rw [sparseRun_cons_of_step _ smallSevenStep2]
  rw [sparseRun_cons_of_step _ smallSevenStep5]
  rw [sparseRun_cons_of_step _ smallSevenStep1]
  rw [sparseRun_cons_of_step _ smallSevenStep0]
  rw [sparseRun_cons_of_step _ smallSevenStep12]
  rw [sparseRun_cons_of_step _ smallSevenStep13]
  rw [sparseRun_cons_of_step _ smallSevenStep7]
  rw [sparseRun_cons_of_step _ smallSevenStep4]
  rw [sparseRun_cons_of_step _ smallSevenStep6]
  rw [sparseRun_cons_of_step _ smallSevenStep8]
  rw [sparseRun_cons_of_step _ smallSevenStep11]
  rw [sparseRun_cons_of_step _ smallSevenStep9]
  rw [sparseRun_cons_of_step _ smallSevenStep10]
  rfl

private def smallEightE3 : List (Fin 16 × Fin 16) :=
  [(0,2), (0,4), (0,1), (0,5), (2,1), (2,4), (2,6), (2,5), (2,7), (4,6), (4,8), (4,5), (4,7), (4,9), (6,5), (5,7), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,0), (12,13), (12,15), (12,1), (14,13), (13,15), (14,0), (14,2), (14,15), (14,1), (0,15), (15,1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP3 : List (SparseTerm (Fin 16)) :=
  [([0,1,2,4],-1),
  ([0,1,2,5],-1),
  ([0,1,2,14],-1),
  ([0,1,4,5],-1),
  ([0,1,4,14],-1),
  ([0,1,5,14],-1),
  ([0,2,4,5],-1),
  ([0,2,4,14],-1),
  ([0,2,5,14],-1),
  ([0,4,5,14],-1),
  ([1,2,4,5],-1),
  ([1,2,4,14],-1),
  ([1,2,5,14],-1),
  ([1,4,5,14],-1),
  ([2,4,5,14],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep3 :
    sparseStep (3 : Fin 16) 2 [([],1)] (cyclePairs 8) = (smallEightP3, smallEightE3) := by
  decide +kernel

private def smallEightE2 : List (Fin 16 × Fin 16) :=
  [(0,4), (0,1), (0,5), (4,6), (4,8), (4,5), (4,7), (4,9), (6,5), (5,7), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,0), (12,13), (12,15), (12,1), (14,13), (13,15), (14,0), (14,15), (14,1), (0,15), (15,1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP2 : List (SparseTerm (Fin 16)) :=
  [([0,0,1,1,4,4,5,5,6],1),
  ([0,0,1,1,4,4,5,5,7],1),
  ([0,0,1,1,4,4,5,5,14],1),
  ([0,0,1,1,4,4,5,6,14],1),
  ([0,0,1,1,4,4,5,7,14],1),
  ([0,0,1,1,4,4,5,14,14],1),
  ([0,0,1,1,4,4,6,14,14],1),
  ([0,0,1,1,4,4,7,14,14],1),
  ([0,0,1,1,4,5,5,6,14],1),
  ([0,0,1,1,4,5,5,7,14],1),
  ([0,0,1,1,4,5,5,14,14],1),
  ([0,0,1,1,4,5,6,14,14],1),
  ([0,0,1,1,4,5,7,14,14],1),
  ([0,0,1,1,5,5,6,14,14],1),
  ([0,0,1,1,5,5,7,14,14],1),
  ([0,0,1,4,4,5,5,6,14],1),
  ([0,0,1,4,4,5,5,7,14],1),
  ([0,0,1,4,4,5,5,14,14],1),
  ([0,0,1,4,4,5,6,14,14],1),
  ([0,0,1,4,4,5,7,14,14],1),
  ([0,0,1,4,5,5,6,14,14],1),
  ([0,0,1,4,5,5,7,14,14],1),
  ([0,0,4,4,5,5,6,14,14],1),
  ([0,0,4,4,5,5,7,14,14],1),
  ([0,1,1,4,4,5,5,6,14],1),
  ([0,1,1,4,4,5,5,7,14],1),
  ([0,1,1,4,4,5,5,14,14],1),
  ([0,1,1,4,4,5,6,14,14],1),
  ([0,1,1,4,4,5,7,14,14],1),
  ([0,1,1,4,5,5,6,14,14],1),
  ([0,1,1,4,5,5,7,14,14],1),
  ([0,1,4,4,5,5,6,14,14],1),
  ([0,1,4,4,5,5,7,14,14],1),
  ([1,1,4,4,5,5,6,14,14],1),
  ([1,1,4,4,5,5,7,14,14],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep2 :
    sparseStep (2 : Fin 16) 2 smallEightP3 smallEightE3 = (smallEightP2, smallEightE2) := by
  decide +kernel

private def smallEightE5 : List (Fin 16 × Fin 16) :=
  [(0,4), (0,1), (4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,0), (12,13), (12,15), (12,1), (14,13), (13,15), (14,0), (14,15), (14,1), (0,15), (15,1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP5 : List (SparseTerm (Fin 16)) :=
  [([0,0,0,1,1,4,4,4,6,6],1),
  ([0,0,0,1,1,4,4,4,6,7],2),
  ([0,0,0,1,1,4,4,4,7,7],1),
  ([0,0,0,1,1,4,4,4,14,14],-1),
  ([0,0,0,1,1,4,4,6,6,7],1),
  ([0,0,0,1,1,4,4,6,7,7],1),
  ([0,0,0,1,1,4,4,6,7,14],1),
  ([0,0,0,1,1,4,6,6,7,14],1),
  ([0,0,0,1,1,4,6,7,7,14],1),
  ([0,0,0,1,1,4,6,7,14,14],1),
  ([0,0,0,1,1,6,6,7,14,14],1),
  ([0,0,0,1,1,6,7,7,14,14],1),
  ([0,0,0,1,4,4,4,6,6,14],1),
  ([0,0,0,1,4,4,4,6,7,14],2),
  ([0,0,0,1,4,4,4,7,7,14],1),
  ([0,0,0,1,4,4,6,6,7,14],1),
  ([0,0,0,1,4,4,6,7,7,14],1),
  ([0,0,0,1,4,4,6,7,14,14],1),
  ([0,0,0,1,4,6,6,7,14,14],1),
  ([0,0,0,1,4,6,7,7,14,14],1),
  ([0,0,0,4,4,4,6,6,14,14],1),
  ([0,0,0,4,4,4,6,7,14,14],2),
  ([0,0,0,4,4,4,7,7,14,14],1),
  ([0,0,0,4,4,6,6,7,14,14],1),
  ([0,0,0,4,4,6,7,7,14,14],1),
  ([0,0,1,1,4,4,4,6,6,7],1),
  ([0,0,1,1,4,4,4,6,7,7],1),
  ([0,0,1,1,4,4,4,6,7,14],1),
  ([0,0,1,1,4,4,6,6,7,14],1),
  ([0,0,1,1,4,4,6,7,7,14],1),
  ([0,0,1,1,4,4,6,7,14,14],1),
  ([0,0,1,1,4,6,6,7,14,14],1),
  ([0,0,1,1,4,6,7,7,14,14],1),
  ([0,0,1,4,4,4,6,6,7,14],1),
  ([0,0,1,4,4,4,6,7,7,14],1),
  ([0,0,1,4,4,4,6,7,14,14],1),
  ([0,0,1,4,4,6,6,7,14,14],1),
  ([0,0,1,4,4,6,7,7,14,14],1),
  ([0,0,4,4,4,6,6,7,14,14],1),
  ([0,0,4,4,4,6,7,7,14,14],1),
  ([0,1,1,4,4,4,6,6,7,14],1),
  ([0,1,1,4,4,4,6,7,7,14],1),
  ([0,1,1,4,4,4,6,7,14,14],1),
  ([0,1,1,4,4,6,6,7,14,14],1),
  ([0,1,1,4,4,6,7,7,14,14],1),
  ([0,1,4,4,4,6,6,7,14,14],1),
  ([0,1,4,4,4,6,7,7,14,14],1),
  ([1,1,4,4,4,6,6,7,14,14],1),
  ([1,1,4,4,4,6,7,7,14,14],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep5 :
    sparseStep (5 : Fin 16) 3 smallEightP2 smallEightE2 = (smallEightP5, smallEightE5) := by
  decide +kernel

private def smallEightE1 : List (Fin 16 × Fin 16) :=
  [(0,4), (4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,0), (12,13), (12,15), (14,13), (13,15), (14,0), (14,15), (0,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP1 : List (SparseTerm (Fin 16)) :=
  [([0,0,0,0,4,4,4,6,6,12,15],-1),
  ([0,0,0,0,4,4,4,6,7,12,15],-2),
  ([0,0,0,0,4,4,4,7,7,12,15],-1),
  ([0,0,0,0,4,4,4,12,14,14,14],1),
  ([0,0,0,0,4,4,4,12,14,14,15],1),
  ([0,0,0,0,4,4,4,14,14,14,15],1),
  ([0,0,0,0,4,4,6,6,7,12,15],-1),
  ([0,0,0,0,4,4,6,7,7,12,15],-1),
  ([0,0,0,0,4,4,6,7,12,14,15],-1),
  ([0,0,0,0,4,4,6,7,14,14,14],1),
  ([0,0,0,0,4,6,6,7,12,14,15],-1),
  ([0,0,0,0,4,6,6,7,14,14,14],1),
  ([0,0,0,0,4,6,7,7,12,14,15],-1),
  ([0,0,0,0,4,6,7,7,14,14,14],1),
  ([0,0,0,0,4,6,7,12,14,14,14],-1),
  ([0,0,0,0,4,6,7,12,14,14,15],-1),
  ([0,0,0,0,4,6,7,14,14,14,15],-1),
  ([0,0,0,0,6,6,7,12,14,14,14],-1),
  ([0,0,0,0,6,6,7,12,14,14,15],-1),
  ([0,0,0,0,6,6,7,14,14,14,15],-1),
  ([0,0,0,0,6,7,7,12,14,14,14],-1),
  ([0,0,0,0,6,7,7,12,14,14,15],-1),
  ([0,0,0,0,6,7,7,14,14,14,15],-1),
  ([0,0,0,4,4,4,6,6,7,12,15],-1),
  ([0,0,0,4,4,4,6,6,14,14,14],-1),
  ([0,0,0,4,4,4,6,7,7,12,15],-1),
  ([0,0,0,4,4,4,6,7,12,14,15],-1),
  ([0,0,0,4,4,4,6,7,14,14,14],-1),
  ([0,0,0,4,4,4,7,7,14,14,14],-1),
  ([0,0,0,4,4,4,12,14,14,14,15],1),
  ([0,0,0,4,4,6,6,7,12,14,15],-1),
  ([0,0,0,4,4,6,7,7,12,14,15],-1),
  ([0,0,0,4,4,6,7,12,14,14,15],-1),
  ([0,0,0,4,6,6,7,12,14,14,15],-1),
  ([0,0,0,4,6,7,7,12,14,14,15],-1),
  ([0,0,0,4,6,7,12,14,14,14,15],-1),
  ([0,0,0,6,6,7,12,14,14,14,15],-1),
  ([0,0,0,6,7,7,12,14,14,14,15],-1),
  ([0,0,4,4,4,6,6,7,12,14,15],-1),
  ([0,0,4,4,4,6,7,7,12,14,15],-1),
  ([0,0,4,4,4,6,7,12,14,14,15],-1),
  ([0,0,4,4,6,6,7,12,14,14,15],-1),
  ([0,0,4,4,6,7,7,12,14,14,15],-1),
  ([0,0,4,4,6,7,12,14,14,14,15],-1),
  ([0,0,4,6,6,7,12,14,14,14,15],-1),
  ([0,0,4,6,7,7,12,14,14,14,15],-1),
  ([0,4,4,4,6,6,7,12,14,14,15],-1),
  ([0,4,4,4,6,7,7,12,14,14,15],-1),
  ([0,4,4,4,6,7,12,14,14,14,15],-1),
  ([0,4,4,6,6,7,12,14,14,14,15],-1),
  ([0,4,4,6,7,7,12,14,14,14,15],-1),
  ([4,4,4,6,6,7,12,14,14,14,15],-1),
  ([4,4,4,6,7,7,12,14,14,14,15],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep1 :
    sparseStep (1 : Fin 16) 3 smallEightP5 smallEightE5 = (smallEightP1, smallEightE1) := by
  decide +kernel

private def smallEightE0 : List (Fin 16 × Fin 16) :=
  [(4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,13), (12,15), (14,13), (13,15), (14,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP0 : List (SparseTerm (Fin 16)) :=
  [([4,4,4,4,6,6,7,12,12,15,15],1),
  ([4,4,4,4,6,6,12,12,14,15,15],-1),
  ([4,4,4,4,6,6,12,14,14,14,14],1),
  ([4,4,4,4,6,6,12,14,14,14,15],1),
  ([4,4,4,4,6,6,14,14,14,14,15],1),
  ([4,4,4,4,6,7,7,12,12,15,15],1),
  ([4,4,4,4,6,7,12,12,14,15,15],-1),
  ([4,4,4,4,6,7,12,14,14,14,14],1),
  ([4,4,4,4,6,7,12,14,14,14,15],1),
  ([4,4,4,4,6,7,14,14,14,14,15],1),
  ([4,4,4,4,7,7,12,12,14,15,15],-1),
  ([4,4,4,4,7,7,12,14,14,14,14],1),
  ([4,4,4,4,7,7,12,14,14,14,15],1),
  ([4,4,4,4,7,7,14,14,14,14,15],1),
  ([4,4,4,6,6,12,14,14,14,14,15],1),
  ([4,4,4,6,7,12,14,14,14,14,15],2),
  ([4,4,4,7,7,12,14,14,14,14,15],1),
  ([4,4,4,12,12,14,14,14,14,15,15],-1),
  ([4,4,6,6,7,12,14,14,14,14,15],1),
  ([4,4,6,7,7,12,14,14,14,14,15],1),
  ([4,4,6,7,12,12,14,14,14,14,15],-1),
  ([4,4,6,7,12,14,14,14,14,15,15],-1),
  ([4,6,6,7,12,12,14,14,14,14,15],-1),
  ([4,6,6,7,12,14,14,14,14,15,15],-1),
  ([4,6,7,7,12,12,14,14,14,14,15],-1),
  ([4,6,7,7,12,14,14,14,14,15,15],-1),
  ([4,6,7,12,12,14,14,14,14,15,15],1),
  ([6,6,7,12,12,14,14,14,14,15,15],1),
  ([6,7,7,12,12,14,14,14,14,15,15],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep0 :
    sparseStep (0 : Fin 16) 4 smallEightP1 smallEightE1 = (smallEightP0, smallEightE0) := by
  decide +kernel

private def smallEightE14 : List (Fin 16 × Fin 16) :=
  [(4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,11), (10,13), (10,15), (12,11), (11,13), (12,13), (12,15), (13,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP14 : List (SparseTerm (Fin 16)) :=
  [([4,4,4,4,6,6,7,12,12,15,15],1),
  ([4,4,4,4,6,6,12,12,12,15,15],1),
  ([4,4,4,4,6,6,12,12,15,15,15],1),
  ([4,4,4,4,6,7,7,12,12,15,15],1),
  ([4,4,4,4,6,7,12,12,12,15,15],1),
  ([4,4,4,4,6,7,12,12,15,15,15],1),
  ([4,4,4,4,7,7,12,12,12,15,15],1),
  ([4,4,4,4,7,7,12,12,15,15,15],1),
  ([4,4,4,6,6,10,12,12,13,15,15],1),
  ([4,4,4,6,7,10,12,12,13,15,15],2),
  ([4,4,4,7,7,10,12,12,13,15,15],1),
  ([4,4,4,10,12,12,12,13,15,15,15],-1),
  ([4,4,6,6,7,10,12,12,13,15,15],1),
  ([4,4,6,7,7,10,12,12,13,15,15],1),
  ([4,4,6,7,10,12,12,12,13,15,15],-1),
  ([4,4,6,7,10,12,12,13,15,15,15],-1),
  ([4,6,6,7,10,12,12,12,13,15,15],-1),
  ([4,6,6,7,10,12,12,13,15,15,15],-1),
  ([4,6,7,7,10,12,12,12,13,15,15],-1),
  ([4,6,7,7,10,12,12,13,15,15,15],-1),
  ([4,6,7,10,12,12,12,13,15,15,15],1),
  ([6,6,7,10,12,12,12,13,15,15,15],1),
  ([6,7,7,10,12,12,12,13,15,15,15],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep14 :
    sparseStep (14 : Fin 16) 4 smallEightP0 smallEightE0 = (smallEightP14, smallEightE14) := by
  decide +kernel

private def smallEightE15 : List (Fin 16 × Fin 16) :=
  [(4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,11), (10,13), (12,11), (11,13), (12,13)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP15 : List (SparseTerm (Fin 16)) :=
  [([4,4,4,4,6,6,7,10,12,12,12],-1),
  ([4,4,4,4,6,6,7,10,12,12,13],-1),
  ([4,4,4,4,6,6,7,12,12,12,13],-1),
  ([4,4,4,4,6,6,10,12,12,12,12],-1),
  ([4,4,4,4,6,6,12,12,12,12,13],-1),
  ([4,4,4,4,6,7,7,10,12,12,12],-1),
  ([4,4,4,4,6,7,7,10,12,12,13],-1),
  ([4,4,4,4,6,7,7,12,12,12,13],-1),
  ([4,4,4,4,6,7,10,12,12,12,12],-1),
  ([4,4,4,4,6,7,12,12,12,12,13],-1),
  ([4,4,4,4,7,7,10,12,12,12,12],-1),
  ([4,4,4,4,7,7,12,12,12,12,13],-1),
  ([4,4,4,6,6,10,10,12,12,12,13],-1),
  ([4,4,4,6,6,10,10,12,12,13,13],-1),
  ([4,4,4,6,6,10,12,12,12,13,13],-1),
  ([4,4,4,6,7,10,10,12,12,12,13],-2),
  ([4,4,4,6,7,10,10,12,12,13,13],-2),
  ([4,4,4,6,7,10,12,12,12,13,13],-2),
  ([4,4,4,7,7,10,10,12,12,12,13],-1),
  ([4,4,4,7,7,10,10,12,12,13,13],-1),
  ([4,4,4,7,7,10,12,12,12,13,13],-1),
  ([4,4,4,10,10,12,12,12,12,13,13],-1),
  ([4,4,6,6,7,10,10,12,12,12,13],-1),
  ([4,4,6,6,7,10,10,12,12,13,13],-1),
  ([4,4,6,6,7,10,12,12,12,13,13],-1),
  ([4,4,6,7,7,10,10,12,12,12,13],-1),
  ([4,4,6,7,7,10,10,12,12,13,13],-1),
  ([4,4,6,7,7,10,12,12,12,13,13],-1),
  ([4,4,6,7,10,10,12,12,12,12,13],1),
  ([4,4,6,7,10,12,12,12,12,13,13],1),
  ([4,6,6,7,10,10,12,12,12,12,13],1),
  ([4,6,6,7,10,12,12,12,12,13,13],1),
  ([4,6,7,7,10,10,12,12,12,12,13],1),
  ([4,6,7,7,10,12,12,12,12,13,13],1),
  ([4,6,7,10,10,12,12,12,12,13,13],1),
  ([6,6,7,10,10,12,12,12,12,13,13],1),
  ([6,7,7,10,10,12,12,12,12,13,13],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep15 :
    sparseStep (15 : Fin 16) 3 smallEightP14 smallEightE14 = (smallEightP15, smallEightE15) := by
  decide +kernel

private def smallEightE12 : List (Fin 16 × Fin 16) :=
  [(4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,9), (8,11), (8,13), (10,9), (9,11), (10,11), (10,13), (11,13)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP12 : List (SparseTerm (Fin 16)) :=
  [([4,4,4,4,6,6,7,8,10,10,11],1),
  ([4,4,4,4,6,6,7,8,10,11,13],1),
  ([4,4,4,4,6,6,7,8,11,13,13],1),
  ([4,4,4,4,6,6,7,10,10,13,13],-1),
  ([4,4,4,4,6,6,8,10,10,11,13],-1),
  ([4,4,4,4,6,6,8,10,11,13,13],-1),
  ([4,4,4,4,6,7,7,8,10,10,11],1),
  ([4,4,4,4,6,7,7,8,10,11,13],1),
  ([4,4,4,4,6,7,7,8,11,13,13],1),
  ([4,4,4,4,6,7,7,10,10,13,13],-1),
  ([4,4,4,4,6,7,8,10,10,11,13],-1),
  ([4,4,4,4,6,7,8,10,11,13,13],-1),
  ([4,4,4,4,7,7,8,10,10,11,13],-1),
  ([4,4,4,4,7,7,8,10,11,13,13],-1),
  ([4,4,4,6,6,8,10,10,10,11,13],1),
  ([4,4,4,6,6,8,10,10,11,13,13],1),
  ([4,4,4,6,6,8,10,11,13,13,13],1),
  ([4,4,4,6,6,10,10,10,13,13,13],-1),
  ([4,4,4,6,7,8,10,10,10,11,13],2),
  ([4,4,4,6,7,8,10,10,11,13,13],2),
  ([4,4,4,6,7,8,10,11,13,13,13],2),
  ([4,4,4,6,7,10,10,10,13,13,13],-2),
  ([4,4,4,7,7,8,10,10,10,11,13],1),
  ([4,4,4,7,7,8,10,10,11,13,13],1),
  ([4,4,4,7,7,8,10,11,13,13,13],1),
  ([4,4,4,7,7,10,10,10,13,13,13],-1),
  ([4,4,4,8,10,10,10,11,13,13,13],-1),
  ([4,4,6,6,7,8,10,10,10,11,13],1),
  ([4,4,6,6,7,8,10,10,11,13,13],1),
  ([4,4,6,6,7,8,10,11,13,13,13],1),
  ([4,4,6,6,7,10,10,10,13,13,13],-1),
  ([4,4,6,7,7,8,10,10,10,11,13],1),
  ([4,4,6,7,7,8,10,10,11,13,13],1),
  ([4,4,6,7,7,8,10,11,13,13,13],1),
  ([4,4,6,7,7,10,10,10,13,13,13],-1),
  ([4,4,6,7,8,10,10,10,11,13,13],1),
  ([4,4,6,7,8,10,10,11,13,13,13],1),
  ([4,6,6,7,8,10,10,10,11,13,13],1),
  ([4,6,6,7,8,10,10,11,13,13,13],1),
  ([4,6,7,7,8,10,10,10,11,13,13],1),
  ([4,6,7,7,8,10,10,11,13,13,13],1),
  ([4,6,7,8,10,10,10,11,13,13,13],1),
  ([6,6,7,8,10,10,10,11,13,13,13],1),
  ([6,7,7,8,10,10,10,11,13,13,13],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep12 :
    sparseStep (12 : Fin 16) 4 smallEightP15 smallEightE15 = (smallEightP12, smallEightE12) := by
  decide +kernel

private def smallEightE13 : List (Fin 16 × Fin 16) :=
  [(4,6), (4,8), (4,7), (4,9), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,9), (8,11), (10,9), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP13 : List (SparseTerm (Fin 16)) :=
  [([4,4,4,4,6,6,7,8,8,11,11],-1),
  ([4,4,4,4,6,6,7,8,10,10,10],1),
  ([4,4,4,4,6,6,7,8,10,10,11],1),
  ([4,4,4,4,6,6,7,10,10,10,11],1),
  ([4,4,4,4,6,6,8,8,10,11,11],1),
  ([4,4,4,4,6,6,8,10,10,10,11],-1),
  ([4,4,4,4,6,7,7,8,8,11,11],-1),
  ([4,4,4,4,6,7,7,8,10,10,10],1),
  ([4,4,4,4,6,7,7,8,10,10,11],1),
  ([4,4,4,4,6,7,7,10,10,10,11],1),
  ([4,4,4,4,6,7,8,8,10,11,11],1),
  ([4,4,4,4,6,7,8,10,10,10,11],-1),
  ([4,4,4,4,7,7,8,8,10,11,11],1),
  ([4,4,4,4,7,7,8,10,10,10,11],-1),
  ([4,4,4,8,8,10,10,10,10,11,11],-1),
  ([4,4,6,7,8,8,10,10,10,10,11],-1),
  ([4,4,6,7,8,10,10,10,10,11,11],-1),
  ([4,6,6,7,8,8,10,10,10,10,11],-1),
  ([4,6,6,7,8,10,10,10,10,11,11],-1),
  ([4,6,7,7,8,8,10,10,10,10,11],-1),
  ([4,6,7,7,8,10,10,10,10,11,11],-1),
  ([4,6,7,8,8,10,10,10,10,11,11],1),
  ([6,6,7,8,8,10,10,10,10,11,11],1),
  ([6,7,7,8,8,10,10,10,10,11,11],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep13 :
    sparseStep (13 : Fin 16) 3 smallEightP12 smallEightE12 = (smallEightP13, smallEightE13) := by
  decide +kernel

private def smallEightE7 : List (Fin 16 × Fin 16) :=
  [(4,6), (4,8), (4,9), (6,8), (6,10), (6,9), (6,11), (8,10), (8,9), (8,11), (10,9), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP7 : List (SparseTerm (Fin 16)) :=
  [([4,4,4,4,4,6,6,6,8,8,11,11],1),
  ([4,4,4,4,4,6,6,6,8,10,10,10],-1),
  ([4,4,4,4,4,6,6,6,8,10,10,11],-1),
  ([4,4,4,4,4,6,6,6,10,10,10,11],-1),
  ([4,4,4,4,4,6,8,8,8,9,11,11],-1),
  ([4,4,4,4,4,6,8,8,9,10,10,10],1),
  ([4,4,4,4,4,6,8,8,9,10,10,11],1),
  ([4,4,4,4,4,6,8,9,10,10,10,11],1),
  ([4,4,4,4,4,8,8,8,9,10,11,11],1),
  ([4,4,4,4,4,8,8,9,10,10,10,11],-1),
  ([4,4,4,4,6,6,6,8,8,8,11,11],1),
  ([4,4,4,4,6,6,6,8,8,9,11,11],1),
  ([4,4,4,4,6,6,6,8,8,10,10,10],-1),
  ([4,4,4,4,6,6,6,8,8,10,10,11],-1),
  ([4,4,4,4,6,6,6,8,8,10,11,11],1),
  ([4,4,4,4,6,6,6,8,9,10,10,10],-1),
  ([4,4,4,4,6,6,6,8,9,10,10,11],-1),
  ([4,4,4,4,6,6,6,8,10,10,10,11],-2),
  ([4,4,4,4,6,6,6,9,10,10,10,11],-1),
  ([4,4,4,4,8,8,10,10,10,10,11,11],-1),
  ([4,4,4,6,6,8,8,10,10,10,10,11],1),
  ([4,4,4,6,6,8,10,10,10,10,11,11],1),
  ([4,4,4,6,8,8,8,10,10,10,10,11],1),
  ([4,4,4,6,8,8,9,10,10,10,10,11],1),
  ([4,4,4,6,8,9,10,10,10,10,11,11],1),
  ([4,4,4,8,8,8,10,10,10,10,11,11],-1),
  ([4,4,4,8,8,9,10,10,10,10,11,11],-1),
  ([4,4,6,6,6,8,8,10,10,10,10,11],1),
  ([4,4,6,6,6,8,10,10,10,10,11,11],1),
  ([4,4,6,6,8,8,8,10,10,10,10,11],1),
  ([4,4,6,6,8,8,9,10,10,10,10,11],1),
  ([4,4,6,6,8,9,10,10,10,10,11,11],1),
  ([4,4,6,8,8,8,10,10,10,10,11,11],-1),
  ([4,4,6,8,8,9,10,10,10,10,11,11],-1),
  ([4,6,6,6,8,8,8,10,10,10,10,11],1),
  ([4,6,6,6,8,8,9,10,10,10,10,11],1),
  ([4,6,6,6,8,9,10,10,10,10,11,11],1),
  ([4,6,6,8,8,8,10,10,10,10,11,11],-1),
  ([4,6,6,8,8,9,10,10,10,10,11,11],-1),
  ([6,6,6,8,8,8,10,10,10,10,11,11],-1),
  ([6,6,6,8,8,9,10,10,10,10,11,11],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep7 :
    sparseStep (7 : Fin 16) 3 smallEightP13 smallEightE13 = (smallEightP7, smallEightE7) := by
  decide +kernel

private def smallEightE4 : List (Fin 16 × Fin 16) :=
  [(6,8), (6,10), (6,9), (6,11), (8,10), (8,9), (8,11), (10,9), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP4 : List (SparseTerm (Fin 16)) :=
  [([6,6,6,6,8,8,8,8,11,11],1),
  ([6,6,6,6,8,8,8,9,11,11],1),
  ([6,6,6,6,8,8,8,10,10,10],-1),
  ([6,6,6,6,8,8,8,10,10,11],-1),
  ([6,6,6,6,8,8,8,10,11,11],1),
  ([6,6,6,6,8,8,9,9,11,11],1),
  ([6,6,6,6,8,8,9,10,10,10],-1),
  ([6,6,6,6,8,8,9,10,10,11],-1),
  ([6,6,6,6,8,8,9,10,11,11],1),
  ([6,6,6,6,8,8,10,10,10,11],-2),
  ([6,6,6,6,8,9,9,10,10,10],-1),
  ([6,6,6,6,8,9,9,10,10,11],-1),
  ([6,6,6,6,8,9,10,10,10,11],-2),
  ([6,6,6,6,9,9,10,10,10,11],-1),
  ([6,6,6,8,8,8,8,9,11,11],1),
  ([6,6,6,8,8,8,9,9,11,11],1),
  ([6,6,6,8,8,8,9,10,10,10],-1),
  ([6,6,6,8,8,8,9,10,10,11],-1),
  ([6,6,6,8,8,8,9,10,11,11],1),
  ([6,6,6,8,8,9,9,10,10,10],-1),
  ([6,6,6,8,8,9,9,10,10,11],-1),
  ([6,6,6,8,8,9,10,10,10,11],-2),
  ([6,6,6,8,9,9,10,10,10,11],-1),
  ([6,6,8,8,8,8,9,9,11,11],1),
  ([6,6,8,8,8,9,9,10,10,10],-1),
  ([6,6,8,8,8,9,9,10,10,11],-1),
  ([6,6,8,8,8,10,10,10,10,11],-1),
  ([6,6,8,8,9,9,10,10,10,11],-1),
  ([6,6,8,8,9,10,10,10,10,11],-1),
  ([6,6,8,8,10,10,10,10,11,11],-1),
  ([6,6,8,9,10,10,10,10,11,11],-1),
  ([6,8,8,8,8,9,9,10,11,11],-1),
  ([6,8,8,8,8,10,10,10,10,11],-1),
  ([6,8,8,8,9,9,10,10,10,11],1),
  ([6,8,8,8,9,10,10,10,10,11],-2),
  ([6,8,8,8,10,10,10,10,11,11],-1),
  ([6,8,8,9,9,10,10,10,10,11],-1),
  ([6,8,8,9,10,10,10,10,11,11],-2),
  ([6,8,9,9,10,10,10,10,11,11],-1),
  ([8,8,8,8,10,10,10,10,11,11],1),
  ([8,8,8,9,10,10,10,10,11,11],1),
  ([8,8,9,9,10,10,10,10,11,11],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep4 :
    sparseStep (4 : Fin 16) 5 smallEightP7 smallEightE7 = (smallEightP4, smallEightE4) := by
  decide +kernel

private def smallEightE6 : List (Fin 16 × Fin 16) :=
  [(8,10), (8,9), (8,11), (10,9), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP6 : List (SparseTerm (Fin 16)) :=
  [([8,8,8,8,8,10,11,11,11],-1),
  ([8,8,8,8,9,10,11,11,11],-1),
  ([8,8,8,8,10,10,10,10,11],1),
  ([8,8,8,8,10,10,10,11,11],1),
  ([8,8,8,8,10,10,11,11,11],-1),
  ([8,8,8,9,9,10,11,11,11],-1),
  ([8,8,8,9,10,10,10,10,11],1),
  ([8,8,8,9,10,10,10,11,11],1),
  ([8,8,8,9,10,10,11,11,11],-1),
  ([8,8,8,10,10,10,10,10,11],1),
  ([8,8,8,10,10,10,10,11,11],3),
  ([8,8,9,9,9,10,11,11,11],-1),
  ([8,8,9,9,10,10,10,10,11],1),
  ([8,8,9,9,10,10,10,11,11],1),
  ([8,8,9,9,10,10,11,11,11],-1),
  ([8,8,9,10,10,10,10,10,11],1),
  ([8,8,9,10,10,10,10,11,11],3),
  ([8,8,10,10,10,10,10,11,11],1),
  ([8,8,10,10,10,10,11,11,11],1),
  ([8,9,9,9,10,10,10,10,11],1),
  ([8,9,9,9,10,10,10,11,11],1),
  ([8,9,9,10,10,10,10,11,11],2),
  ([8,9,10,10,10,10,10,11,11],1),
  ([8,9,10,10,10,10,11,11,11],1),
  ([9,9,9,10,10,10,10,11,11],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep6 :
    sparseStep (6 : Fin 16) 5 smallEightP4 smallEightE4 = (smallEightP6, smallEightE6) := by
  decide +kernel

private def smallEightE8 : List (Fin 16 × Fin 16) :=
  [(10,9), (9,11), (10,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP8 : List (SparseTerm (Fin 16)) :=
  [([9,9,9,9,10,11,11,11],1),
  ([9,9,9,10,10,11,11,11],1),
  ([9,9,10,10,10,10,10,11],-1),
  ([9,9,10,10,10,10,11,11],-1),
  ([10,10,10,10,10,11,11,11],1),
  ([10,10,10,10,11,11,11,11],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep8 :
    sparseStep (8 : Fin 16) 4 smallEightP6 smallEightE6 = (smallEightP8, smallEightE8) := by
  decide +kernel

private def smallEightE10 : List (Fin 16 × Fin 16) :=
  [(9,11)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP10 : List (SparseTerm (Fin 16)) :=
  [([9,9,11,11,11],1),
  ([9,11,11,11,11],2),
  ([11,11,11,11,11],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep10 :
    sparseStep (10 : Fin 16) 5 smallEightP8 smallEightE8 = (smallEightP10, smallEightE10) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP9 : List (SparseTerm (Fin 16)) :=
  [([11,11,11],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep9 :
    sparseStep (9 : Fin 16) 3 smallEightP10 smallEightE10 = (smallEightP9, []) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def smallEightP11 : List (SparseTerm (Fin 16)) :=
  [([],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightStep11 :
    sparseStep (11 : Fin 16) 3 smallEightP9 [] = (smallEightP11, []) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem smallEightCoeff :
    (differenceProduct (cyclePairs 8)).coeff (Finsupp.equivFunOnFinite.symm (longCycleExponents 8)) = 1 := by
  apply coefficient_from_sparse (ops := ([(3,2), (2,2), (5,3), (1,3), (0,4), (14,4), (15,3), (12,4), (13,3), (7,3), (4,5), (6,5), (8,4), (10,5), (9,3), (11,3)] : List (Fin 16 × ℕ)))
  · decide +kernel
  rw [sparseRun_cons_of_step _ smallEightStep3]
  rw [sparseRun_cons_of_step _ smallEightStep2]
  rw [sparseRun_cons_of_step _ smallEightStep5]
  rw [sparseRun_cons_of_step _ smallEightStep1]
  rw [sparseRun_cons_of_step _ smallEightStep0]
  rw [sparseRun_cons_of_step _ smallEightStep14]
  rw [sparseRun_cons_of_step _ smallEightStep15]
  rw [sparseRun_cons_of_step _ smallEightStep12]
  rw [sparseRun_cons_of_step _ smallEightStep13]
  rw [sparseRun_cons_of_step _ smallEightStep7]
  rw [sparseRun_cons_of_step _ smallEightStep4]
  rw [sparseRun_cons_of_step _ smallEightStep6]
  rw [sparseRun_cons_of_step _ smallEightStep8]
  rw [sparseRun_cons_of_step _ smallEightStep10]
  rw [sparseRun_cons_of_step _ smallEightStep9]
  rw [sparseRun_cons_of_step _ smallEightStep11]
  rfl

private def initialLongFactors : List (Fin 18 × Fin 18) :=
  [(0,4), (0,5), (2,4), (2,6), (2,5), (2,7), (4,3), (3,5), (4,6), (4,8), (4,5), (4,7), (4,9), (6,5), (5,7), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,16), (12,13), (12,15), (12,17), (14,13), (13,15)]

private def initialLongE4 : List (Fin 18 × Fin 18) :=
  [(0,5), (2,6), (2,5), (2,7), (3,5), (6,5), (5,7), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,16), (12,13), (12,15), (12,17), (14,13), (13,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def initialLongP4 : List (SparseTerm (Fin 18)) :=
  [([0,2,3],-1),
  ([0,2,5],-1),
  ([0,2,6],-1),
  ([0,2,7],-1),
  ([0,2,8],-1),
  ([0,2,9],-1),
  ([0,3,5],-1),
  ([0,3,6],-1),
  ([0,3,7],-1),
  ([0,3,8],-1),
  ([0,3,9],-1),
  ([0,5,6],-1),
  ([0,5,7],-1),
  ([0,5,8],-1),
  ([0,5,9],-1),
  ([0,6,7],-1),
  ([0,6,8],-1),
  ([0,6,9],-1),
  ([0,7,8],-1),
  ([0,7,9],-1),
  ([0,8,9],-1),
  ([2,3,5],-1),
  ([2,3,6],-1),
  ([2,3,7],-1),
  ([2,3,8],-1),
  ([2,3,9],-1),
  ([2,5,6],-1),
  ([2,5,7],-1),
  ([2,5,8],-1),
  ([2,5,9],-1),
  ([2,6,7],-1),
  ([2,6,8],-1),
  ([2,6,9],-1),
  ([2,7,8],-1),
  ([2,7,9],-1),
  ([2,8,9],-1),
  ([3,5,6],-1),
  ([3,5,7],-1),
  ([3,5,8],-1),
  ([3,5,9],-1),
  ([3,6,7],-1),
  ([3,6,8],-1),
  ([3,6,9],-1),
  ([3,7,8],-1),
  ([3,7,9],-1),
  ([3,8,9],-1),
  ([5,6,7],-1),
  ([5,6,8],-1),
  ([5,6,9],-1),
  ([5,7,8],-1),
  ([5,7,9],-1),
  ([5,8,9],-1),
  ([6,7,8],-1),
  ([6,7,9],-1),
  ([6,8,9],-1),
  ([7,8,9],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem initialLongStep4 :
    sparseStep (4 : Fin 18) 5 [([],1)] initialLongFactors = (initialLongP4, initialLongE4) := by
  decide +kernel

private def initialLongE5 : List (Fin 18 × Fin 18) :=
  [(2,6), (2,7), (6,8), (6,10), (6,7), (6,9), (6,11), (8,7), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,16), (12,13), (12,15), (12,17), (14,13), (13,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def initialLongP5 : List (SparseTerm (Fin 18)) :=
  [([0,0,2,2,8],-1),
  ([0,0,2,2,9],-1),
  ([0,0,2,3,8],-1),
  ([0,0,2,3,9],-1),
  ([0,0,2,6,8],-1),
  ([0,0,2,6,9],-1),
  ([0,0,2,7,8],-1),
  ([0,0,2,7,9],-1),
  ([0,0,2,8,9],-1),
  ([0,0,3,3,8],-1),
  ([0,0,3,3,9],-1),
  ([0,0,3,6,8],-1),
  ([0,0,3,6,9],-1),
  ([0,0,3,7,8],-1),
  ([0,0,3,7,9],-1),
  ([0,0,3,8,9],-1),
  ([0,0,6,6,8],-1),
  ([0,0,6,6,9],-1),
  ([0,0,6,7,8],-1),
  ([0,0,6,7,9],-1),
  ([0,0,6,8,9],-1),
  ([0,0,7,7,8],-1),
  ([0,0,7,7,9],-1),
  ([0,0,7,8,9],-1),
  ([0,2,2,3,8],-1),
  ([0,2,2,3,9],-1),
  ([0,2,2,6,8],-1),
  ([0,2,2,6,9],-1),
  ([0,2,2,7,8],-1),
  ([0,2,2,7,9],-1),
  ([0,2,2,8,9],-1),
  ([0,2,3,3,8],-1),
  ([0,2,3,3,9],-1),
  ([0,2,3,6,8],-2),
  ([0,2,3,6,9],-2),
  ([0,2,3,7,8],-2),
  ([0,2,3,7,9],-2),
  ([0,2,3,8,9],-2),
  ([0,2,6,6,8],-1),
  ([0,2,6,6,9],-1),
  ([0,2,6,7,8],-2),
  ([0,2,6,7,9],-2),
  ([0,2,6,8,9],-2),
  ([0,2,7,7,8],-1),
  ([0,2,7,7,9],-1),
  ([0,2,7,8,9],-2),
  ([0,3,3,6,8],-1),
  ([0,3,3,6,9],-1),
  ([0,3,3,7,8],-1),
  ([0,3,3,7,9],-1),
  ([0,3,3,8,9],-1),
  ([0,3,6,6,8],-1),
  ([0,3,6,6,9],-1),
  ([0,3,6,7,8],-2),
  ([0,3,6,7,9],-2),
  ([0,3,6,8,9],-2),
  ([0,3,7,7,8],-1),
  ([0,3,7,7,9],-1),
  ([0,3,7,8,9],-2),
  ([0,6,6,7,8],-1),
  ([0,6,6,7,9],-1),
  ([0,6,6,8,9],-1),
  ([0,6,7,7,8],-1),
  ([0,6,7,7,9],-1),
  ([0,6,7,8,9],-2),
  ([0,7,7,8,9],-1),
  ([2,2,3,3,8],-1),
  ([2,2,3,3,9],-1),
  ([2,2,3,6,8],-1),
  ([2,2,3,6,9],-1),
  ([2,2,3,7,8],-1),
  ([2,2,3,7,9],-1),
  ([2,2,3,8,9],-1),
  ([2,2,6,6,8],-1),
  ([2,2,6,6,9],-1),
  ([2,2,6,7,8],-1),
  ([2,2,6,7,9],-1),
  ([2,2,6,8,9],-1),
  ([2,2,7,7,8],-1),
  ([2,2,7,7,9],-1),
  ([2,2,7,8,9],-1),
  ([2,3,3,6,8],-1),
  ([2,3,3,6,9],-1),
  ([2,3,3,7,8],-1),
  ([2,3,3,7,9],-1),
  ([2,3,3,8,9],-1),
  ([2,3,6,6,8],-1),
  ([2,3,6,6,9],-1),
  ([2,3,6,7,8],-2),
  ([2,3,6,7,9],-2),
  ([2,3,6,8,9],-2),
  ([2,3,7,7,8],-1),
  ([2,3,7,7,9],-1),
  ([2,3,7,8,9],-2),
  ([2,6,6,7,8],-1),
  ([2,6,6,7,9],-1),
  ([2,6,6,8,9],-1),
  ([2,6,7,7,8],-1),
  ([2,6,7,7,9],-1),
  ([2,6,7,8,9],-2),
  ([2,7,7,8,9],-1),
  ([3,3,6,6,8],-1),
  ([3,3,6,6,9],-1),
  ([3,3,6,7,8],-1),
  ([3,3,6,7,9],-1),
  ([3,3,6,8,9],-1),
  ([3,3,7,7,8],-1),
  ([3,3,7,7,9],-1),
  ([3,3,7,8,9],-1),
  ([3,6,6,7,8],-1),
  ([3,6,6,7,9],-1),
  ([3,6,6,8,9],-1),
  ([3,6,7,7,8],-1),
  ([3,6,7,7,9],-1),
  ([3,6,7,8,9],-2),
  ([3,7,7,8,9],-1),
  ([6,6,7,7,8],-1),
  ([6,6,7,7,9],-1),
  ([6,6,7,8,9],-1),
  ([6,7,7,8,9],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem initialLongStep5 :
    sparseStep (5 : Fin 18) 3 initialLongP4 initialLongE4 = (initialLongP5, initialLongE5) := by
  decide +kernel

private def initialLongE6 : List (Fin 18 × Fin 18) :=
  [(2,7), (8,7), (7,9), (8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,16), (12,13), (12,15), (12,17), (14,13), (13,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def initialLongP6 : List (SparseTerm (Fin 18)) :=
  [([0,0,2,2,2,8],-1),
  ([0,0,2,2,2,9],-1),
  ([0,0,2,2,3,8],-1),
  ([0,0,2,2,3,9],-1),
  ([0,0,2,2,7,8],-1),
  ([0,0,2,2,7,9],-1),
  ([0,0,2,2,8,9],-1),
  ([0,0,2,3,3,8],-1),
  ([0,0,2,3,3,9],-1),
  ([0,0,2,3,7,8],-1),
  ([0,0,2,3,7,9],-1),
  ([0,0,2,3,8,9],-1),
  ([0,0,2,7,7,8],-1),
  ([0,0,2,7,7,9],-1),
  ([0,0,2,7,8,9],-1),
  ([0,0,3,3,7,8],-1),
  ([0,0,3,3,7,9],-1),
  ([0,0,3,3,8,8],-1),
  ([0,0,3,3,8,9],-2),
  ([0,0,3,3,8,10],-1),
  ([0,0,3,3,8,11],-1),
  ([0,0,3,3,9,9],-1),
  ([0,0,3,3,9,10],-1),
  ([0,0,3,3,9,11],-1),
  ([0,0,3,7,7,8],-1),
  ([0,0,3,7,7,9],-1),
  ([0,0,3,7,8,9],-1),
  ([0,0,3,8,8,10],1),
  ([0,0,3,8,8,11],1),
  ([0,0,3,8,9,10],1),
  ([0,0,3,8,9,11],1),
  ([0,0,3,8,10,11],1),
  ([0,0,3,9,9,10],1),
  ([0,0,3,9,9,11],1),
  ([0,0,3,9,10,11],1),
  ([0,0,7,7,7,8],-1),
  ([0,0,7,7,7,9],-1),
  ([0,0,7,7,8,9],-1),
  ([0,0,8,8,9,9],1),
  ([0,0,8,8,10,11],-1),
  ([0,0,8,9,10,11],-1),
  ([0,0,9,9,10,11],-1),
  ([0,2,2,2,3,8],-1),
  ([0,2,2,2,3,9],-1),
  ([0,2,2,2,8,8],1),
  ([0,2,2,2,8,9],1),
  ([0,2,2,2,8,10],1),
  ([0,2,2,2,8,11],1),
  ([0,2,2,2,9,9],1),
  ([0,2,2,2,9,10],1),
  ([0,2,2,2,9,11],1),
  ([0,2,2,3,3,8],-1),
  ([0,2,2,3,3,9],-1),
  ([0,2,2,3,7,8],-1),
  ([0,2,2,3,7,9],-1),
  ([0,2,2,3,8,8],1),
  ([0,2,2,3,8,10],1),
  ([0,2,2,3,8,11],1),
  ([0,2,2,3,9,9],1),
  ([0,2,2,3,9,10],1),
  ([0,2,2,3,9,11],1),
  ([0,2,2,7,8,8],1),
  ([0,2,2,7,8,9],1),
  ([0,2,2,7,8,10],1),
  ([0,2,2,7,8,11],1),
  ([0,2,2,7,9,9],1),
  ([0,2,2,7,9,10],1),
  ([0,2,2,7,9,11],1),
  ([0,2,2,8,8,9],1),
  ([0,2,2,8,9,9],1),
  ([0,2,2,8,9,10],1),
  ([0,2,2,8,9,11],1),
  ([0,2,3,3,7,8],-1),
  ([0,2,3,3,7,9],-1),
  ([0,2,3,3,8,9],-1),
  ([0,2,3,7,7,8],-1),
  ([0,2,3,7,7,9],-1),
  ([0,2,3,7,8,8],1),
  ([0,2,3,7,8,10],1),
  ([0,2,3,7,8,11],1),
  ([0,2,3,7,9,9],1),
  ([0,2,3,7,9,10],1),
  ([0,2,3,7,9,11],1),
  ([0,2,3,8,8,9],1),
  ([0,2,3,8,8,10],1),
  ([0,2,3,8,8,11],1),
  ([0,2,3,8,9,9],1),
  ([0,2,3,8,9,10],2),
  ([0,2,3,8,9,11],2),
  ([0,2,3,8,10,11],1),
  ([0,2,3,9,9,10],1),
  ([0,2,3,9,9,11],1),
  ([0,2,3,9,10,11],1),
  ([0,2,7,7,8,8],1),
  ([0,2,7,7,8,9],1),
  ([0,2,7,7,8,10],1),
  ([0,2,7,7,8,11],1),
  ([0,2,7,7,9,9],1),
  ([0,2,7,7,9,10],1),
  ([0,2,7,7,9,11],1),
  ([0,2,7,8,8,9],1),
  ([0,2,7,8,9,9],1),
  ([0,2,7,8,9,10],1),
  ([0,2,7,8,9,11],1),
  ([0,2,8,8,9,9],1),
  ([0,2,8,8,10,11],-1),
  ([0,2,8,9,10,11],-1),
  ([0,2,9,9,10,11],-1),
  ([0,3,3,7,7,8],-1),
  ([0,3,3,7,7,9],-1),
  ([0,3,3,7,8,9],-1),
  ([0,3,3,8,8,10],1),
  ([0,3,3,8,8,11],1),
  ([0,3,3,8,9,10],1),
  ([0,3,3,8,9,11],1),
  ([0,3,3,8,10,11],1),
  ([0,3,3,9,9,10],1),
  ([0,3,3,9,9,11],1),
  ([0,3,3,9,10,11],1),
  ([0,3,7,7,7,8],-1),
  ([0,3,7,7,7,9],-1),
  ([0,3,7,7,8,8],1),
  ([0,3,7,7,8,10],1),
  ([0,3,7,7,8,11],1),
  ([0,3,7,7,9,9],1),
  ([0,3,7,7,9,10],1),
  ([0,3,7,7,9,11],1),
  ([0,3,7,8,8,9],1),
  ([0,3,7,8,8,10],1),
  ([0,3,7,8,8,11],1),
  ([0,3,7,8,9,9],1),
  ([0,3,7,8,9,10],2),
  ([0,3,7,8,9,11],2),
  ([0,3,7,8,10,11],1),
  ([0,3,7,9,9,10],1),
  ([0,3,7,9,9,11],1),
  ([0,3,7,9,10,11],1),
  ([0,3,8,8,9,9],2),
  ([0,3,8,8,9,10],1),
  ([0,3,8,8,9,11],1),
  ([0,3,8,8,10,11],-1),
  ([0,3,8,9,9,10],1),
  ([0,3,8,9,9,11],1),
  ([0,3,9,9,10,11],-1),
  ([0,7,7,7,8,8],1),
  ([0,7,7,7,8,9],1),
  ([0,7,7,7,8,10],1),
  ([0,7,7,7,8,11],1),
  ([0,7,7,7,9,9],1),
  ([0,7,7,7,9,10],1),
  ([0,7,7,7,9,11],1),
  ([0,7,7,8,8,9],1),
  ([0,7,7,8,9,9],1),
  ([0,7,7,8,9,10],1),
  ([0,7,7,8,9,11],1),
  ([0,7,8,8,9,9],1),
  ([0,7,8,8,10,11],-1),
  ([0,7,8,9,10,11],-1),
  ([0,7,9,9,10,11],-1),
  ([0,8,8,9,9,10],-1),
  ([0,8,8,9,9,11],-1),
  ([0,8,8,9,10,11],-1),
  ([0,8,9,9,10,11],-1),
  ([2,2,2,3,3,8],-1),
  ([2,2,2,3,3,9],-1),
  ([2,2,2,3,8,8],1),
  ([2,2,2,3,8,9],1),
  ([2,2,2,3,8,10],1),
  ([2,2,2,3,8,11],1),
  ([2,2,2,3,9,9],1),
  ([2,2,2,3,9,10],1),
  ([2,2,2,3,9,11],1),
  ([2,2,2,8,8,10],-1),
  ([2,2,2,8,8,11],-1),
  ([2,2,2,8,9,10],-1),
  ([2,2,2,8,9,11],-1),
  ([2,2,2,8,10,11],-1),
  ([2,2,2,9,9,10],-1),
  ([2,2,2,9,9,11],-1),
  ([2,2,2,9,10,11],-1),
  ([2,2,3,3,7,8],-1),
  ([2,2,3,3,7,9],-1),
  ([2,2,3,3,8,9],-1),
  ([2,2,3,7,8,8],1),
  ([2,2,3,7,8,9],1),
  ([2,2,3,7,8,10],1),
  ([2,2,3,7,8,11],1),
  ([2,2,3,7,9,9],1),
  ([2,2,3,7,9,10],1),
  ([2,2,3,7,9,11],1),
  ([2,2,3,8,8,9],1),
  ([2,2,3,8,9,9],1),
  ([2,2,3,8,9,10],1),
  ([2,2,3,8,9,11],1),
  ([2,2,7,8,8,10],-1),
  ([2,2,7,8,8,11],-1),
  ([2,2,7,8,9,10],-1),
  ([2,2,7,8,9,11],-1),
  ([2,2,7,8,10,11],-1),
  ([2,2,7,9,9,10],-1),
  ([2,2,7,9,9,11],-1),
  ([2,2,7,9,10,11],-1),
  ([2,2,8,8,9,10],-1),
  ([2,2,8,8,9,11],-1),
  ([2,2,8,8,10,11],-1),
  ([2,2,8,9,9,10],-1),
  ([2,2,8,9,9,11],-1),
  ([2,2,8,9,10,11],-2),
  ([2,2,9,9,10,11],-1),
  ([2,3,3,7,7,8],-1),
  ([2,3,3,7,7,9],-1),
  ([2,3,3,7,8,9],-1),
  ([2,3,7,7,8,8],1),
  ([2,3,7,7,8,9],1),
  ([2,3,7,7,8,10],1),
  ([2,3,7,7,8,11],1),
  ([2,3,7,7,9,9],1),
  ([2,3,7,7,9,10],1),
  ([2,3,7,7,9,11],1),
  ([2,3,7,8,8,9],1),
  ([2,3,7,8,9,9],1),
  ([2,3,7,8,9,10],1),
  ([2,3,7,8,9,11],1),
  ([2,3,8,8,9,9],1),
  ([2,3,8,8,10,11],-1),
  ([2,3,8,9,10,11],-1),
  ([2,3,9,9,10,11],-1),
  ([2,7,7,8,8,10],-1),
  ([2,7,7,8,8,11],-1),
  ([2,7,7,8,9,10],-1),
  ([2,7,7,8,9,11],-1),
  ([2,7,7,8,10,11],-1),
  ([2,7,7,9,9,10],-1),
  ([2,7,7,9,9,11],-1),
  ([2,7,7,9,10,11],-1),
  ([2,7,8,8,9,10],-1),
  ([2,7,8,8,9,11],-1),
  ([2,7,8,8,10,11],-1),
  ([2,7,8,9,9,10],-1),
  ([2,7,8,9,9,11],-1),
  ([2,7,8,9,10,11],-2),
  ([2,7,9,9,10,11],-1),
  ([2,8,8,9,9,10],-1),
  ([2,8,8,9,9,11],-1),
  ([2,8,8,9,10,11],-1),
  ([2,8,9,9,10,11],-1),
  ([3,3,7,7,7,8],-1),
  ([3,3,7,7,7,9],-1),
  ([3,3,7,7,8,9],-1),
  ([3,3,8,8,9,9],1),
  ([3,3,8,8,10,11],-1),
  ([3,3,8,9,10,11],-1),
  ([3,3,9,9,10,11],-1),
  ([3,7,7,7,8,8],1),
  ([3,7,7,7,8,9],1),
  ([3,7,7,7,8,10],1),
  ([3,7,7,7,8,11],1),
  ([3,7,7,7,9,9],1),
  ([3,7,7,7,9,10],1),
  ([3,7,7,7,9,11],1),
  ([3,7,7,8,8,9],1),
  ([3,7,7,8,9,9],1),
  ([3,7,7,8,9,10],1),
  ([3,7,7,8,9,11],1),
  ([3,7,8,8,9,9],1),
  ([3,7,8,8,10,11],-1),
  ([3,7,8,9,10,11],-1),
  ([3,7,9,9,10,11],-1),
  ([3,8,8,9,9,10],-1),
  ([3,8,8,9,9,11],-1),
  ([3,8,8,9,10,11],-1),
  ([3,8,9,9,10,11],-1),
  ([7,7,7,8,8,10],-1),
  ([7,7,7,8,8,11],-1),
  ([7,7,7,8,9,10],-1),
  ([7,7,7,8,9,11],-1),
  ([7,7,7,8,10,11],-1),
  ([7,7,7,9,9,10],-1),
  ([7,7,7,9,9,11],-1),
  ([7,7,7,9,10,11],-1),
  ([7,7,8,8,9,10],-1),
  ([7,7,8,8,9,11],-1),
  ([7,7,8,8,10,11],-1),
  ([7,7,8,9,9,10],-1),
  ([7,7,8,9,9,11],-1),
  ([7,7,8,9,10,11],-2),
  ([7,7,9,9,10,11],-1),
  ([7,8,8,9,9,10],-1),
  ([7,8,8,9,9,11],-1),
  ([7,8,8,9,10,11],-1),
  ([7,8,9,9,10,11],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem initialLongStep6 :
    sparseStep (6 : Fin 18) 5 initialLongP5 initialLongE5 = (initialLongP6, initialLongE6) := by
  decide +kernel

private def initialLongE7 : List (Fin 18 × Fin 18) :=
  [(8,10), (8,12), (8,9), (8,11), (8,13), (10,9), (9,11), (10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,16), (12,13), (12,15), (12,17), (14,13), (13,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def initialLongP7 : List (SparseTerm (Fin 18)) :=
  [([0,0,3,3,8,10],-1),
  ([0,0,3,3,8,11],-1),
  ([0,0,3,3,9,10],-1),
  ([0,0,3,3,9,11],-1),
  ([0,0,3,8,8,10],1),
  ([0,0,3,8,8,11],1),
  ([0,0,3,8,9,10],1),
  ([0,0,3,8,9,11],1),
  ([0,0,3,8,10,11],1),
  ([0,0,3,9,9,10],1),
  ([0,0,3,9,9,11],1),
  ([0,0,3,9,10,11],1),
  ([0,0,8,8,10,11],-1),
  ([0,0,8,9,10,11],-1),
  ([0,0,9,9,10,11],-1),
  ([0,3,3,8,8,10],1),
  ([0,3,3,8,8,11],1),
  ([0,3,3,8,9,10],1),
  ([0,3,3,8,9,11],1),
  ([0,3,3,8,10,11],1),
  ([0,3,3,9,9,10],1),
  ([0,3,3,9,9,11],1),
  ([0,3,3,9,10,11],1),
  ([0,3,8,8,8,10],-1),
  ([0,3,8,8,8,11],-1),
  ([0,3,8,8,9,10],-1),
  ([0,3,8,8,9,11],-1),
  ([0,3,8,8,10,11],-2),
  ([0,3,8,9,9,10],-1),
  ([0,3,8,9,9,11],-1),
  ([0,3,8,9,10,11],-2),
  ([0,3,9,9,9,10],-1),
  ([0,3,9,9,9,11],-1),
  ([0,3,9,9,10,11],-2),
  ([0,8,8,8,10,11],1),
  ([0,8,8,9,10,11],1),
  ([0,8,9,9,10,11],1),
  ([0,9,9,9,10,11],1),
  ([3,3,8,8,10,11],-1),
  ([3,3,8,9,10,11],-1),
  ([3,3,9,9,10,11],-1),
  ([3,8,8,8,10,11],1),
  ([3,8,8,9,10,11],1),
  ([3,8,9,9,10,11],1),
  ([3,9,9,9,10,11],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem initialLongStep7 :
    sparseStep (7 : Fin 18) 3 initialLongP6 initialLongE6 = (initialLongP7, initialLongE7) := by
  decide +kernel

private def initialLongE8 : List (Fin 18 × Fin 18) :=
  [(10,9), (9,11), (10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,16), (12,13), (12,15), (12,17), (14,13), (13,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def initialLongP8 : List (SparseTerm (Fin 18)) :=
  [([0,0,3,3,9,9,10],1),
  ([0,0,3,3,9,9,11],1),
  ([0,0,3,3,10,10,11],-1),
  ([0,0,3,3,10,10,12],-1),
  ([0,0,3,3,10,10,13],-1),
  ([0,0,3,3,10,11,11],-1),
  ([0,0,3,3,10,11,12],-2),
  ([0,0,3,3,10,11,13],-2),
  ([0,0,3,3,10,12,13],-1),
  ([0,0,3,3,11,11,12],-1),
  ([0,0,3,3,11,11,13],-1),
  ([0,0,3,3,11,12,13],-1),
  ([0,0,3,9,9,9,10],-1),
  ([0,0,3,9,9,9,11],-1),
  ([0,0,3,9,9,10,11],-1),
  ([0,0,3,10,10,11,11],1),
  ([0,0,3,10,10,12,13],-1),
  ([0,0,3,10,11,12,13],-1),
  ([0,0,3,11,11,12,13],-1),
  ([0,0,9,9,9,10,11],1),
  ([0,0,10,10,11,11,12],1),
  ([0,0,10,10,11,11,13],1),
  ([0,0,10,10,11,12,13],1),
  ([0,0,10,11,11,12,13],1),
  ([0,3,3,9,9,9,10],-1),
  ([0,3,3,9,9,9,11],-1),
  ([0,3,3,9,9,10,11],-1),
  ([0,3,3,10,10,11,11],1),
  ([0,3,3,10,10,12,13],-1),
  ([0,3,3,10,11,12,13],-1),
  ([0,3,3,11,11,12,13],-1),
  ([0,3,9,9,9,9,10],1),
  ([0,3,9,9,9,9,11],1),
  ([0,3,9,9,9,10,11],2),
  ([0,3,10,10,11,11,12],2),
  ([0,3,10,10,11,11,13],2),
  ([0,3,10,10,11,12,13],1),
  ([0,3,10,11,11,12,13],1),
  ([0,9,9,9,9,10,11],-1),
  ([0,10,10,11,11,12,13],1),
  ([3,3,9,9,9,10,11],1),
  ([3,3,10,10,11,11,12],1),
  ([3,3,10,10,11,11,13],1),
  ([3,3,10,10,11,12,13],1),
  ([3,3,10,11,11,12,13],1),
  ([3,9,9,9,9,10,11],-1),
  ([3,10,10,11,11,12,13],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem initialLongStep8 :
    sparseStep (8 : Fin 18) 4 initialLongP7 initialLongE7 = (initialLongP8, initialLongE8) := by
  decide +kernel

private def initialLongE9 : List (Fin 18 × Fin 18) :=
  [(10,12), (10,14), (10,11), (10,13), (10,15), (12,11), (11,13), (12,14), (12,16), (12,13), (12,15), (12,17), (14,13), (13,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def initialLongP9 : List (SparseTerm (Fin 18)) :=
  [([0,0,3,3,10,10],1),
  ([0,0,3,3,10,11],2),
  ([0,0,3,3,11,11],1),
  ([0,0,10,10,11,11],-1),
  ([0,3,10,10,11,11],-2),
  ([3,3,10,10,11,11],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem initialLongStep9 :
    sparseStep (9 : Fin 18) 3 initialLongP8 initialLongE8 = (initialLongP9, initialLongE9) := by
  decide +kernel

private def initialLongE10 : List (Fin 18 × Fin 18) :=
  [(12,11), (11,13), (12,14), (12,16), (12,13), (12,15), (12,17), (14,13), (13,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def initialLongP10 : List (SparseTerm (Fin 18)) :=
  [([0,0,3,3,11,11],-1),
  ([0,0,3,3,11,12],-1),
  ([0,0,3,3,11,13],-1),
  ([0,0,3,3,11,14],-1),
  ([0,0,3,3,11,15],-1),
  ([0,0,3,3,12,13],1),
  ([0,0,3,3,12,14],1),
  ([0,0,3,3,12,15],1),
  ([0,0,3,3,13,14],1),
  ([0,0,3,3,13,15],1),
  ([0,0,3,3,14,15],1),
  ([0,0,11,11,11,12],-1),
  ([0,0,11,11,11,13],-1),
  ([0,0,11,11,11,14],-1),
  ([0,0,11,11,11,15],-1),
  ([0,0,11,11,12,13],-1),
  ([0,0,11,11,12,14],-1),
  ([0,0,11,11,12,15],-1),
  ([0,0,11,11,13,14],-1),
  ([0,0,11,11,13,15],-1),
  ([0,0,11,11,14,15],-1),
  ([0,3,11,11,11,12],-2),
  ([0,3,11,11,11,13],-2),
  ([0,3,11,11,11,14],-2),
  ([0,3,11,11,11,15],-2),
  ([0,3,11,11,12,13],-2),
  ([0,3,11,11,12,14],-2),
  ([0,3,11,11,12,15],-2),
  ([0,3,11,11,13,14],-2),
  ([0,3,11,11,13,15],-2),
  ([0,3,11,11,14,15],-2),
  ([3,3,11,11,11,12],-1),
  ([3,3,11,11,11,13],-1),
  ([3,3,11,11,11,14],-1),
  ([3,3,11,11,11,15],-1),
  ([3,3,11,11,12,13],-1),
  ([3,3,11,11,12,14],-1),
  ([3,3,11,11,12,15],-1),
  ([3,3,11,11,13,14],-1),
  ([3,3,11,11,13,15],-1),
  ([3,3,11,11,14,15],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem initialLongStep10 :
    sparseStep (10 : Fin 18) 5 initialLongP9 initialLongE9 = (initialLongP10, initialLongE10) := by
  decide +kernel

private def initialLongE11 : List (Fin 18 × Fin 18) :=
  [(12,14), (12,16), (12,13), (12,15), (12,17), (14,13), (13,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def initialLongP11 : List (SparseTerm (Fin 18)) :=
  [([0,0,3,3,14],1),
  ([0,0,3,3,15],1),
  ([0,0,12,12,14],-1),
  ([0,0,12,12,15],-1),
  ([0,0,12,13,14],-1),
  ([0,0,12,13,15],-1),
  ([0,0,12,14,15],-1),
  ([0,0,13,13,14],-1),
  ([0,0,13,13,15],-1),
  ([0,0,13,14,15],-1),
  ([0,3,12,12,14],-2),
  ([0,3,12,12,15],-2),
  ([0,3,12,13,14],-2),
  ([0,3,12,13,15],-2),
  ([0,3,12,14,15],-2),
  ([0,3,13,13,14],-2),
  ([0,3,13,13,15],-2),
  ([0,3,13,14,15],-2),
  ([3,3,12,12,14],-1),
  ([3,3,12,12,15],-1),
  ([3,3,12,13,14],-1),
  ([3,3,12,13,15],-1),
  ([3,3,12,14,15],-1),
  ([3,3,13,13,14],-1),
  ([3,3,13,13,15],-1),
  ([3,3,13,14,15],-1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem initialLongStep11 :
    sparseStep (11 : Fin 18) 3 initialLongP10 initialLongE10 = (initialLongP11, initialLongE11) := by
  decide +kernel

private def initialLongE12 : List (Fin 18 × Fin 18) :=
  [(14,13), (13,15)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def initialLongP12 : List (SparseTerm (Fin 18)) :=
  [([0,0,3,3,13,14],-1),
  ([0,0,3,3,13,15],-1),
  ([0,0,3,3,14,14],-1),
  ([0,0,3,3,14,15],-2),
  ([0,0,3,3,14,16],-1),
  ([0,0,3,3,14,17],-1),
  ([0,0,3,3,15,15],-1),
  ([0,0,3,3,15,16],-1),
  ([0,0,3,3,15,17],-1),
  ([0,0,13,13,13,14],1),
  ([0,0,13,13,13,15],1),
  ([0,0,13,13,14,15],1),
  ([0,0,14,14,15,15],-1),
  ([0,0,14,14,16,17],1),
  ([0,0,14,15,16,17],1),
  ([0,0,15,15,16,17],1),
  ([0,3,13,13,13,14],2),
  ([0,3,13,13,13,15],2),
  ([0,3,13,13,14,15],2),
  ([0,3,14,14,15,15],-2),
  ([0,3,14,14,16,17],2),
  ([0,3,14,15,16,17],2),
  ([0,3,15,15,16,17],2),
  ([3,3,13,13,13,14],1),
  ([3,3,13,13,13,15],1),
  ([3,3,13,13,14,15],1),
  ([3,3,14,14,15,15],-1),
  ([3,3,14,14,16,17],1),
  ([3,3,14,15,16,17],1),
  ([3,3,15,15,16,17],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem initialLongStep12 :
    sparseStep (12 : Fin 18) 4 initialLongP11 initialLongE11 = (initialLongP12, initialLongE12) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private def initialLongP13 : List (SparseTerm (Fin 18)) :=
  [([0,0,3,3,14],1),
  ([0,0,3,3,15],1)]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem initialLongStep13 :
    sparseStep (13 : Fin 18) 3 initialLongP12 initialLongE12 = (initialLongP13, []) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 16000 in
private theorem initialLongRun :
    sparseRun ([(4,5), (5,3), (6,5), (7,3), (8,4), (9,3), (10,5), (11,3), (12,4), (13,3)] : List (Fin 18 × ℕ)) [([],1)] initialLongFactors =
      (initialLongP13, []) := by
  rw [sparseRun_cons_of_step _ initialLongStep4]
  rw [sparseRun_cons_of_step _ initialLongStep5]
  rw [sparseRun_cons_of_step _ initialLongStep6]
  rw [sparseRun_cons_of_step _ initialLongStep7]
  rw [sparseRun_cons_of_step _ initialLongStep8]
  rw [sparseRun_cons_of_step _ initialLongStep9]
  rw [sparseRun_cons_of_step _ initialLongStep10]
  rw [sparseRun_cons_of_step _ initialLongStep11]
  rw [sparseRun_cons_of_step _ initialLongStep12]
  rw [sparseRun_cons_of_step _ initialLongStep13]
  rfl

end CoefficientSlices

private theorem extend_short_cycles {n : ℕ} [NeZero n] (hminn : 5 ≤ n) (hmaxn : n ≤ 8)
    (C : CycleSpokes G n) (hd : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ (v : V) (p : G.Walk v v), p.IsCycle → n ≤ p.length)
    {a : G.edgeSet → Fin 10} (ha : validOn G (kept G (cycleSet G C)) a) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  interval_cases n
  · exact extend_five G (by rw [smallFiveCoeff]; decide)
      (by rw [smallFiveOppCoeff]; decide) C hd hmin ha
  · exact extend_six G (by rw [smallSixCoeff]; decide) C hd hmin ha
  · exact extend_seven G (by rw [smallSevenCoeff]; decide) C hd hmin ha
  · exact extend_large G (by decide) (by rw [smallEightCoeff]; decide) C hd hmin ha

section LongCycle

open scoped Fin.NatCast

variable {n : ℕ} [NeZero n]

private def naturalCycleVar (i : ℕ) (b : Fin 2) : Fin (2*n) :=
  cycleVar (i : Fin n) b

private def longFactors (i k : ℕ) : List (Fin (2*n) × Fin (2*n)) :=
  (List.range' i k).flatMap (fun (j : ℕ) => cycleBlock (j : Fin n))

private def longOps (i k : ℕ) : List (Fin (2*n) × ℕ) :=
  (List.range' i k).flatMap (fun j => [(naturalCycleVar j 1,3), (naturalCycleVar j 0,4)])

omit [NeZero n] in
private theorem cycleVar_inj {i j : Fin n} {a b : Fin 2}
    (eq : cycleVar i a = cycleVar j b) : i = j ∧ a = b := by
  have hf := (cycleVarEquiv n).injective
    ((cycleVarEquiv_apply i a).trans (eq.trans (cycleVarEquiv_apply j b).symm))
  exact Prod.mk.inj hf

private theorem cyclic_gap_avoid {j s i : ℕ} (hi : 2 ≤ i) (hin : i < n) (hj : j < n)
    (hs : s ≤ 2) (hlt : i < j + s) :
    ((j + s : ℕ) : Fin n) ≠ (i : Fin n) := by
  intro he
  have hm := congrArg Fin.val he
  change (j+s) % n = i % n at hm
  rw [Nat.mod_eq_of_lt hin] at hm
  by_cases hn : j+s < n
  · rw [Nat.mod_eq_of_lt hn] at hm
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ j+s), Nat.mod_eq_of_lt (by omega)] at hm
    omega

private theorem longFactors_cons (i k : ℕ) :
    (longFactors (n := n) i (k+1)) = cycleBlock (i : Fin n) ++ longFactors (i+1) k := by
  rfl

private theorem longOps_cons (i k : ℕ) :
    (longOps (n := n) i (k+1)) =
      [(naturalCycleVar i 1,3), (naturalCycleVar i 0,4)] ++ longOps (i+1) k := by
  rfl

private theorem cycleBlock_endpoints {i : Fin n} {e : Fin (2*n) × Fin (2*n)}
    (h : e ∈ cycleBlock i) :
    (∃ s : ℕ, s ≤ 2 ∧ ∃ b : Fin 2, e.1 = cycleVar (i+(s : Fin n)) b) ∧
      ∃ s : ℕ, s ≤ 2 ∧ ∃ b : Fin 2, e.2 = cycleVar (i+(s : Fin n)) b := by
  have hx (s : ℕ) (hs : s ≤ 2) :
      ∃ d : ℕ, d ≤ 2 ∧ ∃ b : Fin 2, cycleX (i+(s : Fin n)) =
        cycleVar (i+(d : Fin n)) b := ⟨s, hs, 0, rfl⟩
  have hy (s : ℕ) (hs : s ≤ 2) :
      ∃ d : ℕ, d ≤ 2 ∧ ∃ b : Fin 2, cycleY (i+(s : Fin n)) =
        cycleVar (i+(d : Fin n)) b := ⟨s, hs, 1, rfl⟩
  have hx₀ : ∃ d : ℕ, d ≤ 2 ∧ ∃ b : Fin 2, cycleX i = cycleVar (i+(d : Fin n)) b := by
    simpa using hx 0 (by decide)
  have hy₀ : ∃ d : ℕ, d ≤ 2 ∧ ∃ b : Fin 2, cycleY i = cycleVar (i+(d : Fin n)) b := by
    simpa using hy 0 (by decide)
  simp only [cycleBlock, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hx₀, hx 1 (by decide)⟩
  · exact ⟨hx₀, hx 2 (by decide)⟩
  · exact ⟨hx₀, hy₀⟩
  · exact ⟨hx₀, hy 1 (by decide)⟩
  · exact ⟨hx₀, hy 2 (by decide)⟩
  · exact ⟨hx 1 (by decide), hy₀⟩
  · exact ⟨hy₀, hy 1 (by decide)⟩

private theorem longFactor_avoids_earlier {i j k : ℕ} (hi : 2 ≤ i) (hij : i < j)
    (hbound : j+k ≤ n) (b : Fin 2) {e : Fin (2*n) × Fin (2*n)}
    (he : e ∈ longFactors (n := n) j k) :
    naturalCycleVar (n := n) i b ≠ e.1 ∧ naturalCycleVar (n := n) i b ≠ e.2 := by
  rw [longFactors, List.mem_flatMap] at he
  obtain ⟨d, hd, he⟩ := he
  obtain ⟨hd₀, hd₁⟩ := List.mem_range'_1.mp hd
  have hn : i < n := by omega
  have no (v : Fin (2*n)) (hv : ∃ s : ℕ, s ≤ 2 ∧
      ∃ t : Fin 2, v = cycleVar ((d : Fin n)+(s : Fin n)) t) :
      naturalCycleVar (n := n) i b ≠ v := by
    obtain ⟨s, hs, t, rfl⟩ := hv
    intro h
    have hh := (cycleVar_inj h).1
    have hc : ((d+s : ℕ) : Fin n) = (d : Fin n)+(s : Fin n) := Nat.cast_add d s
    exact cyclic_gap_avoid (n := n) hi hn (by omega) hs (by omega) (hc.trans hh.symm)
  have hs := cycleBlock_endpoints he
  exact ⟨no _ hs.1, no _ hs.2⟩

private noncomputable def boundaryLine (i : ℕ) : MvPolynomial (Fin (2*n)) ℤ :=
  MvPolynomial.X (naturalCycleVar i 0) + MvPolynomial.X (naturalCycleVar i 1)

private theorem sliceMany_negate {A : Type*} [DecidableEq A] (ops : List (A × ℕ))
    (p : MvPolynomial A ℤ) : sliceMany ops (-p) = -sliceMany ops p := by
  induction ops generalizing p with
  | nil => rfl
  | cons op tail ih =>
    change sliceMany tail (slice op.1 op.2 (-p)) =
      -sliceMany tail (slice op.1 op.2 p)
    rw [map_neg, ih]

private theorem tail_transfer_single (hn : 3 ≤ n) (i : ℕ) :
    sliceMany ([(naturalCycleVar i 1,3), (naturalCycleVar i 0,4)] :
      List (Fin (2*n) × ℕ)) (boundaryLine i * differenceProduct (cycleBlock (i : Fin n))) =
      -boundaryLine (i+1) := by
  have one : (1 : Fin n) ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    change 1 % n = 0 at he
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega
  have two : (2 : Fin n) ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    change 2 % n = 0 at he
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega
  let a : Fin n := (i : Fin n)
  have nne (d : Fin n) (hd : d ≠ 0) (u v : Fin 2) :
      cycleVar a u ≠ cycleVar (a+d) v := by
    intro h
    have hi := (cycleVar_inj h).1
    exact hd (add_left_cancel (show a+d = a+0 by simpa using hi.symm))
  have h01 : cycleVar a 0 ≠ cycleVar a 1 := fun h => (by decide : (0 : Fin 2) ≠ 1)
    (cycleVar_inj h).2
  have hcast : ((i+1 : ℕ) : Fin n) = a+1 := by simp [a, Nat.cast_succ]
  change slice (cycleVar a 0) 4 (slice (cycleVar a 1) 3
    ((MvPolynomial.X (cycleVar a 0) + MvPolynomial.X (cycleVar a 1)) *
      differenceProduct (cycleBlock a))) = -boundaryLine (i+1)
  simpa only [cycleBlock, cycleX, cycleY, boundaryLine, naturalCycleVar, hcast] using
    (long_transfer_local (cycleVar a 0) (cycleVar a 1) (cycleVar (a+1) 0)
      (cycleVar (a+1) 1) (cycleVar (a+2) 0) (cycleVar (a+2) 1) h01
      (nne 1 one 0 0) (nne 1 one 0 1) (nne 2 two 0 0) (nne 2 two 0 1)
      (nne 1 one 1 0) (nne 1 one 1 1) (nne 2 two 1 0) (nne 2 two 1 1))

private theorem tail_transfer (i k : ℕ) (hi : 7 ≤ i) (hk : i+k = n) :
    sliceMany (longOps (n := n) i k)
      (boundaryLine i * differenceProduct (longFactors (n := n) i k)) =
      (-1 : MvPolynomial (Fin (2*n)) ℤ)^k * boundaryLine 0 := by
  induction k generalizing i with
  | zero =>
    have he : i = n := by omega
    subst i
    simp [longOps, longFactors, sliceMany, boundaryLine, naturalCycleVar, differenceProduct]
  | succ k ih =>
    have hdisj : ∀ op ∈ ([(naturalCycleVar i 1,3), (naturalCycleVar i 0,4)] :
        List (Fin (2*n) × ℕ)), ∀ e ∈ longFactors (n := n) (i+1) k,
          op.1 ≠ e.1 ∧ op.1 ≠ e.2 := by
      intro op hop e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      rcases hop with rfl | rfl
      · exact longFactor_avoids_earlier (by omega) (by omega) (by omega) 1 he
      · exact longFactor_avoids_earlier (by omega) (by omega) (by omega) 0 he
    rw [longOps_cons, sliceMany_append, longFactors_cons, differenceProduct_append,
      ← mul_assoc, sliceMany_factors_of_disjoint _ _ _ hdisj,
      tail_transfer_single (by omega), neg_mul, sliceMany_negate, ih (i+1) (by omega) (by omega),
      pow_succ]
    ring

private def initialLongOps : List (Fin 18 × ℕ) :=
  [(4,5),(5,3),(6,5),(7,3),(8,4),(9,3),(10,5),(11,3),(12,4),(13,3)]

private theorem initialLong_symbolic :
    sliceMany initialLongOps (differenceProduct initialLongFactors) =
      (MvPolynomial.X (0 : Fin 18)^2 * MvPolynomial.X (3 : Fin 18)^2) *
        (MvPolynomial.X (14 : Fin 18) + MvPolynomial.X (15 : Fin 18)) := by
  have h := sparseRun_sound initialLongOps [([],1)] initialLongFactors
  rw [show sparseRun initialLongOps [([],1)] initialLongFactors = _ from initialLongRun] at h
  rw [(by simp [sparseValue, sparseTermValue, sparseExponent] :
    sparseValue ([([],1)] : List (SparseTerm (Fin 18))) = 1), one_mul] at h
  rw [← h]
  simp only [initialLongP13, sparseValue, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, sparseTermValue_prepend, differenceProduct, List.prod_nil, mul_one]
  simp [sparseTermValue, sparseExponent]
  ring

private def tailBoundaryFactors : List (Fin (2*n) × Fin (2*n)) :=
  let x := fun i => naturalCycleVar (n := n) i 0
  let y := fun i => naturalCycleVar (n := n) i 1
  [(x 0,x 1),(x 0,y 0),(x 0,y 1),(x 1,y 0),(x 1,y 1),(y 0,y 1)]

private def embedHead (hn : 9 ≤ n) : Fin 18 ↪ Fin (2*n) :=
  Fin.castLEEmb (by omega)

private theorem embedHead_var (hn : 9 ≤ n) (j : ℕ) (hj : j < 9) (b : Fin 2) :
    embedHead hn (naturalCycleVar (n := 9) j b) = naturalCycleVar (n := n) j b := by
  apply Fin.ext
  change 2 * (j % 9) + b.val = 2 * (j % n) + b.val
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega : j < n)]

private theorem firstSevenFactors_map (hn : 9 ≤ n) :
    longFactors (n := n) 0 7 =
      (longFactors (n := 9) 0 7).map
        (fun e => (embedHead hn e.1,embedHead hn e.2)) := by
  rw [longFactors, longFactors, List.map_flatMap]
  apply List.flatMap_congr
  intro j hj
  have h := (List.mem_range'_1.mp hj).2
  have e₀ (b : Fin 2) := embedHead_var hn j (by omega : j < 9) b
  have e₁ (b : Fin 2) : embedHead hn (cycleVar ((j : Fin 9)+1) b) =
      cycleVar ((j : Fin n)+1) b := by
    simpa only [naturalCycleVar, Nat.cast_succ] using
      embedHead_var hn (j+1) (by omega : j+1 < 9) b
  have e₂ (b : Fin 2) : embedHead hn (cycleVar ((j : Fin 9)+2) b) =
      cycleVar ((j : Fin n)+2) b := by
    simpa only [naturalCycleVar, Nat.cast_add, Nat.cast_ofNat] using
      embedHead_var hn (j+2) (by omega : j+2 < 9) b
  simp only [cycleBlock, cycleX, cycleY, List.map_cons, List.map_nil, e₁, e₂]
  change _ = _
  simp only [naturalCycleVar] at e₀
  simp only [e₀]

private theorem boundaryFactors_map (hn : 9 ≤ n) :
    (tailBoundaryFactors (n := 9)).map (fun e => (embedHead hn e.1,embedHead hn e.2)) =
      tailBoundaryFactors (n := n) := by
  simp only [tailBoundaryFactors, List.map_cons, List.map_nil, embedHead_var hn 0 (by decide),
    embedHead_var hn 1 (by decide)]

private theorem finRange_eq_range_cast :
    List.finRange n = (List.range' 0 n).map (fun i : ℕ => (i : Fin n)) := by
  refine List.ext_getElem (by simp) ?_
  intro i hi₁ hi₂
  apply Fin.ext
  simp only [List.getElem_finRange, Fin.val_cast, List.getElem_map, List.getElem_range',
    Nat.one_mul, Nat.zero_add, Fin.val_natCast]
  exact (Nat.mod_eq_of_lt (by simpa using hi₁)).symm

private theorem cycleFactors_split (hn : 9 ≤ n) :
    cyclePairs n = longFactors 0 7 ++ longFactors 7 (n-7) := by
  have he : List.range' 0 n = List.range' 0 7 ++ List.range' 7 (n-7) := by
    symm
    simpa only [Nat.zero_add, Nat.add_sub_of_le (show 7 ≤ n by omega)] using
      (List.range'_append_1 (s := 0) (m := 7) (n := n-7))
  simp [cyclePairs, finRange_eq_range_cast, longFactors, List.flatMap_map, he, List.flatMap_append]

private theorem differenceProduct_perm {A : Type*} {l r : List (A × A)} (h : l.Perm r) :
    differenceProduct l = differenceProduct r := by
  unfold differenceProduct
  exact (h.map (fun (e : A × A) => (MvPolynomial.X e.1 - MvPolynomial.X e.2 : MvPolynomial A ℤ))).prod_eq

private theorem prefix_factor_perm :
    (longFactors (n := 9) 0 7).Perm (initialLongFactors ++ tailBoundaryFactors (n := 9)) := by
  decide +kernel

private def headOps (hn : 9 ≤ n) : List (Fin (2*n) × ℕ) :=
  initialLongOps.map (fun p => (embedHead hn p.1,p.2))

private def headFactors (hn : 9 ≤ n) : List (Fin (2*n) × Fin (2*n)) :=
  initialLongFactors.map (fun e => (embedHead hn e.1,embedHead hn e.2))

private noncomputable def boundaryWeight : MvPolynomial (Fin (2*n)) ℤ :=
  MvPolynomial.X (naturalCycleVar 0 0)^2 * MvPolynomial.X (naturalCycleVar 1 1)^2

private theorem headPreface (hn : 9 ≤ n) :
    differenceProduct (longFactors (n := n) 0 7) =
      differenceProduct (headFactors hn) * differenceProduct (tailBoundaryFactors (n := n)) := by
  rw [firstSevenFactors_map hn]
  rw [differenceProduct_perm (prefix_factor_perm.map
    (fun e => (embedHead hn e.1,embedHead hn e.2)))]
  rw [List.map_append, differenceProduct_append, boundaryFactors_map hn]
  rfl

private theorem head_slice (hn : 9 ≤ n) :
    sliceMany (headOps hn) (differenceProduct (headFactors hn)) =
      boundaryWeight * boundaryLine 7 := by
  unfold headOps headFactors
  rw [← rename_differenceProduct, sliceMany_rename, initialLong_symbolic]
  simp only [map_mul, map_pow, map_add, MvPolynomial.rename_X]
  have e₀ := embedHead_var hn 0 (by decide) 0
  have e₃ := embedHead_var hn 1 (by decide) 1
  have e₁₄ := embedHead_var hn 7 (by decide) 0
  have e₁₅ := embedHead_var hn 7 (by decide) 1
  change embedHead hn 0 = naturalCycleVar (n := n) 0 0 at e₀
  change embedHead hn 3 = naturalCycleVar (n := n) 1 1 at e₃
  change embedHead hn 14 = naturalCycleVar (n := n) 7 0 at e₁₄
  change embedHead hn 15 = naturalCycleVar (n := n) 7 1 at e₁₅
  rw [e₀,e₃,e₁₄,e₁₅]
  rfl

private theorem headOps_indices (hn : 9 ≤ n) {op : Fin (2*n) × ℕ} (h : op ∈ headOps hn) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 6 ∧ ∃ b : Fin 2, op.1 = naturalCycleVar j b := by
  rw [headOps, List.mem_map] at h
  obtain ⟨p,hp,rfl⟩ := h
  simp only [initialLongOps, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by decide, by decide, 0, embedHead_var hn 2 (by decide) 0⟩
  · exact ⟨2, by decide, by decide, 1, embedHead_var hn 2 (by decide) 1⟩
  · exact ⟨3, by decide, by decide, 0, embedHead_var hn 3 (by decide) 0⟩
  · exact ⟨3, by decide, by decide, 1, embedHead_var hn 3 (by decide) 1⟩
  · exact ⟨4, by decide, by decide, 0, embedHead_var hn 4 (by decide) 0⟩
  · exact ⟨4, by decide, by decide, 1, embedHead_var hn 4 (by decide) 1⟩
  · exact ⟨5, by decide, by decide, 0, embedHead_var hn 5 (by decide) 0⟩
  · exact ⟨5, by decide, by decide, 1, embedHead_var hn 5 (by decide) 1⟩
  · exact ⟨6, by decide, by decide, 0, embedHead_var hn 6 (by decide) 0⟩
  · exact ⟨6, by decide, by decide, 1, embedHead_var hn 6 (by decide) 1⟩

private theorem longOps_indices {i k : ℕ} {op : Fin (2*n) × ℕ}
    (h : op ∈ longOps (n := n) i k) :
    ∃ j : ℕ, i ≤ j ∧ j < i+k ∧ ∃ b : Fin 2, op.1 = naturalCycleVar j b := by
  rw [longOps, List.mem_flatMap] at h
  obtain ⟨j,hj,ho⟩ := h
  obtain ⟨hl,hr⟩ := List.mem_range'_1.mp hj
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl
  · exact ⟨j, hl, hr, 1, rfl⟩
  · exact ⟨j, hl, hr, 0, rfl⟩

private theorem naturalCycleVar_ne {i j : ℕ} (hi : i < n) (hj : j < n)
    (hne : i ≠ j) (a b : Fin 2) :
    naturalCycleVar (n := n) i a ≠ naturalCycleVar (n := n) j b := by
  intro eq
  have he := congrArg Fin.val (cycleVar_inj eq).1
  change i % n = j % n at he
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  exact hne he

private theorem boundaryFactors_avoid (j : ℕ) (hj : 2 ≤ j) (hjn : j < n) (b : Fin 2)
    {e : Fin (2*n) × Fin (2*n)} (he : e ∈ tailBoundaryFactors (n := n)) :
    naturalCycleVar (n := n) j b ≠ e.1 ∧ naturalCycleVar (n := n) j b ≠ e.2 := by
  have h₀ (d : Fin 2) : naturalCycleVar (n := n) j b ≠ naturalCycleVar (n := n) 0 d :=
    naturalCycleVar_ne hjn (by omega) (by omega) b d
  have h₁ (d : Fin 2) : naturalCycleVar (n := n) j b ≠ naturalCycleVar (n := n) 1 d :=
    naturalCycleVar_ne hjn (by omega) (by omega) b d
  simp only [tailBoundaryFactors, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨h₀ _,h₁ _⟩
  · exact ⟨h₀ _,h₀ _⟩
  · exact ⟨h₀ _,h₁ _⟩
  · exact ⟨h₁ _,h₀ _⟩
  · exact ⟨h₁ _,h₁ _⟩
  · exact ⟨h₀ _,h₁ _⟩

private theorem sliceMany_mul_of_var_absent {A : Type*} [DecidableEq A]
    (ops : List (A × ℕ)) (p q : MvPolynomial A ℤ) (h : ∀ op ∈ ops, op.1 ∉ q.vars) :
    sliceMany ops (p*q) = sliceMany ops p * q := by
  induction ops generalizing p with
  | nil => rfl
  | cons op t ih =>
    change sliceMany t (slice op.1 op.2 (p*q)) = sliceMany t (slice op.1 op.2 p) * q
    rw [slice_mul_of_var_absent _ _ _ _ (h op List.mem_cons_self)]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem sliceMany_sign {A : Type*} [DecidableEq A] (ops : List (A × ℕ)) :
    ∀ (k : ℕ) (p : MvPolynomial A ℤ),
      sliceMany ops ((-1)^k*p) = (-1)^k * sliceMany ops p := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro p
    rw [pow_succ, mul_neg_one, neg_mul, sliceMany_negate, ih, neg_mul]

private def finalOps : List (Fin (2*n) × ℕ) :=
  [(naturalCycleVar 0 1,3),(naturalCycleVar 0 0,4),
    (naturalCycleVar 1 0,2),(naturalCycleVar 1 1,2)]

private def allLongOps (hn : 9 ≤ n) : List (Fin (2*n) × ℕ) :=
  headOps hn ++ longOps 7 (n-7) ++ finalOps

private theorem final_slice (hn : 9 ≤ n) :
    sliceMany (finalOps (n := n))
      (boundaryWeight * boundaryLine 0 * differenceProduct tailBoundaryFactors) = -1 := by
  have cross (a b : Fin 2) :
      naturalCycleVar (n := n) 0 a ≠ naturalCycleVar (n := n) 1 b :=
    naturalCycleVar_ne (by omega) (by omega) (by decide) a b
  have same (i : ℕ) : naturalCycleVar (n := n) i 0 ≠ naturalCycleVar (n := n) i 1 :=
    fun eq => (by decide : (0 : Fin 2) ≠ 1) (cycleVar_inj eq).2
  exact long_tail_local (naturalCycleVar 0 0) (naturalCycleVar 0 1) (naturalCycleVar 1 0)
    (naturalCycleVar 1 1) (same 0) (cross 0 0) (cross 0 1) (cross 1 0) (cross 1 1) (same 1)

private theorem allLongOps_slice (hn : 9 ≤ n) :
    sliceMany (allLongOps hn) (differenceProduct (cyclePairs n)) =
      (-1 : MvPolynomial (Fin (2*n)) ℤ)^(n-7) * (-1) := by
  have htr : 7 + (n-7) = n := by omega
  have headDisj : ∀ op ∈ headOps hn, ∀ e ∈ tailBoundaryFactors ++ longFactors 7 (n-7),
      op.1 ≠ e.1 ∧ op.1 ≠ e.2 := by
    intro op ho e he
    obtain ⟨j, hj, hj₆, b, hb⟩ := headOps_indices hn ho
    rw [hb]
    rcases List.mem_append.mp he with hl | hr
    · exact boundaryFactors_avoid j hj (by omega) b hl
    · exact longFactor_avoids_earlier hj (by omega) htr.le b hr
  have tailDisj : ∀ op ∈ longOps (n := n) 7 (n-7),
      op.1 ∉ (boundaryWeight * differenceProduct tailBoundaryFactors).vars := by
    intro op ho
    obtain ⟨j, hj, hjn, b, hb⟩ := longOps_indices ho
    rw [hb]
    have hx : naturalCycleVar (n := n) j b ≠ naturalCycleVar (n := n) 0 0 :=
      naturalCycleVar_ne (by omega) (by omega) (by omega) b 0
    have hy : naturalCycleVar (n := n) j b ≠ naturalCycleVar (n := n) 1 1 :=
      naturalCycleVar_ne (by omega) (by omega) (by omega) b 1
    apply absent_mul (absent_mul (absent_pow (absent_X hx) _) (absent_pow (absent_X hy) _))
    have h : ∀ e ∈ tailBoundaryFactors (n := n),
        naturalCycleVar j b ≠ e.1 ∧ naturalCycleVar j b ≠ e.2 :=
      fun e he => boundaryFactors_avoid j (by omega) (by omega) b he
    clear hx hy
    generalize tailBoundaryFactors (n := n) = l at h ⊢
    induction l with
    | nil => simp [differenceProduct, MvPolynomial.vars_one]
    | cons e t ih =>
      have hd := h e List.mem_cons_self
      change naturalCycleVar j b ∉
        ((MvPolynomial.X e.1 - MvPolynomial.X e.2) * differenceProduct t).vars
      exact absent_mul (absent_sub (absent_X hd.1) (absent_X hd.2))
        (ih (fun e he => h e (List.mem_cons_of_mem _ he)))
  rw [allLongOps, sliceMany_append, sliceMany_append, cycleFactors_split hn,
    differenceProduct_append, headPreface hn, mul_assoc, ← differenceProduct_append,
    sliceMany_factors_of_disjoint _ _ _ headDisj, head_slice hn, differenceProduct_append]
  have rearrange :
      (boundaryWeight (n := n) * boundaryLine 7) *
       (differenceProduct tailBoundaryFactors * differenceProduct (longFactors 7 (n-7))) =
      (boundaryLine 7 * differenceProduct (longFactors 7 (n-7))) *
        (boundaryWeight * differenceProduct tailBoundaryFactors) := by ring
  rw [rearrange, sliceMany_mul_of_var_absent _ _ _ tailDisj,
    tail_transfer 7 (n-7) (by omega) htr, mul_assoc]
  have rearrange' : boundaryLine (n := n) 0 * (boundaryWeight * differenceProduct tailBoundaryFactors) =
      boundaryWeight * boundaryLine 0 * differenceProduct tailBoundaryFactors := by ring
  rw [rearrange', sliceMany_sign, final_slice hn]

private def canonicalX (j : ℕ) : ℕ :=
  if j = 1 then 2 else if j = 2 ∨ j = 3 ∨ j = 5 then 5 else 4

private def canonicalY (j : ℕ) : ℕ := if j = 1 then 2 else 3

private def canonicalOps (i k : ℕ) : List (Fin (2*n) × ℕ) :=
  (List.range' i k).flatMap (fun j =>
    [(naturalCycleVar j 0, canonicalX j), (naturalCycleVar j 1, canonicalY j)])

private theorem canonicalOps_append (i k l : ℕ) :
    canonicalOps (n := n) i k ++ canonicalOps (i+k) l = canonicalOps i (k+l) := by
  rw [canonicalOps, canonicalOps, ← List.flatMap_append, List.range'_append_1]
  rfl

private theorem canonicalOps_embed (hn : 9 ≤ n) {i k : ℕ} (h : i+k ≤ 9) :
    (canonicalOps (n := 9) i k).map (fun p => (embedHead hn p.1,p.2)) =
      canonicalOps (n := n) i k := by
  rw [canonicalOps, canonicalOps, List.map_flatMap]
  apply List.flatMap_congr
  intro j hj
  have hlt : j < 9 := ((List.mem_range'_1.mp hj).2).trans_le h
  simp only [List.map_cons, List.map_nil, embedHead_var hn j hlt]

private theorem tail_ops_perm (i k : ℕ) (hi : 7 ≤ i) :
    (longOps (n := n) i k).Perm (canonicalOps (n := n) i k) := by
  induction k generalizing i with
  | zero => exact .refl []
  | succ k ih =>
    have hx : canonicalX i = 4 := by
      simp [canonicalX, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, show i ≠ 5 by omega]
    have hy : canonicalY i = 3 := by simp [canonicalY, show i ≠ 1 by omega]
    rw [longOps_cons]
    change ([(naturalCycleVar i 1,3),(naturalCycleVar i 0,4)] ++ longOps (i+1) k).Perm
      ([(naturalCycleVar i 0,canonicalX i),(naturalCycleVar i 1,canonicalY i)] ++ canonicalOps (i+1) k)
    rw [hx,hy]
    exact (List.Perm.swap _ _ []).append (ih _ (by omega))

private theorem canonicalOps_full (hn : 9 ≤ n) :
    (canonicalOps (n := n) 0 n).Perm (exponentOps (longCycleExponents n)) := by
  let pairs := (List.finRange n) ×ˢ ([0,1] : List (Fin 2))
  let F (j : Fin (2*n)) := (j,longCycleExponents n j)
  have hP : (pairs.map (cycleVarEquiv n)).Perm (List.finRange (2*n)) := by
    have hNd : pairs.Nodup := (List.nodup_finRange n).product (by decide)
    refine (List.perm_ext_iff_of_nodup (hNd.map (cycleVarEquiv n).injective)
      (List.nodup_finRange (2*n))).mpr ?_
    intro j
    obtain ⟨⟨i,b⟩,rfl⟩ := (cycleVarEquiv n).surjective j
    have hb : b ∈ ([0,1] : List (Fin 2)) := by fin_cases b <;> decide
    simp [pairs, List.mem_finRange, hb]
  have hx (j : ℕ) (hj : j < n) : F (naturalCycleVar j 0) =
      (naturalCycleVar j 0,canonicalX j) := by
    have aux (a : ℕ) (ha : a < n) : (j : Fin n) = (a : Fin n) ↔ j = a := by
      simp [Fin.ext_iff, Fin.val_natCast, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt ha]
    have h₁ : (j : Fin n) = 1 ↔ j = 1 := aux 1 (by omega)
    have h₂ : (j : Fin n) = 2 ↔ j = 2 := aux 2 (by omega)
    have h₃ : (j : Fin n) = 3 ↔ j = 3 := aux 3 (by omega)
    have h₅ : (j : Fin n) = 5 ↔ j = 5 := aux 5 (by omega)
    change (cycleX (j : Fin n), longCycleExponents n (cycleX (j : Fin n))) = _
    rw [longCycleExponents_x]
    simp only [canonicalX, cycleX, naturalCycleVar, h₁, h₂, h₃, h₅]
  have hy (j : ℕ) (hj : j < n) : F (naturalCycleVar j 1) =
      (naturalCycleVar j 1,canonicalY j) := by
    have aux : (j : Fin n) = (1 : Fin n) ↔ j = 1 := by
      simp [Fin.ext_iff, Fin.val_natCast, Nat.mod_eq_of_lt hj,
        Nat.mod_eq_of_lt (show 1 < n by omega)]
    change (cycleY (j : Fin n), longCycleExponents n (cycleY (j : Fin n))) = _
    rw [longCycleExponents_y]
    simp only [aux, canonicalY, cycleY, naturalCycleVar]
  have heq : (pairs.map (cycleVarEquiv n)).map F = canonicalOps (n := n) 0 n := by
    change List.map F (List.map (cycleVarEquiv n)
      ((List.finRange n).flatMap (fun a => ([0,1] : List (Fin 2)).map (fun b => (a,b))))) = _
    simp only [finRange_eq_range_cast, List.map_flatMap, List.flatMap_map,
      List.map_cons, List.map_nil, cycleVarEquiv_apply, canonicalOps]
    apply List.flatMap_congr
    intro j hj
    have hlt : j < n := by simpa using (List.mem_range'_1.mp hj).2
    exact congrArg₂ (fun a b => [a,b]) (hx j hlt) (hy j hlt)
  rw [← heq]
  exact hP.map F

private theorem all_long_ops_perm (hn : 9 ≤ n) :
    (allLongOps hn).Perm (exponentOps (longCycleExponents n)) := by
  have hh : headOps hn = canonicalOps (n := n) 2 5 := by
    unfold headOps
    rw [show initialLongOps = canonicalOps (n := 9) 2 5 by decide]
    exact canonicalOps_embed hn (by decide)
  have hf : (finalOps (n := n)).Perm (canonicalOps 0 2) := by
    have he : finalOps (n := n) =
        (finalOps (n := 9)).map (fun p => (embedHead hn p.1,p.2)) := by
      simp only [finalOps, List.map_cons, List.map_nil, embedHead_var hn 0 (by decide),
        embedHead_var hn 1 (by decide)]
    rw [he, ← canonicalOps_embed hn (i := 0) (k := 2) (by decide)]
    exact (show (finalOps (n := 9)).Perm (canonicalOps (n := 9) 0 2) by decide).map _
  unfold allLongOps
  rw [hh]
  have hp := ((List.Perm.refl (canonicalOps (n := n) 2 5)).append
    (tail_ops_perm 7 (n-7) (by decide))).append hf
  refine hp.trans ((List.perm_append_comm ..).trans ?_)
  rw [← List.append_assoc, canonicalOps_append, canonicalOps_append]
  have he : 2+5+(n-7) = n := by omega
  simpa only [he] using canonicalOps_full hn

private theorem longCycleCoeff (hn : 9 ≤ n) :
    (differenceProduct (cyclePairs n)).coeff
      (Finsupp.equivFunOnFinite.symm (longCycleExponents n)) ≠ 0 := by
  have hperm := all_long_ops_perm hn
  have hnd : ((allLongOps hn).map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr (by
      rw [exponentOps_indices]
      exact List.nodup_finRange (2*n))
  have he : sliceExponents (allLongOps hn) = sliceExponents (exponentOps (longCycleExponents n)) :=
    (hperm.map (fun (op : Fin (2*n) × ℕ) => Finsupp.single op.1 op.2)).sum_eq
  have hc := coeff_sliceMany (allLongOps hn) (differenceProduct (cyclePairs n)) 0 hnd (by simp)
  have hmap : (MvPolynomial.C ((-1 : ℤ)^(n-7) * (-1)) : MvPolynomial (Fin (2*n)) ℤ) =
      (-1)^(n-7) * (-1) := by simp
  rw [allLongOps_slice hn, ← hmap, MvPolynomial.coeff_C, if_pos rfl, he, exponentOps_sum,
    zero_add] at hc
  rw [← hc]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)

end LongCycle

end StrongEdgeStep

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R1.H1 := by
  classical
  intro V _ G _ hlo hhi
  by_cases h : G.maxDegree = 2
  · obtain ⟨c, hc⟩ := StrongEdgeStep.strong_of_maxDegree_two G h.le
    refine ⟨5, c, hc, ?_, ?_⟩ <;> rw [h] <;> decide
  · have h₃ : G.maxDegree = 3 := by omega
    suffices ∃ c : G.edgeSet → Fin 10,
        OMA.S_opg_strong_edge_colouring_conjecture.IsStrongEdgeColouring G c by
      obtain ⟨c, hc⟩ := this
      refine ⟨10, c, hc, ?_, ?_⟩ <;> rw [h₃] <;> decide
    refine StrongEdgeStep.ten_from_regular G ?_ (fun v => (G.degree_le_maxDegree v).trans hhi)
    intro H _ hregular hnonempty hsmaller
    obtain ⟨v, p, hp, hshortest⟩ :=
      StrongEdgeStep.regular_has_shortest_cycle H hregular hnonempty
    have hn := hp.three_le_length
    have : NeZero p.length := ⟨by omega⟩
    have hmin (w : V) (q : H.Walk w w) (hq : q.IsCycle) : p.length ≤ q.length := by
      rw [← hshortest]
      exact H.girth_le_length hq
    obtain ⟨C, _⟩ := StrongEdgeStep.cycle_has_spokes H hn (StrongEdgeStep.cycleVertices H hp)
      hregular (StrongEdgeStep.cycleVertices_adj H hp) hmin
    have hd (w : V) : H.degree w ≤ 3 := by
      by_cases hw : w ∈ H.support
      · exact (hregular w hw).le
      · have hz : ¬ 0 < H.degree w := fun h => hw ((H.degree_pos_iff_mem_support w).mp h)
        omega
    obtain ⟨a, ha⟩ := hsmaller (StrongEdgeStep.cycleSet H C)
      ⟨C.vertex 0, StrongEdgeStep.cycle_vertex_mem H C 0, C.vertex (0 + 1), C.ring 0⟩
    obtain ⟨b, hb⟩ := StrongEdgeStep.lift_outside H a ha 0
    by_cases htriangle : p.length = 3
    · exact StrongEdgeStep.extend_triangle H C htriangle hd hb
    by_cases hsquare : p.length = 4
    · exact StrongEdgeStep.extend_square_of_length H hsquare C hd hb
    by_cases hsmall : p.length ≤ 8
    · exact StrongEdgeStep.extend_short_cycles H (by omega) hsmall C hd hmin hb
    exact StrongEdgeStep.extend_large H (by omega)
      (StrongEdgeStep.longCycleCoeff (by omega)) C hd hmin hb

