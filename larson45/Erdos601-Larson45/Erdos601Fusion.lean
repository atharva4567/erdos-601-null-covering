import Std

namespace Erdos601

private def survives (available : V → Prop) (removes : I → V → Prop) (i : I) :
    V → Prop :=
  fun v => available v ∧ ¬ removes i v

/-- If each available vertex is removed by at most one choice and a property is
monotone and prime under binary unions, at most one choice can destroy it. -/
theorem at_most_one_bad_pruning_choice
    (good : (V → Prop) → Prop) (available : V → Prop) (removes : I → V → Prop)
    (hmono : ∀ S T, (∀ v, S v → T v) → good S → good T)
    (hprime : ∀ S T, good (fun v => S v ∨ T v) → good S ∨ good T)
    (hgood : good available)
    (hunique : ∀ i j v, available v → removes i v → removes j v → i = j)
    {i j : I} (hi : ¬ good (survives available removes i))
    (hj : ¬ good (survives available removes j)) : i = j := by
  classical
  apply Classical.byContradiction
  intro hne
  have hunion : good (fun v => survives available removes i v ∨ survives available removes j v) := by
    apply hmono available
    · intro v hv
      by_cases hrem : removes i v
      · exact Or.inr ⟨hv, fun hrem' => hne (hunique i j v hv hrem hrem')⟩
      · exact Or.inl ⟨hv, hrem⟩
    · exact hgood
  exact (hprime _ _ hunion).elim hi hj

/-- A monotone property prime under binary unions that fails on the empty
set must hold on a member of any finite cover witnessing that property. -/
theorem good_member_of_finite_cover {V : Type u}
    (good : (V → Prop) → Prop) (parts : List (V → Prop))
    (hmono : ∀ S T, (∀ v, S v → T v) → good S → good T)
    (hprime : ∀ S T, good (fun v => S v ∨ T v) → good S ∨ good T)
    (emptyBad : ¬ good (fun _ => False))
    (coverGood : good (fun v => ∃ S, S ∈ parts ∧ S v)) :
    ∃ S, S ∈ parts ∧ good S := by
  induction parts with
  | nil =>
    exact False.elim (emptyBad (hmono _ _ (by simp) coverGood))
  | cons first parts ih =>
    have combined : good (fun v => first v ∨ ∃ S, S ∈ parts ∧ S v) := by
      apply hmono _ _ _ coverGood
      rintro v ⟨S, hmem, hv⟩
      rcases List.mem_cons.mp hmem with h | h
      · exact Or.inl (h ▸ hv)
      · exact Or.inr ⟨S, h, hv⟩
    rcases hprime _ _ combined with hFirst | hTail
    · exact ⟨first, List.mem_cons_self, hFirst⟩
    · obtain ⟨S, hmem, hS⟩ := ih hTail
      exact ⟨S, List.mem_cons_of_mem first hmem, hS⟩

/-- Well-ordered requests can be met simultaneously if every request can be met
by a choice compatible with all preceding choices. -/
theorem select_compatible_with_predecessors {Stage : Type u} {Vertex : Type v}
    (before : Stage → Stage → Prop) (wf : WellFounded before)
    (eligible : Stage → Vertex → Prop) (compatible : Vertex → Vertex → Prop)
    (fresh : ∀ i, ∀ previous : {j // before j i} → Vertex,
      ∃ v, eligible i v ∧ ∀ j, compatible v (previous j)) :
    ∃ choose : Stage → Vertex,
      (∀ i, eligible i (choose i)) ∧
        (∀ i j, before j i → compatible (choose i) (choose j)) := by
  classical
  let next (i : Stage) (previous : ∀ j, before j i → Vertex) : Vertex :=
    Classical.choose (fresh i fun j => previous j.val j.property)
  let choose := wf.fix (C := fun _ => Vertex) next
  have hstep (i : Stage) :
      eligible i (choose i) ∧ ∀ j, before j i → compatible (choose i) (choose j) := by
    have heq : choose i = next i (fun j _ => choose j) := wf.fix_eq next i
    have h := Classical.choose_spec (fresh i fun j => choose j.val)
    refine ⟨heq.symm ▸ h.1, ?_⟩
    intro j hj
    rw [heq]
    exact h.2 ⟨j, hj⟩
  exact ⟨choose, fun i => (hstep i).1, fun i => (hstep i).2⟩

/-- Well-ordered requests can be met with pairwise distinct labels if every request
can avoid the labels of an arbitrary choice for all preceding requests. -/
theorem select_with_distinct_labels {Stage : Type u} {Vertex : Type v} {Label : Type w}
    (before : Stage → Stage → Prop) (wf : WellFounded before)
    (connected : ∀ i j, i ≠ j → before i j ∨ before j i)
    (eligible : Stage → Vertex → Prop) (label : Vertex → Label)
    (fresh : ∀ i, ∀ previous : {j // before j i} → Vertex,
      ∃ v, eligible i v ∧ ∀ j, label v ≠ label (previous j)) :
    ∃ choose : Stage → Vertex,
      (∀ i, eligible i (choose i)) ∧
        (∀ ⦃i j⦄, label (choose i) = label (choose j) → i = j) := by
  obtain ⟨choose, heligible, hchoice⟩ :=
    select_compatible_with_predecessors before wf eligible
      (fun v w => label v ≠ label w) fresh
  refine ⟨choose, heligible, ?_⟩
  intro i j heq
  apply Classical.byContradiction
  intro hne
  rcases connected i j hne with hij | hji
  · exact hchoice j i hij heq.symm
  · exact hchoice i j hji heq

private def IsResidualRoot {V : Type u} (ancestor : V → V → Prop)
    (keep : V → Prop) (root vertex : V) : Prop :=
  keep root ∧ (root = vertex ∨ ancestor root vertex) ∧
    ∀ prior, ancestor prior root → ¬ keep prior

/-- In a rooted forest, comparable vertices of an induced subforest have
the same residual root, even when intermediate ancestors were removed. -/
theorem residual_roots_agree_along_ancestor {V : Type u}
    (ancestor : V → V → Prop) (keep : V → Prop)
    (wf : WellFounded ancestor)
    (trans : ∀ {x y z}, ancestor x y → ancestor y z → ancestor x z)
    (chain : ∀ {x y z}, ancestor x z → ancestor y z →
      x = y ∨ ancestor x y ∨ ancestor y x) :
    ∃ root : {v // keep v} → V,
      (∀ v, IsResidualRoot ancestor keep (root v) v.val) ∧
      (∀ x y, ancestor x.val y.val → root x = root y) := by
  classical
  have existsRoot (v : V) : keep v → ∃ root, IsResidualRoot ancestor keep root v := by
    induction v using wf.induction with
    | h v ih =>
      intro hv
      by_cases hasPrior : ∃ prior, ancestor prior v ∧ keep prior
      · rcases hasPrior with ⟨prior, hpv, hp⟩
        rcases ih prior hpv hp with ⟨root, hr, hrel, hno⟩
        refine ⟨root, hr, Or.inr ?_, hno⟩
        rcases hrel with rfl | hrel
        · exact hpv
        · exact trans hrel hpv
      · exact ⟨v, hv, Or.inl rfl, fun prior hpv hp => hasPrior ⟨prior, hpv, hp⟩⟩
  let root (v : {v // keep v}) := Classical.choose (existsRoot v.val v.property)
  have spec (v : {v // keep v}) : IsResidualRoot ancestor keep (root v) v.val :=
    Classical.choose_spec (existsRoot v.val v.property)
  refine ⟨root, spec, ?_⟩
  intro x y hxy
  have hx : ancestor (root x) y.val := by
    rcases (spec x).2.1 with heq | harr
    · rw [heq]
      exact hxy
    · exact trans harr hxy
  rcases (spec y).2.1 with heq | harr
  · have h := (spec y).2.2 (root x)
    rw [heq] at h
    exact False.elim (h hx (spec x).1)
  · rcases chain hx harr with heq | hlt | hgt
    · exact heq
    · exact False.elim ((spec y).2.2 _ hlt (spec x).1)
    · exact False.elim ((spec x).2.2 _ hgt (spec y).1)

/-- If two vertices are comparable, any roots of cones containing them
are comparable or equal. -/
theorem cone_roots_comparable_of_vertices_comparable {V : Type u}
    (ancestor : V → V → Prop)
    (trans : ∀ {x y z}, ancestor x y → ancestor y z → ancestor x z)
    (chain : ∀ {x y z}, ancestor x z → ancestor y z →
      x = y ∨ ancestor x y ∨ ancestor y x)
    {r s x y : V}
    (hx : r = x ∨ ancestor r x) (hy : s = y ∨ ancestor s y)
    (hxy : ancestor x y ∨ ancestor y x) :
    r = s ∨ ancestor r s ∨ ancestor s r := by
  have compareAt {r s z : V} (hr : r = z ∨ ancestor r z)
      (hs : s = z ∨ ancestor s z) :
      r = s ∨ ancestor r s ∨ ancestor s r := by
    rcases hr with rfl | hr
    · rcases hs with rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hs)
    · rcases hs with rfl | hs
      · exact Or.inr (Or.inl hr)
      · exact chain hr hs
  have extend {r x y : V} (hr : r = x ∨ ancestor r x)
      (hxy : ancestor x y) : r = y ∨ ancestor r y := by
    rcases hr with rfl | hr
    · exact Or.inr hxy
    · exact Or.inr (trans hr hxy)
  rcases hxy with hxy | hyx
  · exact compareAt (extend hx hxy) hy
  · exact compareAt hx (extend hy hyx)

def ColumnPrecedes {I : Type u} {V : Type v} (ancestor : V → V → Prop)
    (inColumn : I → V → Prop) (i j : I) : Prop :=
  ∃ x, inColumn i x ∧ ∀ y, inColumn j y → ancestor x y

theorem column_precedes_transitive {I : Type u} {V : Type v}
    (ancestor : V → V → Prop)
    (trans : ∀ {x y z}, ancestor x y → ancestor y z → ancestor x z)
    (inColumn : I → V → Prop) {i j k : I}
    (hij : ColumnPrecedes ancestor inColumn i j)
    (hjk : ColumnPrecedes ancestor inColumn j k) :
    ColumnPrecedes ancestor inColumn i k := by
  obtain ⟨x, hxi, hx⟩ := hij
  obtain ⟨y, hyj, hy⟩ := hjk
  exact ⟨x, hxi, fun z hzk => trans (hx y hyj) (hy z hzk)⟩

theorem no_increasing_column_chain {I : Type u} {V : Type v}
    (ancestor : V → V → Prop) (inColumn : I → V → Prop)
    (noBranch : ¬ ∃ v : Nat → V, ∀ n, ancestor (v n) (v (n+1))) :
    ¬ ∃ i : Nat → I, ∀ n, ColumnPrecedes ancestor inColumn (i n) (i (n+1)) := by
  rintro ⟨i, hi⟩
  let v (n : Nat) := Classical.choose (hi n)
  have hv (n : Nat) : inColumn (i n) (v n) ∧
      ∀ y, inColumn (i (n+1)) y → ancestor (v n) y := Classical.choose_spec (hi n)
  exact noBranch ⟨v, fun n => (hv n).2 (v (n+1)) (hv (n+1)).1⟩

/-- Clean points in a residual column lie in different rooted components.
Here the root function and its ancestor property come from the residual forest. -/
theorem component_root_injective_on_clean_pool {V : Type u}
    (ancestor : V → V → Prop) (pool kernel : V → Prop) (root : V → V)
    (antichain : ∀ {x y}, pool x → pool y → ancestor x y → False)
    (clean : ∀ {r x y}, ¬ kernel r → pool x → pool y →
      ancestor r x → ancestor r y → x = y)
    (rootOf : ∀ x, root x = x ∨ ancestor (root x) x)
    (avoidsKernel : ∀ x, ¬ kernel (root x))
    {x y : V} (hx : pool x) (hy : pool y) (sameRoot : root x = root y) :
    x = y := by
  have hyRoot : root x = y ∨ ancestor (root x) y := sameRoot.symm ▸ rootOf y
  rcases rootOf x with ex | ax
  · rcases hyRoot with ey | ay
    · exact ex.symm.trans ey
    · exact False.elim (antichain hx hy (ex ▸ ay))
  · rcases hyRoot with ey | ay
    · exact False.elim (antichain hy hx (ey ▸ ax))
    · exact clean (avoidsKernel x) hx hy ax ay

/-- A requirement with a witness outside any finite list is dense in the
finite partial assignments to labels. -/
theorem extend_assignment_to_hit_requirement
    {Label : Type u} {Value : Type v} [DecidableEq Label]
    (witness : Label → Value → Prop)
    (fresh : ∀ used : List Label, ∃ label d, label ∉ used ∧ witness label d)
    (p : Label → Option Value) (used : List Label)
    (support : ∀ label d, p label = some d → label ∈ used) :
    ∃ q : Label → Option Value,
      (∀ label d, p label = some d → q label = some d) ∧
      (∃ label d, q label = some d ∧ witness label d) ∧
      (∃ extended : List Label, ∀ label d, q label = some d → label ∈ extended) := by
  obtain ⟨label, depth, hnew, hwitness⟩ := fresh used
  let q (k : Label) := if k = label then some depth else p k
  refine ⟨q, ?_, ⟨label, depth, by simp [q], hwitness⟩, label :: used, ?_⟩
  · intro k d hp
    have hne : k ≠ label := fun heq => hnew (heq ▸ support k d hp)
    simpa [q, hne] using hp
  · intro k d hq
    by_cases heq : k = label
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (support k d (by simpa [q, heq] using hq)))

/-- If there are witnesses outside every finite label list, one finite
extension can assign witnesses to any prescribed finite number of labels. -/
theorem extend_assignment_to_hit_many_witnesses
    {Label : Type u} {Value : Type v} [DecidableEq Label]
    (witness : Label → Value → Prop)
    (fresh : ∀ used : List Label, ∃ label value, label ∉ used ∧ witness label value)
    (p : Label → Option Value) (used : List Label)
    (support : ∀ label value, p label = some value → label ∈ used) (n : Nat) :
    ∃ (q : Label → Option Value) (chosen : List Label),
      (∀ label value, p label = some value → q label = some value) ∧
      chosen.Nodup ∧ chosen.length = n ∧
      (∀ label, label ∈ chosen → ∃ value, q label = some value ∧ witness label value) ∧
      (∃ extended : List Label, ∀ label value, q label = some value → label ∈ extended) := by
  induction n with
  | zero =>
    refine ⟨p, [], fun _ _ hp => hp, by simp, rfl, ?_, used, support⟩
    intro label hmem
    simp at hmem
  | succ n ih =>
    obtain ⟨q, chosen, hExt, hDistinct, hLen, hVals, usedQ, hSupportQ⟩ := ih
    have hFresh : ∀ ys : List Label, ∃ label value,
        label ∉ ys ∧ (label ∉ chosen ∧ witness label value) := by
      intro ys
      obtain ⟨label, value, hNot, hw⟩ := fresh (ys ++ chosen)
      exact ⟨label, value, fun h => hNot (List.mem_append.mpr (Or.inl h)),
        fun h => hNot (List.mem_append.mpr (Or.inr h)), hw⟩
    obtain ⟨r, hQR, ⟨label, value, hAssigned, hNew, hw⟩, supportR⟩ :=
      extend_assignment_to_hit_requirement (fun l x => l ∉ chosen ∧ witness l x)
        hFresh q usedQ hSupportQ
    refine ⟨r, label :: chosen, fun l v hp => hQR l v (hExt l v hp), ?_, ?_, ?_, supportR⟩
    · exact List.nodup_cons.mpr ⟨hNew, hDistinct⟩
    · simp [hLen]
    · intro l hl
      rcases List.mem_cons.mp hl with heq | hmem
      · subst l
        exact ⟨value, hAssigned, hw⟩
      · obtain ⟨oldValue, hOld, hwOld⟩ := hVals l hmem
        exact ⟨oldValue, hQR l oldValue hOld, hwOld⟩

/-- A demand indexed at `n` can be met by a later label `m` using the
running maximum of the trial cutoff function. -/
theorem exists_cutoff_for_later_labels (trial : Nat → Nat) :
    ∃ cutoff : Nat → Nat, ∀ {n m cost}, n ≤ m → cost ≤ trial n → cost ≤ cutoff m := by
  let cutoff : Nat → Nat := Nat.rec (trial 0) (fun i next => max next (trial (i + 1)))
  refine ⟨cutoff, ?_⟩
  have bound (m : Nat) : ∀ n, n ≤ m → trial n ≤ cutoff m := by
    induction m with
    | zero =>
      intro n hn
      have heq : n = 0 := by omega
      subst n
      exact Nat.le_refl _
    | succ m ih =>
      intro n hn
      change trial n ≤ max (cutoff m) (trial (m + 1))
      by_cases h : n ≤ m
      · exact Nat.le_trans (ih n h) (Nat.le_max_left _ _)
      · have heq : n = m + 1 := by omega
        rw [heq]
        exact Nat.le_max_right _ _
  intro n m cost hn hc
  exact Nat.le_trans hc (bound m n hn)

end Erdos601
