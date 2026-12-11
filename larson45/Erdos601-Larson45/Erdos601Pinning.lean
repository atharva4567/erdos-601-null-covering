import Std

namespace Erdos601

def Ray (edge : V → V → Prop) : Prop :=
  ∃ path : Nat → V, Function.Injective path ∧ ∀ n, edge (path n) (path (n + 1))

def Independent (edge : V → V → Prop) (s : V → Prop) : Prop :=
  ∀ ⦃x y⦄, s x → s y → ¬ edge x y

def HasRayOrFull (edge : V → V → Prop) (full : (V → Prop) → Prop) : Prop :=
  Ray edge ∨ ∃ s, Independent edge s ∧ full s

def imageUnder (f : A → B) (s : A → Prop) (b : B) : Prop :=
  ∃ a, s a ∧ f a = b

theorem ray_or_full_of_injective_pin
    (f : A → B) (hf : Function.Injective f) (edge : B → B → Prop)
    (fullA : (A → Prop) → Prop) (fullB : (B → Prop) → Prop)
    (hpin : ∀ s, fullA s → fullB (imageUnder f s))
    (h : HasRayOrFull (fun a b => edge (f a) (f b)) fullA) :
    HasRayOrFull edge fullB := by
  rcases h with ⟨path, hpath, hstep⟩ | ⟨s, hs, hfull⟩
  · exact Or.inl ⟨f ∘ path, hf.comp hpath, hstep⟩
  · refine Or.inr ⟨imageUnder f s, ?_, hpin s hfull⟩
    rintro _ _ ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩
    exact hs ha ha'

private theorem exists_last_true {p : Nat → Prop} (i bound : Nat)
    (hi : p i) (hb : ∀ n, bound < n → ¬ p n) :
    ∃ j, i ≤ j ∧ p j ∧ ∀ n, j < n → ¬ p n := by
  classical
  induction bound with
  | zero =>
    have heq : i = 0 := by
      by_cases hz : 0 < i
      · exact False.elim (hb i hz hi)
      · omega
    subst i
    exact ⟨0, Nat.le_refl 0, hi, hb⟩
  | succ bound ih =>
    by_cases h : p (bound + 1)
    · have hil : i ≤ bound + 1 := by
        by_cases hlarge : bound + 1 < i
        · exact False.elim (hb i hlarge hi)
        · omega
      exact ⟨bound + 1, hil, h, hb⟩
    · apply ih
      intro n hn
      by_cases hEq : n = bound + 1
      · simpa only [hEq] using h
      · exact hb n (by omega)

/-- A walk with only finitely many visits to each vertex contains a ray. -/
theorem ray_of_walk_with_bounded_visits
    (edge : V → V → Prop) (walk : Nat → V)
    (hstep : ∀ n, edge (walk n) (walk (n + 1)))
    (hvisit : ∀ v, ∃ bound, ∀ n, bound < n → walk n ≠ v) :
    Ray edge := by
  classical
  have hlast (i : Nat) :
      ∃ j, i ≤ j ∧ walk j = walk i ∧ ∀ n, j < n → walk n ≠ walk i := by
    obtain ⟨bound, hb⟩ := hvisit (walk i)
    exact exists_last_true i bound rfl hb
  let last : Nat → Nat := fun i => (hlast i).choose
  have lastGe (i : Nat) : i ≤ last i := (hlast i).choose_spec.1
  have lastEq (i : Nat) : walk (last i) = walk i := (hlast i).choose_spec.2.1
  have lastNe (i n : Nat) (hn : last i < n) : walk n ≠ walk i :=
    (hlast i).choose_spec.2.2 n hn
  let visit : Nat → Nat := Nat.rec 0 (fun _ pos => last pos + 1)
  have next (n : Nat) : visit (n + 1) = last (visit n) + 1 := rfl
  have stepLt (n : Nat) : visit n < visit (n + 1) := by
    rw [next]
    have h := lastGe (visit n)
    omega
  have visitMono (a b : Nat) (hab : a ≤ b) : visit a ≤ visit b := by
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst a
      exact Nat.le_refl _
    | succ b ih =>
      by_cases h : a ≤ b
      · exact Nat.le_trans (ih h) (Nat.le_of_lt (stepLt b))
      · have : a = b + 1 := by omega
        subst a
        exact Nat.le_refl _
  refine ⟨walk ∘ visit, ?_, ?_⟩
  · intro a b heq
    change walk (visit a) = walk (visit b) at heq
    have noEarlier (i j : Nat) (hij : i < j) : walk (visit j) ≠ walk (visit i) := by
      have hm := visitMono (i + 1) j (by omega)
      rw [next] at hm
      exact lastNe (visit i) (visit j) (by omega)
    rcases Nat.lt_trichotomy a b with hab | hab | hab
    · exact False.elim (noEarlier a b hab heq.symm)
    · exact hab
    · exact False.elim (noEarlier b a hab heq)
  · intro n
    change edge (walk (visit n)) (walk (visit (n + 1)))
    rw [next, ← lastEq (visit n)]
    exact hstep (last (visit n))

/-- A pin works even with repeated labels if an injective path visits each
image vertex only at boundedly many positions. -/
theorem ray_or_full_of_pin_with_bounded_visits
    (f : A → B) (edge : B → B → Prop)
    (fullA : (A → Prop) → Prop) (fullB : (B → Prop) → Prop)
    (hpin : ∀ s, fullA s → fullB (imageUnder f s))
    (hvisit : ∀ path : Nat → A, Function.Injective path →
      ∀ b, ∃ bound, ∀ n, bound < n → f (path n) ≠ b)
    (h : HasRayOrFull (fun a b => edge (f a) (f b)) fullA) :
    HasRayOrFull edge fullB := by
  rcases h with ⟨path, hpath, hstep⟩ | ⟨s, hs, hfull⟩
  · exact Or.inl (ray_of_walk_with_bounded_visits edge (f ∘ path) hstep (hvisit path hpath))
  · refine Or.inr ⟨imageUnder f s, ?_, hpin s hfull⟩
    rintro _ _ ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩
    exact hs ha ha'

private theorem finite_list_visit_bound {path : Nat → A}
    (hinj : Function.Injective path) (xs : List A) :
    ∃ bound, ∀ n, bound < n → path n ∉ xs := by
  classical
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨old, hold⟩ := ih
    by_cases ha : ∃ n, path n = a
    · obtain ⟨pos, hpos⟩ := ha
      refine ⟨max old pos, ?_⟩
      intro n hn hm
      rcases List.mem_cons.mp hm with hna | htail
      · have heq := hinj (hna.trans hpos.symm)
        omega
      · exact hold n (by omega) htail
    · refine ⟨old, ?_⟩
      intro n hn hm
      rcases List.mem_cons.mp hm with hna | htail
      · exact ha ⟨n, hna⟩
      · exact hold n hn htail

/-- A finite-to-one pin pulls back counterexamples without creating a ray. -/
theorem ray_or_full_of_finite_fiber_pin
    (f : A → B) (edge : B → B → Prop)
    (fullA : (A → Prop) → Prop) (fullB : (B → Prop) → Prop)
    (hpin : ∀ s, fullA s → fullB (imageUnder f s))
    (hfiber : ∀ b, ∃ xs : List A, ∀ a, f a = b → a ∈ xs)
    (h : HasRayOrFull (fun a b => edge (f a) (f b)) fullA) :
    HasRayOrFull edge fullB := by
  apply ray_or_full_of_pin_with_bounded_visits f edge fullA fullB hpin _ h
  intro path hpath b
  obtain ⟨xs, hxs⟩ := hfiber b
  obtain ⟨bound, hb⟩ := finite_list_visit_bound hpath xs
  exact ⟨bound, fun n hn heq => hb n hn (hxs _ heq)⟩

/-- Adding finitely many vertices within each part, with no edges between
different parts, cannot create a ray if the old induced graph was rayless. -/
theorem ray_of_ray_with_finite_new_vertices_per_part
    (edge : V → V → Prop) (part : V → I) (old : V → Prop)
    (samePart : ∀ {x y}, edge x y → part x = part y)
    (finiteNew : ∀ i, ∃ xs : List V, ∀ v, part v = i → ¬ old v → v ∈ xs)
    (h : Ray edge) :
    Ray (fun (x y : {v // old v}) => edge x.val y.val) := by
  classical
  obtain ⟨path, hinj, hstep⟩ := h
  have hpart (n : Nat) : part (path n) = part (path 0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (samePart (hstep n)).symm.trans ih
  obtain ⟨xs, hxs⟩ := finiteNew (part (path 0))
  obtain ⟨bound, hb⟩ := finite_list_visit_bound hinj xs
  have hold (n : Nat) (hn : bound < n) : old (path n) :=
    Classical.byContradiction fun hnew => hb n hn (hxs _ (hpart n) hnew)
  let tail (n : Nat) : {v // old v} := ⟨path (bound + 1 + n), hold _ (by omega)⟩
  refine ⟨tail, ?_, ?_⟩
  · intro n m hnm
    have heq := hinj (congrArg Subtype.val hnm)
    change bound + 1 + n = bound + 1 + m at heq
    omega
  · intro n
    exact hstep (bound + 1 + n)

/-- Disjoint parts with a finite vertex cover in each part are rayless. -/
theorem no_ray_of_finite_vertex_cover_per_part
    (edge : V → V → Prop) (part : V → I) (leaf : V → Prop)
    (samePart : ∀ {x y}, edge x y → part x = part y)
    (finiteCenters : ∀ i, ∃ xs : List V, ∀ v, part v = i → ¬ leaf v → v ∈ xs)
    (leafIndependent : Independent edge leaf) : ¬ Ray edge := by
  intro h
  obtain ⟨path, _, steps⟩ :=
    ray_of_ray_with_finite_new_vertices_per_part edge part leaf samePart finiteCenters h
  exact leafIndependent (path 0).property (path 1).property (steps 0)

end Erdos601
