import Erdos601Adaptive

/-! Finite-pattern transfer, coding on cones of a tree, countable ccc
readings, and the retained-marker argument for tree-labelled rows.
All genericity, diamond and stationary arguments are in the notes. -/
namespace Erdos601.BranchEscape
open Set Erdos601.Adaptive

section Pattern
variable {V K : Type*} [LinearOrder V] [WellFoundedLT V] [LinearOrder K]

def extendsPattern (L : V → Finset K) (r : V → K → Bool) (z : V)
    (s : Finset K) (f : K → Bool) : Prop :=
  ∀ i ∈ s, i ∈ L z ∧ r z i = f i

theorem actual_pattern (L : V → Finset K) (r : V → K → Bool) (s : Finset K)
    (f : K → Bool) (δ : K) (X : Set V)
    (hc : inheritedType {z ∈ X | ∀ i ∈ s, r z i = f i} = threshold)
    (miss : ∀ w : Finset K, inheritedType {z | ¬ w ⊆ L z} < threshold)
    (short : ∀ n, inheritedType {z | (L z).card < n} < threshold) :
    ∃ z ∈ X, extendsPattern L r z s f ∧ δ ∈ L z ∧ s.card + 2 ≤ (L z).card := by
  classical
  let W := {z ∈ X | ∀ i ∈ s, r z i = f i}
  let A := {z ∈ W | ¬ insert δ s ⊆ L z}
  let B := {z ∈ W | (L z).card < s.card + 2}
  by_contra h
  have eq : A ∪ B = W := by
    apply Set.Subset.antisymm
    · rintro z (hz | hz) <;> exact hz.1
    intro z hz
    by_cases hw : insert δ s ⊆ L z
    · right
      exact ⟨hz, lt_of_not_ge (fun hn ↦ h ⟨z,hz.1,
        fun i hi ↦ ⟨hw (Finset.mem_insert_of_mem hi),hz.2 i hi⟩,
        hw (Finset.mem_insert_self ..),hn⟩)⟩
    · exact Or.inl ⟨hz,hw⟩
  have ha : inheritedType A < threshold := lt_of_le_of_lt
    (Ordinal.type_mono (show A ⊆ {z | ¬ insert δ s ⊆ L z} from fun _ h ↦ h.2)) (miss _)
  have hb : inheritedType B < threshold := lt_of_le_of_lt
    (Ordinal.type_mono (show B ⊆ {z | (L z).card < s.card + 2} from fun _ h ↦ h.2)) (short _)
  exact (full_union A B (by rw [eq]; exact hc)).elim ha.ne hb.ne

omit [LinearOrder V] [WellFoundedLT V] in
theorem retained_pattern (L : V → Finset K) (r : V → K → Bool) (s : Finset K)
    (f : K → Bool) (z y : V) (γ : K) (hz : extendsPattern L r z s f)
    (copy : ∀ i ∈ L z, i < γ → i ∈ L y ∧ r y i = r z i) :
    extendsPattern L r y (s.filter (· < γ)) f := by
  intro i hi
  obtain ⟨hs,hlt⟩ := Finset.mem_filter.mp hi
  obtain ⟨hm,he⟩ := hz i hs
  obtain ⟨hy,hye⟩ := copy i hm hlt
  exact ⟨hy,hye.trans he⟩

end Pattern

section Codes
variable {P I C : Type*} [PartialOrder P]

/-- Refine any antichain of trace conditions into labelled, mutually
incompatible conditions. The order here uses stronger = smaller. -/
theorem code_traces (a : I → P)
    (apart : ∀ i j, ∀ t, t ≤ a i → t ≤ a j → i = j)
    (split : ∀ p : P, ∃ b : C → P, (∀ c, b c ≤ p) ∧
      ∀ c d, ∀ t, t ≤ b c → t ≤ b d → c = d) :
    ∃ e : I → C → P, (∀ i c, e i c ≤ a i) ∧
      ∀ i j c d, ∀ t, t ≤ e i c → t ≤ e j d → i = j ∧ c = d := by
  choose b hb hd using split
  refine ⟨fun i ↦ b (a i),fun i ↦ hb _,?_⟩
  intro i j c d t h k
  have ij := apart i j t (h.trans (hb _ c)) (k.trans (hb _ d))
  subst j
  exact ⟨rfl,hd _ c d t h k⟩

/-- The ccc bounds all possible *old* values, without assuming that
all values of the name are old. -/
theorem old_readings (ccc : ∀ A : Set P,
    (∀ p ∈ A, ∀ q ∈ A, ∀ t : P, t ≤ p → t ≤ q → p = q) → A.Countable)
    (reads : P → C → Prop)
    (unique : ∀ p q x y, reads p x → reads q y → ∀ t, t ≤ p → t ≤ q → x = y) :
    {x | ∃ p, reads p x}.Countable := by
  classical
  let S := {x | ∃ p, reads p x}
  choose f hf using (show ∀ x : S, ∃ p, reads p x.val from fun x ↦ x.property)
  have hc : (range f).Countable := by
    apply ccc
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ t h k
    exact congrArg f (Subtype.ext (unique _ _ _ _ (hf x) (hf y) t h k))
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (unique _ _ _ _ (hf x) (hf y) (f x) le_rfl eq.le)
  let _ : Countable (range f) := hc.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable
    (show Function.Injective (fun x : S ↦ (⟨f x,mem_range_self x⟩ : range f)) from
      fun _ _ h ↦ inj (congrArg Subtype.val h)))

end Codes

/-- Every uncountable set of nodes of a Suslin tree has a cone in
which it is uncountable above each node. The tree order is root first. -/
theorem productive_cone {T : Type*} [PartialOrder T] [WellFoundedLT T]
    (pred : ∀ t : T, (Iic t).Countable)
    (tree : ∀ a b t : T, a ≤ t → b ≤ t → a ≤ b ∨ b ≤ a)
    (ccc : ∀ A : Set T, (∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) → A.Countable)
    (U : Set T) (big : ¬U.Countable) :
    ∃ u : T, ∀ t ≥ u, ¬(U ∩ Ici t).Countable := by
  classical
  by_contra h
  push Not at h
  let bad : T → Prop := fun t ↦ (U ∩ Ici t).Countable
  let A := {x | bad x ∧ ∀ y < x, ¬bad y}
  have ca : A.Countable := by
    apply ccc
    intro x hx y hy le
    exact le.eq_or_lt.resolve_right (fun lt ↦ hy.2 x lt hx.1)
  have root (t : T) (ht : bad t) : ∃ x ∈ A, x ≤ t := by
    induction t using (show WellFounded ((· < ·) : T → T → Prop) from wellFounded_lt).induction with
    | h t ih =>
      by_cases e : ∃ y < t, bad y
      · obtain ⟨y,lt,hy⟩ := e
        obtain ⟨x,hx,le⟩ := ih y lt hy
        exact ⟨x,hx,le.trans lt.le⟩
      · exact ⟨t,⟨ht,fun y lt hy ↦ e ⟨y,lt,hy⟩⟩,le_rfl⟩
  apply big
  apply (ca.biUnion (fun x hx ↦ (pred x).union
    (show (U ∩ Ici x).Countable from hx.1))).mono
  intro u hu
  obtain ⟨t,le,ht⟩ := h u
  obtain ⟨x,hx,hxt⟩ := root t ht
  refine mem_iUnion₂.mpr ⟨x,hx,?_⟩
  exact (tree u x t le hxt).elim Or.inl (fun e ↦ Or.inr ⟨hu,e⟩)

section Tags
variable {V K D : Type*} [LinearOrder K] [WellFoundedLT K]

/-- A tag is read by its prefix at each level. A larger parent step
preserves the whole lower trace. The step at the requested marker splits
strictly below that marker. -/
theorem split_ancestor (height : V → K) (tag : V → K → D)
    (eligible : V → K → Prop) (P : V → V → Prop) (J : K → Set V)
    (step : ∀ x b, eligible x b → ∃ g y, b ≤ g ∧ P x y ∧ height y < height x ∧
      (b = g → y ∈ J b ∧ ∃ i < b, tag x i ≠ tag y i) ∧
      (b < g → eligible y b ∧ ∀ i < b, tag x i = tag y i))
    (x : V) (b : K) (h : eligible x b) :
    ∃ y ∈ J b, Relation.TransGen P x y ∧ ∃ i < b, tag x i ≠ tag y i := by
  induction x using (InvImage.wf height wellFounded_lt).induction with
  | h x ih =>
  obtain ⟨g,y,le,hp,lt,hit,retain⟩ := step x b h
  rcases le.eq_or_lt with he | hl
  · exact ⟨y,(hit he).1,.single hp,(hit he).2⟩
  obtain ⟨hy,agree⟩ := retain hl
  obtain ⟨z,hz,path,i,hi,hne⟩ := ih y lt hy
  exact ⟨z,hz,path.head hp,i,hi,fun eq ↦ hne ((agree i hi).symm.trans eq)⟩

theorem branch_independent {T : Type*} [PartialOrder T] (G : SimpleGraph V)
    (tag : V → T) (edges : ∀ x y, G.Adj x y → ¬ (tag x ≤ tag y ∨ tag y ≤ tag x))
    (B : Set T) (chain : ∀ x ∈ B, ∀ y ∈ B, x ≤ y ∨ y ≤ x) :
    GraphIndependent G (tag ⁻¹' B) := by
  intro x y hx hy e
  exact edges x y e (chain _ hx _ hy)

end Tags
end Erdos601.BranchEscape
#print axioms Erdos601.BranchEscape.actual_pattern
#print axioms Erdos601.BranchEscape.retained_pattern
#print axioms Erdos601.BranchEscape.code_traces
#print axioms Erdos601.BranchEscape.old_readings
#print axioms Erdos601.BranchEscape.productive_cone
#print axioms Erdos601.BranchEscape.split_ancestor
#print axioms Erdos601.BranchEscape.branch_independent
