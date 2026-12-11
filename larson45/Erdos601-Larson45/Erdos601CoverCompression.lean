import Erdos601VertexCover

/-! Compression of a cover by the ancestors of a later reference cover.
The same raw paths define every cone. The row condition concerns cover
vertices only, and imposes no restriction on the rows of other vertices. -/
namespace Erdos601.VertexCover
open Set Ordinal Erdos601.Adaptive
noncomputable section
variable {V I : Type} [LinearOrder V] [WellFoundedLT V] [LinearOrder I]

def reach (p : V → List V) (B : Set V) : Set V := ⋃ b ∈ B, cone p b
def pastOf (p : V → List V) (C : Set V) : Set V :=
  {b | ∃ c ∈ C, PathAncestor p b c}

omit [LinearOrder V] [WellFoundedLT V] [LinearOrder I] in
theorem past_countable_of_last (p : V → List V) (last : ∀ v, (p v).getLast? = some v)
    {C : Set V} (small : C.Countable) : (pastOf p C).Countable := by
  apply (small.biUnion (fun c _ ↦ (List.finite_toSet (p c)).countable)).mono
  rintro b ⟨c,hc,hbc⟩
  exact mem_iUnion₂.mpr ⟨c,hc,hbc.1.subset (List.mem_of_getLast? (last b))⟩

omit [LinearOrder V] [WellFoundedLT V] in
private theorem ordered_ancestor (p : V → List V) (row : V → I) (Z B C : Set V)
    (subB : B ⊆ Z) (subC : C ⊆ Z)
    (orient : ∀ b ∈ Z, ∀ c ∈ Z, PathAncestor p b c → row b < row c)
    (sep : ∀ b ∈ B, ∀ c ∈ C, row b < row c)
    {b c x : V} (hb : b ∈ B) (hc : c ∈ C)
    (bx : p b <+: p x) (cx : p c <+: p x) : PathAncestor p b c := by
  have ne : b ≠ c := fun e ↦ (sep b hb c hc).ne (congrArg row e)
  rcases le_total (p b).length (p c).length with h | h
  · have pre : p b <+: p c := by
      rw [List.prefix_iff_eq_take] at bx cx
      rw [bx,cx]
      exact List.take_prefix_take_left h
    exact ⟨pre,ne⟩
  · have pre : p c <+: p b := by
      rw [List.prefix_iff_eq_take] at bx cx
      rw [bx,cx]
      exact List.take_prefix_take_left h
    exact ((orient c (subC hc) b (subB hb) ⟨pre,ne.symm⟩).asymm (sep b hb c hc)).elim

omit [LinearOrder V] [WellFoundedLT V] in
theorem intersection_reference (p : V → List V) (row : V → I) (Z B C : Set V)
    (subB : B ⊆ Z) (subC : C ⊆ Z)
    (orient : ∀ b ∈ Z, ∀ c ∈ Z, PathAncestor p b c → row b < row c)
    (sep : ∀ b ∈ B, ∀ c ∈ C, row b < row c) :
    reach p B ∩ reach p C = reach p (C ∩ reach p (B ∩ pastOf p C)) := by
  apply Subset.antisymm
  · rintro x ⟨hx,hy⟩
    obtain ⟨b,hb,bx⟩ := mem_iUnion₂.mp hx
    obtain ⟨c,hc,cx⟩ := mem_iUnion₂.mp hy
    have h := ordered_ancestor p row Z B C subB subC orient sep hb hc bx cx
    exact mem_iUnion₂.mpr ⟨c,⟨hc,mem_iUnion₂.mpr ⟨b,⟨hb,c,hc,h⟩,h.1⟩⟩,cx⟩
  · intro x hx
    obtain ⟨c,⟨hc,hy⟩,cx⟩ := mem_iUnion₂.mp hx
    obtain ⟨b,⟨hb,_⟩,bc⟩ := mem_iUnion₂.mp hy
    exact ⟨mem_iUnion₂.mpr ⟨b,hb,bc.trans cx⟩,mem_iUnion₂.mpr ⟨c,hc,cx⟩⟩

omit [LinearOrder I] in
theorem global_of_intersection (p : V → List V) (X B C A : Set V)
    (sub : reach p B ∩ reach p C ⊆ reach p A)
    (top : inheritedType X ≤ threshold)
    (hB : inheritedType (rest p X B) < threshold)
    (hC : inheritedType (rest p X C) < threshold) :
    inheritedType (rest p X A) < threshold := by
  classical
  have hs : rest p X A ⊆ rest p X B ∪ rest p X C := by
    intro x hx
    by_cases hb : x ∈ reach p B
    · exact Or.inr ⟨hx.1,fun hc ↦ hx.2 (sub ⟨hb,hc⟩)⟩
    · exact Or.inl ⟨hx.1,hb⟩
  apply (type_mono hs).trans_lt
  refine lt_of_le_of_ne ((type_mono (union_subset sdiff_subset sdiff_subset)).trans top) ?_
  exact fun e ↦ (full_union _ _ e).elim hB.ne hC.ne

/-- Earlier marked global covers compress to the strict ancestors of a
later marked reference cover. Everything outside the marked sets is raw. -/
theorem compress (p : V → List V) (row : V → I) (Z X B C : Set V)
    (subB : B ⊆ Z) (subC : C ⊆ Z)
    (orient : ∀ b ∈ Z, ∀ c ∈ Z, PathAncestor p b c → row b < row c)
    (sep : ∀ b ∈ B, ∀ c ∈ C, row b < row c)
    (top : inheritedType X ≤ threshold)
    (hB : inheritedType (rest p X B) < threshold)
    (hC : inheritedType (rest p X C) < threshold) :
    inheritedType (rest p X (B ∩ pastOf p C)) < threshold := by
  apply global_of_intersection p X B C _ ?_ top hB hC
  rw [intersection_reference p row Z B C subB subC orient sep]
  intro x hx
  obtain ⟨c,⟨_,hc⟩,cx⟩ := mem_iUnion₂.mp hx
  obtain ⟨b,hb,bc⟩ := mem_iUnion₂.mp hc
  exact mem_iUnion₂.mpr ⟨b,hb,bc.trans cx⟩

/-- For an earlier marked set, the cones of the reference vertices it
reaches test global coverage. The earlier set may be arbitrary in size. -/
theorem reference_iff (p : V → List V) (row : V → I) (Z X B C : Set V)
    (subB : B ⊆ Z) (subC : C ⊆ Z)
    (orient : ∀ b ∈ Z, ∀ c ∈ Z, PathAncestor p b c → row b < row c)
    (sep : ∀ b ∈ B, ∀ c ∈ C, row b < row c)
    (top : inheritedType X ≤ threshold)
    (hC : inheritedType (rest p X C) < threshold) :
    inheritedType (rest p X B) < threshold ↔
      inheritedType (rest p X (C ∩ reach p (B ∩ pastOf p C))) < threshold := by
  have eq := intersection_reference p row Z B C subB subC orient sep
  constructor
  · intro hB
    exact global_of_intersection p X B C _ eq.le top hB hC
  · intro h
    apply (type_mono ?_).trans_lt h
    intro x hx
    exact ⟨hx.1,fun he ↦ hx.2 (show x ∈ reach p B ∩ reach p C from eq.symm ▸ he).1⟩

end
end Erdos601.VertexCover
#print axioms Erdos601.VertexCover.past_countable_of_last
#print axioms Erdos601.VertexCover.intersection_reference
#print axioms Erdos601.VertexCover.compress
#print axioms Erdos601.VertexCover.reference_iff
