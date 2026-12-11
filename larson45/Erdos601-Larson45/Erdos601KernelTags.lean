import Erdos601TreeKernel

/-! Finite common neighborhoods and the two-color stationary trace argument.
The ordinal row construction supplying the traces is in the research notes. -/
namespace Erdos601.KernelTags
open Set Order Cardinal Erdos601.TreeKernel
open scoped Cardinal

/-- In any infinite fiber of a rayless graph there are two vertices whose
common neighbors form a finite set, even counting neighbors outside the fiber. -/
theorem finite_common {V : Type*} {G : SimpleGraph V} (hG : Rayless G)
    (B : Set V) (hB : B.Infinite) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ {v | G.Adj x v ∧ G.Adj y v}.Finite := by
  obtain ⟨_, p, _, hp, sub, hr⟩ := exists_normal_rayless_comparability hG
  obtain ⟨S, hs, hi, ha⟩ := infinite_independent_subset hr B hB
  obtain ⟨x, hx⟩ := hi.nonempty
  obtain ⟨y, hy, hne⟩ := (hi.sdiff (finite_singleton x)).nonempty
  change y ≠ x at hne
  have pre {a b c : List V} (h : a <+: c) (k : b <+: c)
      (l : a.length ≤ b.length) : a <+: b := by
    rw [List.prefix_iff_eq_take] at h k
    rw [h, k]
    exact List.take_prefix_take_left l
  refine ⟨x, hs hx, y, hs hy, hne.symm, ((List.finite_toSet (p x)).union
    (List.finite_toSet (p y))).subset ?_⟩
  rintro z ⟨hxz, hyz⟩
  rcases sub hxz with h | h
  · rcases sub hyz with k | k
    · exfalso
      apply ha hx hy
      rcases le_total (p x).length (p y).length with l | l
      · exact Or.inl ⟨pre h.1 k.1 l, hne.symm⟩
      · exact Or.inr ⟨pre k.1 h.1 l, hne⟩
    · exact Or.inr (k.1.subset (List.mem_of_getLast? (hp z).2))
  · exact Or.inl (h.1.subset (List.mem_of_getLast? (hp z).2))

variable {Y I T : Type*} [PartialOrder Y] [LinearOrder I] [WellFoundedLT I]
    [PartialOrder T]

/-- One color has stationarily many successes throughout some cone. -/
theorem uniform_cone (hc : cof I ≠ ℵ₀) (S : Bool → Y → Set I)
    (anti : ∀ i, Antitone (S i))
    (cover : ∀ y, IsStationary (S false y ∪ S true y)) (a : Y) :
    ∃ i, ∃ y ≥ a, ∀ z ≥ y, IsStationary (S i z) := by
  by_cases h : ∀ z ≥ a, IsStationary (S false z)
  · exact ⟨false, a, le_rfl, h⟩
  push Not at h
  obtain ⟨y, hy, hn⟩ := h
  refine ⟨true, y, hy, fun z hz ↦ ?_⟩
  exact ((isStationary_union_iff hc).mp (cover z)).resolve_left
    (fun hs ↦ hn (hs.mono (anti false hz)))

/-- Two monotone trace systems. At a successful cut some later trace has
a marked prefix there, with all its strict predecessors in the filtration.
The mark in the application is a pair of incompatible range labels. -/
theorem marked_kernel (hc : cof I ≠ ℵ₀) (height : T → I) (M : I → Set T)
    (tree : ∀ x y z : T, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x)
    (ht : StrictMono height) (m : Bool → Y → T) (hm : ∀ i, Monotone (m i))
    (mark : T → Prop) (S : Bool → Y → Set I) (anti : ∀ i, Antitone (S i))
    (cover : ∀ y, IsStationary (S false y ∪ S true y))
    (hit : ∀ i y δ, δ ∈ S i y → height (m i y) < δ ∧
      ∃ z ≥ y, ∃ u ≤ m i z, height u = δ ∧ mark u ∧ ∀ v < u, v ∈ M δ)
    (a : Y) : ∃ u ∈ kernel height M, mark u := by
  obtain ⟨i, y, _, good⟩ := uniform_cone hc S anti cover a
  let U : Set T := {t | ∃ z ≥ y, t ≤ m i z}
  have post : U ⊆ prune height M U := by
    rintro t ⟨z, hz, htz⟩
    refine ⟨⟨z, hz, htz⟩, (good z hz).mono ?_⟩
    intro δ hδ
    obtain ⟨hlt, w, hw, u, hu, he, _, hv⟩ := hit i z δ hδ
    have lt := (ht.monotone htz).trans_lt hlt
    have htu := (tree t u (m i w) (htz.trans (hm i hw)) hu).resolve_right
      (fun h ↦ lt.not_ge (he ▸ ht.monotone h : δ ≤ height t))
    exact ⟨lt, u, ⟨w, hz.trans hw, hu⟩, htu, he,
      fun v h ↦ ⟨⟨w, hz.trans hw, h.le.trans hu⟩, hv v h⟩⟩
  obtain ⟨δ, hδ⟩ := (good y le_rfl).nonempty
  obtain ⟨_, z, hz, u, hu, _, hu', _⟩ := hit i y δ hδ
  exact ⟨u, ⟨U, ⟨z, hz, hu⟩, post⟩, hu'⟩

end Erdos601.KernelTags

#print axioms Erdos601.KernelTags.finite_common
#print axioms Erdos601.KernelTags.uniform_cone
#print axioms Erdos601.KernelTags.marked_kernel
