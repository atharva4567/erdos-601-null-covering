import Erdos601OmissionProtection
import Mathlib.Order.Zorn

/-!
Cover composition and the matching-to-protector bound.

The ordinal cover statements use the inherited order type from the null-covering
development. The hypergraph result is also applicable to destructive vetoes, but
does not assert that local protectors combine at a singular budget.
-/

namespace Erdos601.CoverArity

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

universe u

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

theorem smaller_union (γ : Ordinal.{u})
    (ambient : Ordinal.type ((· < ·) : V → V → Prop) = ω ^ γ)
    {A B : Set V} (hA : inheritedType A < ω ^ γ)
    (hB : inheritedType B < ω ^ γ) : inheritedType (A ∪ B) < ω ^ γ := by
  have upper : inheritedType (A ∪ B) ≤ ω ^ γ := by
    rw [← ambient]
    exact (OrderEmbedding.subtype (· ∈ A ∪ B)).ltEmbedding.ordinal_type_le
  apply lt_of_le_of_ne upper
  intro full
  rcases omega_power_union γ A B full with h | h
  · exact hA.ne h
  · exact hB.ne h

/-- Group covers using a cover of the groups as the common filler. The
omission calculation is valid for every infinite regular width, including
finite omissions when the width is `aleph0`. No bound on the group sizes is
required. -/
theorem combine_covers {I : Type u} {J : I → Type u}
    (χ : Cardinal.{u}) (regular : χ.IsRegular) (γ : Ordinal.{u})
    (ambient : Ordinal.type ((· < ·) : V → V → Prop) = ω ^ γ)
    (outer : OmissionProtection.HasCover (V := V) I χ (ω ^ γ))
    (inner : ∀ i, OmissionProtection.HasCover (V := V) (J i) χ (ω ^ γ)) :
    OmissionProtection.HasCover (V := V) (Sigma J) χ (ω ^ γ) := by
  classical
  obtain ⟨T, smallT, missT⟩ := outer
  choose S smallS missS using inner
  refine ⟨fun ij => T ij.1 ∪ S ij.1 ij.2,
    fun ij => smaller_union γ ambient (smallT ij.1) (smallS ij.1 ij.2), ?_⟩
  intro x
  let A : Set I := {i | x ∉ T i}
  let B (i : A) : Set (Sigma J) := {ij | ij.1 = i.val ∧ x ∉ S ij.1 ij.2}
  have fiber (i : A) : #(B i) < χ := by
    let e : {j : J i.val | x ∉ S i.val j} → B i :=
      fun j => ⟨⟨i.val, j.val⟩, rfl, j.property⟩
    have surj : Function.Surjective e := by
      rintro ⟨⟨j, k⟩, eq, hk⟩
      change j = i.val at eq
      subst j
      exact ⟨⟨k, hk⟩, rfl⟩
    exact (Cardinal.mk_le_of_surjective surj).trans_lt (missS i.val x)
  have bound : #(⋃ i : A, B i) < χ :=
    (Cardinal.card_iUnion_lt_iff_forall_of_isRegular regular (missT x)).2 fiber
  apply (Cardinal.mk_le_mk_of_subset (s := {ij : Sigma J | x ∉ T ij.1 ∪ S ij.1 ij.2})
    (t := ⋃ i : A, B i) ?_).trans_lt bound
  intro ij h
  refine mem_iUnion.mpr ⟨⟨ij.1, fun hx => h (Or.inl hx)⟩, rfl, ?_⟩
  exact fun hx => h (Or.inr hx)

/-- A maximal matching has a transversal given by its union. Uniform edge
size and matching-cardinality bounds give a quantitative bound, without
regularity of either cardinal. -/
theorem bounded_matching_transversal {W : Type u} (E : Set (Set W))
    (a b : Cardinal.{u}) (nonempty : ∀ D ∈ E, D.Nonempty)
    (edgeBound : ∀ D ∈ E, #D ≤ b)
    (matchingBound : ∀ M : Set (Set W), M ⊆ E → M.Pairwise Disjoint → #M ≤ a) :
    ∃ K : Set W, #K ≤ a * b ∧ ∀ D ∈ E, ¬ Disjoint D K := by
  classical
  let families : Set (Set (Set W)) := {M | M ⊆ E ∧ M.Pairwise Disjoint}
  obtain ⟨M, maximal⟩ := zorn_subset families (by
    intro c hc chain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · intro D hD
      obtain ⟨s, hs, hDs⟩ := mem_sUnion.mp hD
      exact (hc hs).1 hDs
    · intro A hA B hB distinct
      obtain ⟨s, hs, hAs⟩ := mem_sUnion.mp hA
      obtain ⟨t, ht, hBt⟩ := mem_sUnion.mp hB
      rcases eq_or_ne s t with eq | ne
      · exact (hc hs).2 hAs (eq ▸ hBt) distinct
      · rcases chain hs ht ne with sub | sub
        · exact (hc ht).2 (sub hAs) hBt distinct
        · exact (hc hs).2 hAs (sub hBt) distinct)
  let K : Set W := ⋃ D : M, D.val
  have size : #K ≤ a * b := by
    calc
      #K ≤ #M * ⨆ D : M, #D.val := Cardinal.mk_iUnion_le _
      _ ≤ a * b := mul_le_mul' (matchingBound M maximal.prop.1 maximal.prop.2)
        (ciSup_le' fun D => edgeBound _ (maximal.prop.1 D.property))
  refine ⟨K, size, ?_⟩
  intro D hD disjoint
  have pair : (insert D M).Pairwise Disjoint := by
    rw [Set.pairwise_insert]
    refine ⟨maximal.prop.2, ?_⟩
    intro B hB _
    have h : Disjoint D B := disjoint.mono_right
      (fun x hx => mem_iUnion.mpr ⟨⟨B, hB⟩, hx⟩)
    exact ⟨h, h.symm⟩
  have included : insert D M ⊆ E := insert_subset hD maximal.prop.1
  have member : D ∈ M := maximal.2 ⟨included, pair⟩ (subset_insert D M) (mem_insert D M)
  obtain ⟨x, hx⟩ := nonempty D hD
  exact Set.disjoint_left.mp disjoint hx (mem_iUnion.mpr ⟨⟨D, member⟩, hx⟩)

/-- A covering-arity bound gives a protector for every fixed veto-size
bound. Neither the witness-size bound nor the arity bound is assumed regular.
The hypotheses refer to actual smaller inherited order types and contacts. -/
theorem protector_of_cover_arity {W : Type u} (f : V → Set W)
    (χ a b : Cardinal.{u}) (target : Ordinal.{u})
    (full : target ≤ Ordinal.type ((· < ·) : V → V → Prop))
    (width : ∀ x, #(f x) < χ)
    (noLargeCover : ∀ I : Type u, a < #I →
      ¬ OmissionProtection.HasCover (V := V) I χ target) :
    ∃ K : Set W, #K ≤ a * b ∧ ∀ D : Set W, #D ≤ b → Disjoint D K →
      target ≤ inheritedType {x | Disjoint (f x) D} := by
  classical
  let E : Set (Set W) := {D | #D ≤ b ∧ inheritedType {x | Disjoint (f x) D} < target}
  have nonempty : ∀ D ∈ E, D.Nonempty := by
    intro D hD
    by_contra empty
    have eq : D = ∅ := Set.not_nonempty_iff_eq_empty.mp empty
    have bad := hD.2
    let e : V → {x | Disjoint (f x) D} := fun x => ⟨x, by simp [eq]⟩
    have mono : StrictMono e := fun _ _ h => h
    have bound : Ordinal.type ((· < ·) : V → V → Prop) ≤
        inheritedType {x | Disjoint (f x) D} :=
      (OrderEmbedding.ofStrictMono e mono).ltEmbedding.ordinal_type_le
    exact bad.not_ge (full.trans bound)
  have matchingBound : ∀ M : Set (Set W), M ⊆ E → M.Pairwise Disjoint → #M ≤ a := by
    intro M sub pair
    by_contra! large
    have apart : Pairwise fun i j : M => Disjoint i.val j.val := by
      intro i j ne
      exact pair i.property j.property (fun eq => ne (Subtype.ext eq))
    apply noLargeCover M large
    refine ⟨fun D => {x | Disjoint (f x) D.val}, fun D => (sub D.property).2, ?_⟩
    intro x
    exact (OmissionProtection.omissions_card_le f (fun D : M => D.val) apart x).trans_lt
      (width x)
  obtain ⟨K, size, hits⟩ := bounded_matching_transversal E a b nonempty
    (fun _ hD => hD.1) matchingBound
  refine ⟨K, size, ?_⟩
  intro D bound disjoint
  exact le_of_not_gt (fun bad => hits D ⟨bound, bad⟩ disjoint)

/-- Hereditary destructive-witness existence forces every transversal of
the legal destructive family to have full inherited type. `legal` can include
the antichain and cardinal-size conditions. These hypotheses are explicit;
this theorem does not assert that every rayless graph supplies them. -/
theorem hereditary_protector_full (f : V → Set V) (legal : Set V → Prop)
    (γ : Ordinal.{u})
    (ambient : Ordinal.type ((· < ·) : V → V → Prop) = ω ^ γ)
    (hereditary : ∀ Y : Set V, inheritedType Y = ω ^ γ →
      ∃ D : Set V, D ⊆ Y ∧ legal D ∧
        inheritedType {x | x ∈ Y ∧ Disjoint (f x) D} < ω ^ γ)
    (K : Set V)
    (hits : ∀ D : Set V, legal D →
      inheritedType {x | Disjoint (f x) D} < ω ^ γ → ¬ Disjoint D K) :
    inheritedType K = ω ^ γ := by
  classical
  by_contra notFull
  have fullY : inheritedType Kᶜ = ω ^ γ :=
    (omega_power_binary_cover γ V ambient K Kᶜ (union_compl_self K)).resolve_left notFull
  obtain ⟨D, sub, allowed, smallResidual⟩ := hereditary Kᶜ fullY
  have smallK : inheritedType K < ω ^ γ := lt_of_le_of_ne
    ((OrderEmbedding.subtype (· ∈ K)).ltEmbedding.ordinal_type_le.trans ambient.le) notFull
  have contains : {x | Disjoint (f x) D} ⊆
      K ∪ {x | x ∈ Kᶜ ∧ Disjoint (f x) D} := by
    intro x hx
    by_cases hK : x ∈ K
    · exact Or.inl hK
    · exact Or.inr ⟨hK, hx⟩
  have smallAll : inheritedType {x | Disjoint (f x) D} < ω ^ γ :=
    (Ordinal.type_mono contains).trans_lt (smaller_union γ ambient smallK smallResidual)
  exact hits D allowed smallAll (Set.disjoint_left.mpr fun x hx hK => sub hx hK)

end Erdos601.CoverArity

#print axioms Erdos601.CoverArity.combine_covers
#print axioms Erdos601.CoverArity.bounded_matching_transversal
#print axioms Erdos601.CoverArity.protector_of_cover_arity
#print axioms Erdos601.CoverArity.hereditary_protector_full
