import Erdos601Graph
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Ordinal.Exponential

/-! Finite labels for the club-shooting repair at the threshold.
The interval relation bounds the actual edge set. Its entire graph need
not be rayless. Forcing and the EHM cover are outside this file. -/

namespace Erdos601.GuardedRepair

open Set
open scoped Ordinal

variable {α : Type*} [LinearOrder α]

/-- The lower label retains the part of the upper label strictly below the marker. -/
def IntervalEdge (S : Set α) (x y : Finset α) : Prop :=
  ∃ β ∈ x, β ∈ S ∧ (∀ a ∈ y, a < β) ∧ ∀ a ∈ x, a < β → a ∈ y

/-- A member of C is the largest label entry, and each marker has a guard. -/
def Guarded (S C : Set α) (x : Finset α) : Prop :=
  (∃ m ∈ x, m ∈ C ∧ ∀ a ∈ x, a ≤ m) ∧
    ∀ β ∈ x, β ∈ S → ∃ t ∈ x, t < β ∧ ∀ c ∈ C, c < β → c < t

theorem guarded_excludes_interval {S C : Set α} {x y : Finset α}
    (hx : Guarded S C x) (hy : Guarded S C y) : ¬ IntervalEdge S x y := by
  rintro ⟨β, hβ, hs, hbelow, hretain⟩
  obtain ⟨t, ht, htβ, hgap⟩ := hx.2 β hβ hs
  obtain ⟨m, hm, hmC, hmax⟩ := hy.1
  exact (not_lt_of_ge (hmax t (hretain t ht htβ))) (hgap m hmC (hbelow m hm))

theorem guarded_independent {V : Type*} (G : SimpleGraph V) (label : V → Finset α)
    (S C : Set α) (hedge : ∀ ⦃v w⦄, G.Adj v w →
      IntervalEdge S (label v) (label w) ∨ IntervalEdge S (label w) (label v)) :
    Erdos601.GraphIndependent G {v | Guarded S C (label v)} := by
  intro v w hv hw h
  rcases hedge h with h | h
  · exact guarded_excludes_interval hv hw h
  · exact guarded_excludes_interval hw hv h

/-- At a limit marker outside a closed set, the successor of a bound on
the earlier club points is an unmarked guard. -/
theorem gap_from_closed {S C : Set Ordinal}
    (hlim : ∀ b ∈ S, Order.IsSuccLimit b) (hdisj : Disjoint S C)
    (hclosed : ∀ b, Order.IsSuccLimit b →
      (∀ a < b, ∃ c ∈ C, a < c ∧ c < b) → b ∈ C)
    {b : Ordinal} (hs : b ∈ S) :
    ∃ t, t ∉ S ∧ t < b ∧ ∀ c ∈ C, c < b → c < t := by
  classical
  have hn : ¬ ∀ a < b, ∃ c ∈ C, a < c ∧ c < b :=
    fun h ↦ Set.disjoint_left.mp hdisj hs (hclosed b (hlim b hs) h)
  push Not at hn
  obtain ⟨a, hab, bound⟩ := hn
  refine ⟨Order.succ a, fun h ↦ Order.not_isSuccLimit_succ a (hlim _ h),
    (hlim _ hs).succ_lt hab, ?_⟩
  intro c hc hcb
  have hca : c ≤ a := le_of_not_gt (fun hac ↦ (not_le_of_gt hcb) (bound c hc hac))
  exact hca.trans_lt (Order.lt_succ a)

/-- Construct the padding below a tag from gap witnesses, without adding markers. -/
theorem pad_block {S C : Set α} (s : Finset α) (tag cap : α)
    (hsmall : ∀ a ∈ s, a < tag) (ht : tag ∉ S) (htc : tag < cap)
    (hc : cap ∈ C) (hcs : cap ∉ S)
    (gap : ∀ β ∈ s, β ∈ S → ∃ t, t ∉ S ∧ t < β ∧ ∀ c ∈ C, c < β → c < t) :
    ∃ p : Finset α, (∀ a ∈ p, a < tag ∧ a ∉ S) ∧
      Guarded S C (insert cap (insert tag (s ∪ p))) := by
  classical
  let marks := s.filter (· ∈ S)
  have witness (b : {b // b ∈ marks}) := gap b.1
    (Finset.mem_filter.mp b.2).1 (Finset.mem_filter.mp b.2).2
  let f := fun b ↦ (witness b).choose
  let p := marks.attach.image f
  have hp : ∀ a ∈ p, a < tag ∧ a ∉ S := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨(witness b).choose_spec.2.1.trans
      (hsmall b.1 (Finset.mem_filter.mp b.2).1), (witness b).choose_spec.1⟩
  refine ⟨p, hp, ⟨cap, Finset.mem_insert_self .., hc, ?_⟩, ?_⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_union] at ha
    rcases ha with rfl | rfl | hs | ha
    · exact le_rfl
    · exact htc.le
    · exact ((hsmall _ hs).trans htc).le
    · exact ((hp _ ha).1.trans htc).le
  · intro β hβ hs
    simp only [Finset.mem_insert, Finset.mem_union] at hβ
    rcases hβ with rfl | rfl | hb | hb
    · exact False.elim (hcs hs)
    · exact False.elim (ht hs)
    · let b : {b // b ∈ marks} := ⟨β, Finset.mem_filter.mpr ⟨hb, hs⟩⟩
      have hmem : f b ∈ p := Finset.mem_image.mpr ⟨b, Finset.mem_attach _ _, rfl⟩
      exact ⟨f b, by simp [hmem], (witness b).choose_spec.2⟩
    · exact False.elim ((hp _ hb).2 hs)

/-- Iterating the largest-marker parent reaches the designated lower family,
including for markers strictly smaller than the first marker processed. -/
theorem ancestor_at_marker (S : Set Ordinal) (hpos : ∀ b ∈ S, 0 < b)
    (L : Ordinal → Set (Finset Ordinal)) (P : Finset Ordinal → Finset Ordinal → Prop)
    (step : ∀ x b, b ∈ x → b ∈ S → ∃ g ∈ x, b ≤ g ∧ ∃ y ∈ L g, P x y ∧
      (∀ a ∈ y, a < g) ∧ ∀ a ∈ x, a < g → a ∈ y)
    (x : Finset Ordinal) (b : Ordinal) (hb : b ∈ x) (hs : b ∈ S) :
    ∃ y ∈ L b, Relation.TransGen P x y ∧
      (∀ a ∈ y, a < b) ∧ ∀ a ∈ x, a < b → a ∈ y := by
  obtain ⟨g, hg, hbg, z, hz, hp, hbelow, hkeep⟩ := step x b hb hs
  rcases hbg.eq_or_lt with rfl | hlt
  · exact ⟨z, hz, .single hp, hbelow, hkeep⟩
  · have hdec : z.sup id < x.sup id :=
      ((Finset.sup_lt_iff ((hpos b hs).trans hlt)).2 hbelow).trans_le
        (Finset.le_sup (f := id) hg)
    obtain ⟨y, hy, hpath, hlow, hret⟩ :=
      ancestor_at_marker S hpos L P step z b (hkeep b hb hlt) hs
    exact ⟨y, hy, hpath.head hp, hlow,
      fun a ha hab ↦ hret a (hkeep a ha (hab.trans hlt)) hab⟩
termination_by x.sup id
decreasing_by exact hdec

omit [LinearOrder α] in
/-- A retained ancestor in a guessed family hits any cofinal target containing that guess. -/
theorem cofinal_edge {S : Set α} (G : SimpleGraph (Finset α))
    (L : α → Set (Finset α))
    (hit : ∀ x : Finset α, ∀ β ∈ x, β ∈ S → ∃ y ∈ L β, G.Adj x y)
    (B : Set (Finset α)) (cofinal : ∀ s : Finset α, ∃ x ∈ B, s ⊆ x)
    (guess : ∃ β ∈ S, L β ⊆ B) : ¬ Erdos601.GraphIndependent G B := by
  intro hind
  obtain ⟨β, hs, hb⟩ := guess
  obtain ⟨x, hx, hinc⟩ := cofinal {β}
  obtain ⟨y, hy, he⟩ := hit x β (hinc (Finset.mem_singleton_self _)) hs
  exact hind hx (hb hy) he

/-- Both distinguished entries are recovered from the label itself. -/
theorem recover_tag {x y : Finset α} {t u c d : α}
    (hx : ∀ a ∈ x, a < t) (hy : ∀ a ∈ y, a < u)
    (ht : t < c) (hu : u < d)
    (he : insert c (insert t x) = insert d (insert u y)) : c = d ∧ t = u := by
  have top_le {z : Finset α} {v m a : α} (hz : ∀ i ∈ z, i < v) (hv : v < m)
      (ha : a ∈ insert m (insert v z)) : a ≤ m := by
    simp only [Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact le_rfl
    · exact hv.le
    · exact ((hz _ ha).trans hv).le
  have hc : c = d := le_antisymm
    (top_le hy hu (he ▸ Finset.mem_insert_self ..))
    (top_le hx ht (he.symm ▸ Finset.mem_insert_self ..))
  subst d
  have sub_le {z : Finset α} {v m a : α} (hz : ∀ i ∈ z, i < v) (ha : a < m)
      (hm : a ∈ insert m (insert v z)) : a ≤ v := by
    simp only [Finset.mem_insert] at hm
    exact hm.elim (fun e ↦ (ha.ne e).elim) (fun h ↦ h.elim Eq.le (fun h ↦ (hz _ h).le))
  exact ⟨rfl, le_antisymm (sub_le hy ht (he ▸ (by simp : t ∈ insert c (insert t x))))
    (sub_le hx hu (he.symm ▸ (by simp : u ∈ insert c (insert u y))))⟩

theorem block_order (κ : Ordinal) : κ * κ ^ (ω + 2) = κ ^ (ω + 2) := by
  rw [← Ordinal.opow_one_add, ← add_assoc, Ordinal.one_add_omega0]

theorem small_block_order {κ ρ : Ordinal} (hκ : 0 < κ)
    (hρ : ρ < κ ^ (ω + 2)) : κ * ρ < κ ^ (ω + 2) := by
  simpa only [block_order] using (mul_lt_mul_of_pos_left hρ hκ)

end Erdos601.GuardedRepair

#print axioms Erdos601.GuardedRepair.guarded_excludes_interval
#print axioms Erdos601.GuardedRepair.guarded_independent
#print axioms Erdos601.GuardedRepair.gap_from_closed
#print axioms Erdos601.GuardedRepair.pad_block
#print axioms Erdos601.GuardedRepair.ancestor_at_marker
#print axioms Erdos601.GuardedRepair.cofinal_edge
#print axioms Erdos601.GuardedRepair.recover_tag
#print axioms Erdos601.GuardedRepair.block_order
#print axioms Erdos601.GuardedRepair.small_block_order
