import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.Infix
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.Aleph

namespace Erdos601

open Set

universe u

/-- A ray has one distinct vertex for each natural number and an edge
between consecutive vertices. -/
def Rayless {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

/-- A set of vertices containing no adjacent pair. -/
def GraphIndependent {V : Type*} (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ ⦃v w⦄, v ∈ A → w ∈ A → ¬ G.Adj v w

/-- Ordinal partition property for a full-type independent set in a rayless graph. -/
def Partition (α : Ordinal.{u}) : Prop :=
  ∀ G : SimpleGraph α.ToType, Rayless G →
    ∃ A : Set α.ToType, GraphIndependent G A ∧
      Ordinal.type ((· < ·) : A → A → Prop) = α

section NormalForest

variable {V : Type u} {G : SimpleGraph V}

/-- A forest encoded by its finite root-to-vertex paths. Nonempty prefixes
are present, endpoints determine paths, and the final step of each
nontrivial path is an edge of the graph. -/
structure PathForest (G : SimpleGraph V) (T : Set (List V)) : Prop where
  nonempty_path : ∀ ⦃p⦄, p ∈ T → p ≠ []
  prefix_mem : ∀ ⦃p q⦄, q ∈ T → p ≠ [] → p <+: q → p ∈ T
  unique_end : ∀ ⦃p q⦄, p ∈ T → q ∈ T → p.getLast? = q.getLast? → p = q
  edge : ∀ ⦃p v w⦄, p ++ [v, w] ∈ T → G.Adj v w

/-- The vertices currently covered by a collection of forest paths. -/
def covered (T : Set (List V)) : Set V :=
  {v | ∃ p ∈ T, p.getLast? = some v}

private theorem covered_mono {T U : Set (List V)} (h : T ⊆ U) : covered T ⊆ covered U :=
  fun _ ⟨p, hp, he⟩ ↦ ⟨p, h hp, he⟩

/-- Connectivity through vertices outside the current forest. Both endpoints
lie outside, including in the path of length zero. -/
def OutsideReach (G : SimpleGraph V) (T : Set (List V)) (v w : V) : Prop :=
  v ∉ covered T ∧ w ∉ covered T ∧ Relation.ReflTransGen
    (fun a b ↦ a ∉ covered T ∧ b ∉ covered T ∧ G.Adj a b) v w

private theorem outsideReach_mono {T U : Set (List V)} (h : T ⊆ U) {v w : V}
    (hw : OutsideReach G U v w) : OutsideReach G T v w := by
  refine ⟨fun hv ↦ hw.1 (covered_mono h hv), fun hv ↦ hw.2.1 (covered_mono h hv), ?_⟩
  have hrel : (fun a b ↦ a ∉ covered U ∧ b ∉ covered U ∧ G.Adj a b) ≤
      (fun a b ↦ a ∉ covered T ∧ b ∉ covered T ∧ G.Adj a b) :=
    fun a b hab ↦ ⟨fun ha ↦ hab.1 (covered_mono h ha),
      fun hb ↦ hab.2.1 (covered_mono h hb), hab.2.2⟩
  exact Relation.ReflTransGen.mono hrel v w hw.2.2

/-- Edges within the forest and pairs linked through its complement have
prefix-comparable endpoint paths. -/
structure NormalPathForest (G : SimpleGraph V) (T : Set (List V)) : Prop
    extends PathForest G T where
  normal : ∀ ⦃p q v w⦄, p ∈ T → q ∈ T → p.getLast? = some v → q.getLast? = some w →
    (G.Adj v w ∨ ∃ a b, G.Adj v a ∧ OutsideReach G T a b ∧ G.Adj b w) →
    p <+: q ∨ q <+: p

private theorem normalPathForest_sUnion (C : Set (Set (List V)))
    (hC : ∀ T ∈ C, NormalPathForest G T) (hchain : IsChain (· ⊆ ·) C) :
    NormalPathForest G (⋃₀ C) := by
  have hboth : ∀ ⦃p q : List V⦄, p ∈ ⋃₀ C → q ∈ ⋃₀ C →
      ∃ T ∈ C, p ∈ T ∧ q ∈ T := by
    intro p q hp hq
    obtain ⟨T, hT, hp⟩ := mem_sUnion.mp hp
    obtain ⟨U, hU, hq⟩ := mem_sUnion.mp hq
    rcases hchain.total hT hU with h | h
    · exact ⟨U, hU, h hp, hq⟩
    · exact ⟨T, hT, hp, h hq⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro p ⟨T, hT, hp⟩
    exact (hC T hT).nonempty_path hp
  · rintro p q ⟨T, hT, hq⟩ hp hpq
    exact mem_sUnion.mpr ⟨T, hT, (hC T hT).prefix_mem hq hp hpq⟩
  · intro p q hp hq hEq
    obtain ⟨T, hT, hp, hq⟩ := hboth hp hq
    exact (hC T hT).unique_end hp hq hEq
  · rintro p v w ⟨T, hT, h⟩
    exact (hC T hT).edge h
  · intro p q v w hp hq hv hw hlink
    obtain ⟨T, hT, hp, hq⟩ := hboth hp hq
    apply (hC T hT).normal hp hq hv hw
    rcases hlink with h | ⟨a, b, ha, hab, hb⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, ha, outsideReach_mono (subset_sUnion_of_mem hT) hab, hb⟩

private theorem PathForest.ray_of_nested {T : Set (List V)} (hT : PathForest G T)
    (p : ℕ → List V) (hmem : ∀ n, p n ∈ T) (hlen : ∀ n, (p n).length = n + 1)
    (hprefix : ∀ n, p n <+: p (n + 1)) : ¬ Rayless G := by
  classical
  have hex (n : ℕ) : ∃ v, (p n).getLast? = some v := by
    cases h : (p n).getLast? with
    | none => exact False.elim (hT.nonempty_path (hmem n) (List.getLast?_eq_none_iff.mp h))
    | some v => exact ⟨v, rfl⟩
  choose f hf using hex
  intro hG
  apply hG
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    have heq := hT.unique_end (hmem i) (hmem j) ((hf i).trans (hij ▸ (hf j).symm))
    have hlength := congrArg List.length heq
    simpa only [hlen, Nat.add_right_cancel_iff] using hlength
  · intro n
    obtain ⟨tail, heq⟩ := hprefix n
    have hlenTail : tail.length = 1 := by
      have hlenEq := congrArg List.length heq
      simp only [List.length_append, hlen] at hlenEq
      omega
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hlenTail
    have hw : w = f (n + 1) := by
      have h := hf (n + 1)
      rw [← heq] at h
      simpa using h
    have hp : (p n).dropLast ++ [f n] = p n :=
      List.dropLast_append_getLast? _ (by simp [hf n])
    apply hT.edge (p := (p n).dropLast)
    rw [← hw]
    change (p n).dropLast ++ ([f n] ++ [w]) ∈ T
    rw [← List.append_assoc, hp, heq]
    exact hmem _

private theorem PathForest.exists_longest {T : Set (List V)} (hT : PathForest G T)
    (hG : Rayless G) (C : Set (List V)) (hCT : C ⊆ T) (hC : C.Nonempty)
    (hchain : ∀ p ∈ C, ∀ q ∈ C, p <+: q ∨ q <+: p) :
    ∃ q ∈ C, ∀ p ∈ C, p <+: q := by
  classical
  have hb : ∃ k : ℕ, ∀ p ∈ C, p.length ≤ k := by
    by_contra! h
    choose t ht htlen using h
    let p (n : ℕ) := (t n).take (n + 1)
    have hlen (n : ℕ) : (p n).length = n + 1 := by
      simp [p, Nat.min_eq_left (htlen n)]
    have hp (n : ℕ) : p n ∈ T := by
      apply hT.prefix_mem (hCT (ht n)) _ (List.take_prefix _ _)
      exact List.ne_nil_of_length_pos (by rw [hlen]; omega)
    apply hT.ray_of_nested p hp hlen _ hG
    intro n
    have hn' : n + 1 ≤ (t (n + 1)).length := (htlen (n + 1)).le
    have hsame : (t n).take (n + 1) = (t (n + 1)).take (n + 1) := by
      rcases hchain _ (ht n) _ (ht (n + 1)) with h | h
      · apply (h.take _).eq_of_length
        simp [Nat.min_eq_left (htlen n), Nat.min_eq_left hn']
      · symm
        apply (h.take _).eq_of_length
        simp [Nat.min_eq_left (htlen n), Nat.min_eq_left hn']
    change (t n).take (n + 1) <+: (t (n + 1)).take (n + 1 + 1)
    rw [hsame]
    exact List.take_prefix_take_left (Nat.le_succ _)
  obtain ⟨bound, hb⟩ := hb
  have hmax : ∃ q ∈ C, ∀ p ∈ C, p.length ≤ q.length := by
    induction bound with
    | zero =>
      obtain ⟨q, hq⟩ := hC
      exact ⟨q, hq, fun p hp ↦ (hb p hp).trans (Nat.zero_le _)⟩
    | succ n ih =>
      by_cases h : ∃ q ∈ C, q.length = n + 1
      · obtain ⟨q, hq, heq⟩ := h
        exact ⟨q, hq, fun p hp ↦ heq ▸ hb p hp⟩
      · apply ih
        intro p hp
        have hle := hb p hp
        have hne : p.length ≠ n + 1 := fun heq ↦ h ⟨p, hp, heq⟩
        omega
  obtain ⟨q, hq, hqmax⟩ := hmax
  refine ⟨q, hq, fun p hp ↦ ?_⟩
  exact (hchain p hp q hq).elim id (fun h ↦ (h.eq_of_length_le (hqmax p hp)) ▸ List.prefix_rfl)

private theorem outsideReach_symm {T : Set (List V)} {a b : V}
    (h : OutsideReach G T a b) : OutsideReach G T b a := by
  refine ⟨h.2.1, h.1, ?_⟩
  have hpath := h.2.2
  clear h
  induction hpath with
  | refl => exact .refl
  | tail _ hab ih =>
    exact (Relation.ReflTransGen.single ⟨hab.2.1, hab.1, hab.2.2.symm⟩).trans ih

private def Linked (G : SimpleGraph V) (T : Set (List V)) (v w : V) : Prop :=
  G.Adj v w ∨ ∃ a b, G.Adj v a ∧ OutsideReach G T a b ∧ G.Adj b w

private theorem linked_symm {T : Set (List V)} {a b : V} (h : Linked G T a b) :
    Linked G T b a := by
  rcases h with h | ⟨v, w, hv, hvw, hw⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨w, v, hw.symm, outsideReach_symm hvw, hv.symm⟩

private theorem NormalPathForest.extend {T : Set (List V)} (hT : NormalPathForest G T)
    {z : V} (hz : z ∉ covered T) (q : List V) (hq : q = [] ∨ q ∈ T)
    (hedge : ∀ v, q.getLast? = some v → G.Adj v z)
    (hlink : ∀ p ∈ T, ∀ v, p.getLast? = some v → Linked G T z v → p <+: q) :
    NormalPathForest G (insert (q ++ [z]) T) := by
  classical
  let r := q ++ [z]
  have hrend : r.getLast? = some z := by simp [r]
  have hnon : r ≠ [] := by simp [r]
  have hpre : q <+: r := List.prefix_append _ _
  have hsub : T ⊆ insert r T := subset_insert _ _
  have hcomp {p : List V} {v : V} (hp : p ∈ T) (hv : p.getLast? = some v)
      (h : Linked G (insert r T) z v) : p <+: r := by
    apply (hlink p hp v hv ?_).trans hpre
    rcases h with h | ⟨a, b, ha, hab, hb⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, ha, outsideReach_mono hsub hab, hb⟩
  change NormalPathForest G (insert r T)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases mem_insert_iff.mp hp with rfl | hp
    · exact hnon
    · exact hT.nonempty_path hp
  · intro p t ht hp hpt
    rcases mem_insert_iff.mp ht with rfl | ht
    · by_cases heq : p = r
      · exact mem_insert_iff.mpr (Or.inl heq)
      · have hlen := hpt.length_le
        have hlt : p.length < r.length := lt_of_le_of_ne hlen (fun h ↦ heq (hpt.eq_of_length h))
        have hle : p.length ≤ q.length := by simp [r] at hlt; omega
        have hpq : p <+: q := by
          rw [List.prefix_iff_eq_take] at hpt ⊢
          simpa only [r, List.take_append_of_le_length hle] using hpt
        rcases hq with hnil | hq
        · exact False.elim (hp (by rw [hnil] at hpq; simpa using hpq))
        · exact hsub (hT.prefix_mem hq hp hpq)
    · exact hsub (hT.prefix_mem ht hp hpt)
  · intro p t hp ht heq
    rcases mem_insert_iff.mp hp with rfl | hp <;> rcases mem_insert_iff.mp ht with rfl | ht
    · rfl
    · exact False.elim (hz ⟨t, ht, heq.symm.trans hrend⟩)
    · exact False.elim (hz ⟨p, hp, heq.trans hrend⟩)
    · exact hT.unique_end hp ht heq
  · intro p v w hp
    rcases mem_insert_iff.mp hp with heq | hp
    · have hw : w = z := Option.some.inj (by simpa [r] using congrArg List.getLast? heq)
      have hq' : p ++ [v] = q := by
        have := congrArg List.dropLast heq
        simpa [r, ← List.append_assoc] using this
      exact hw ▸ hedge v (by rw [← hq']; simp)
    · exact hT.edge hp
  · intro p t v w hp ht hv hw h
    rcases mem_insert_iff.mp hp with rfl | hp <;> rcases mem_insert_iff.mp ht with rfl | ht
    · exact Or.inl List.prefix_rfl
    · have hvz : v = z := Option.some.inj (hv.symm.trans hrend)
      exact Or.inr (hcomp ht hw (hvz ▸ h))
    · have hwz : w = z := Option.some.inj (hw.symm.trans hrend)
      exact Or.inl (hcomp hp hv (linked_symm (hwz ▸ h)))
    · apply hT.normal hp ht hv hw
      rcases h with h | ⟨a, b, ha, hab, hb⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, ha, outsideReach_mono hsub hab, hb⟩

/-- A rayless graph has a normal spanning forest. -/
theorem exists_normal_spanning_path_forest (hG : Rayless G) :
    ∃ T : Set (List V), NormalPathForest G T ∧ covered T = univ := by
  classical
  obtain ⟨T, hT, maximal⟩ := zorn_subset {T : Set (List V) | NormalPathForest G T}
    (fun C hC hchain ↦ ⟨⋃₀ C, normalPathForest_sUnion C hC hchain,
      fun _ h ↦ subset_sUnion_of_mem h⟩)
  change NormalPathForest G T at hT
  refine ⟨T, hT, eq_univ_of_forall ?_⟩
  intro x
  by_contra hx
  let C : Set (List V) := {p ∈ T | ∃ v b, p.getLast? = some v ∧ OutsideReach G T x b ∧ G.Adj b v}
  have hreach (z : V) (hz : OutsideReach G T x z) {v : V} (h : Linked G T z v) :
      ∃ b, OutsideReach G T x b ∧ G.Adj b v := by
    rcases h with h | ⟨a, b, ha, hab, hb⟩
    · exact ⟨z, hz, h⟩
    · exact ⟨b, ⟨hx, hab.2.1, (hz.2.2.tail ⟨hz.2.1, hab.1, ha⟩).trans hab.2.2⟩, hb⟩
  have hnoExtend : ∀ z q, z ∉ covered T → ¬ NormalPathForest G (insert (q ++ [z]) T) := by
    intro z q hz hnew
    apply hz
    refine ⟨q ++ [z], maximal hnew (subset_insert _ _) (mem_insert _ _), by simp⟩
  by_cases hC : C.Nonempty
  · have hchain : ∀ p ∈ C, ∀ q ∈ C, p <+: q ∨ q <+: p := by
      rintro p ⟨hp, v, a, hv, ha, hav⟩ q ⟨hq, w, b, hw, hb, hbw⟩
      have hab : OutsideReach G T a b := ⟨ha.2.1, hb.2.1,
        (outsideReach_symm ha).2.2.trans hb.2.2⟩
      exact hT.normal hp hq hv hw (Or.inr ⟨a, b, hav.symm, hab, hbw⟩)
    obtain ⟨q, hqC, hqmax⟩ := hT.toPathForest.exists_longest hG C (fun _ h ↦ h.1) hC hchain
    obtain ⟨hq, y, z, hqy, hz, hzy⟩ := hqC
    apply hnoExtend z q hz.2.1
    apply hT.extend hz.2.1 q (Or.inr hq)
    · exact fun v hv ↦ (Option.some.inj (hqy.symm.trans hv)) ▸ hzy.symm
    · intro p hp v hv h
      obtain ⟨b, hb, hbr⟩ := hreach z hz h
      exact hqmax p ⟨hp, v, b, hv, hb, hbr⟩
  · apply hnoExtend x [] hx
    apply hT.extend hx [] (Or.inl rfl)
    · simp
    · intro p hp v hv h
      obtain ⟨b, hb, hbr⟩ := hreach x ⟨hx, hx, .refl⟩ h
      exact False.elim (hC ⟨p, hp, v, b, hv, hb, hbr⟩)

private theorem prefix_of_common_extension {p q r : List V} (hp : p <+: r) (hq : q <+: r)
    (h : p.length ≤ q.length) : p <+: q := by
  rw [List.prefix_iff_eq_take] at hp hq
  rw [hp, hq]
  exact List.take_prefix_take_left h

private theorem take_eq_of_comparable {p q : List V} {k : ℕ}
    (hp : k ≤ p.length) (hq : k ≤ q.length) (hc : p <+: q ∨ q <+: p) :
    p.take k = q.take k := by
  have hlen : (p.take k).length = (q.take k).length := by
    simp [Nat.min_eq_left hp, Nat.min_eq_left hq]
  exact hc.elim (fun h ↦ (h.take _).eq_of_length hlen) (fun h ↦ ((h.take _).eq_of_length hlen.symm).symm)

/-- The graph of strictly comparable paths in a forest of a rayless graph
is rayless. A ray would eventually stay in one subtree at every depth. -/
theorem PathForest.no_comparability_ray {T : Set (List V)} (hT : PathForest G T)
    (hG : Rayless G) (p : ℕ → List V) (hmem : ∀ n, p n ∈ T) (hinj : Function.Injective p)
    (hcomp : ∀ n, p n <+: p (n + 1) ∨ p (n + 1) <+: p n) : False := by
  classical
  have stable_take (k start : ℕ) (hlong : ∀ m ≥ start, k ≤ (p m).length) :
      ∀ m ≥ start, (p m).take k = (p start).take k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (take_eq_of_comparable (hlong m hm) (hlong (m+1) (hm.trans (Nat.le_succ m)))
        (hcomp m)).symm.trans ih
  have stable_of_length (k start : ℕ) (hk : 0 < k) (hlong : ∀ m ≥ start, k ≤ (p m).length) :
      ∃ q ∈ T, q.length = k ∧ ∀ m ≥ start, q <+: p m := by
    let q := (p start).take k
    have hq : q.length = k := by simp [q, Nat.min_eq_left (hlong start le_rfl)]
    refine ⟨q, hT.prefix_mem (hmem start) (List.ne_nil_of_length_pos (by rw [hq]; exact hk))
      (List.take_prefix _ _), hq, ?_⟩
    intro m hm
    change (p start).take k <+: p m
    rw [← stable_take k start hlong m hm]
    exact List.take_prefix _ _
  have stable (n : ℕ) : ∃ q ∈ T, q.length = n+1 ∧ ∃ start, ∀ m ≥ start, q <+: p m := by
    induction n with
    | zero =>
      have hlong : ∀ m ≥ 0, 1 ≤ (p m).length :=
        fun m _ ↦ List.length_pos_iff.mpr (hT.nonempty_path (hmem m))
      obtain ⟨q, hq, hlen, hp⟩ := stable_of_length 1 0 (by decide) hlong
      exact ⟨q, hq, hlen, 0, hp⟩
    | succ n ih =>
      obtain ⟨q, _, hq, start, hprefix⟩ := ih
      have havoid : ∃ next, start ≤ next ∧ ∀ m ≥ next, p m ≠ q := by
        by_cases h : ∃ i, p i = q
        · obtain ⟨i, hi⟩ := h
          refine ⟨max start (i+1), le_max_left _ _, ?_⟩
          intro m hm heq
          have := hinj (hi.trans heq.symm)
          have := (le_max_right start (i+1)).trans hm
          omega
        · exact ⟨start, le_rfl, fun m _ heq ↦ h ⟨m, heq⟩⟩
      obtain ⟨next, hsn, hnext⟩ := havoid
      have hlong (m : ℕ) (hm : next ≤ m) : n+2 ≤ (p m).length := by
        have hp := hprefix m (hsn.trans hm)
        have hle := hp.length_le
        have hneq : q.length ≠ (p m).length := fun h ↦ hnext m hm (hp.eq_of_length h).symm
        omega
      obtain ⟨r, hr, hlen, hp⟩ := stable_of_length (n+2) next (by omega) hlong
      exact ⟨r, hr, hlen, next, hp⟩
  choose q hq hlen start hstable using stable
  apply hT.ray_of_nested q hq hlen _ hG
  intro n
  exact prefix_of_common_extension
    (hstable n _ (le_max_left (start n) (start (n+1))))
    (hstable (n+1) _ (le_max_right (start n) (start (n+1)))) (by rw [hlen, hlen]; omega)

/-- Strict ancestry in a spanning forest given by root-to-vertex paths. -/
def PathAncestor (p : V → List V) (v w : V) : Prop :=
  p v <+: p w ∧ v ≠ w

theorem PathAncestor.length_lt {p : V → List V} (hp : Function.Injective p)
    {v w : V} (h : PathAncestor p v w) : (p v).length < (p w).length :=
  lt_of_le_of_ne h.1.length_le fun heq ↦ h.2 (hp (h.1.eq_of_length heq))

theorem PathAncestor.unique_at_length {p : V → List V} (hp : Function.Injective p)
    {v w z : V} (hlen : (p v).length = (p w).length)
    (hv : PathAncestor p v z) (hw : PathAncestor p w z) : v = w :=
  hp ((prefix_of_common_extension hv.1 hw.1 hlen.le).eq_of_length hlen)

theorem PathAncestor.predecessor_comparable {p : V → List V} {v w z : V}
    (hv : PathAncestor p v z) (hw : PathAncestor p w z) :
    v = w ∨ PathAncestor p v w ∨ PathAncestor p w v := by
  by_cases h : v = w
  · exact Or.inl h
  · rcases le_total (p v).length (p w).length with hle | hle
    · exact Or.inr (Or.inl ⟨prefix_of_common_extension hv.1 hw.1 hle, h⟩)
    · exact Or.inr (Or.inr ⟨prefix_of_common_extension hw.1 hv.1 hle, Ne.symm h⟩)

/-- The simple graph joining exactly the distinct comparable vertices. -/
def pathComparability (p : V → List V) : SimpleGraph V where
  Adj v w := PathAncestor p v w ∨ PathAncestor p w v
  symm := ⟨by intro _ _ h; exact h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h ↦ h.2 rfl) (fun h ↦ h.2 rfl)⟩

/-- A spanning path labelling with a rayless comparability graph which
contains the original rayless graph. -/
theorem exists_normal_rayless_comparability (hG : Rayless G) :
    ∃ (T : Set (List V)) (p : V → List V), PathForest G T ∧
      (∀ v, p v ∈ T ∧ (p v).getLast? = some v) ∧
      G ≤ pathComparability p ∧ Rayless (pathComparability p) := by
  classical
  obtain ⟨T, hT, hspanning⟩ := exists_normal_spanning_path_forest hG
  have hpath (v : V) : ∃ p ∈ T, List.getLast? p = some v := by
    have hv : v ∈ covered T := hspanning ▸ mem_univ v
    exact hv
  choose p hp hlast using hpath
  refine ⟨T, p, hT.toPathForest, fun v ↦ ⟨hp v, hlast v⟩, ?_, ?_⟩
  · intro v w h
    exact (hT.normal (hp v) (hp w) (hlast v) (hlast w) (Or.inl h)).elim
      (fun hpre ↦ Or.inl ⟨hpre, h.ne⟩) (fun hpre ↦ Or.inr ⟨hpre, h.ne.symm⟩)
  · rintro ⟨f, hf, hstep⟩
    have hpinj : Function.Injective p := fun v w heq ↦
      Option.some.inj ((hlast v).symm.trans (heq ▸ hlast w))
    exact hT.toPathForest.no_comparability_ray hG (p ∘ f) (fun n ↦ hp (f n))
      (hpinj.comp hf) (fun n ↦ (hstep n).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))

end NormalForest

open scoped Cardinal Ordinal

/-- Every uncountable subset of an interval of type `ω₁` has type `ω₁`. -/
theorem type_eq_omega_one_of_not_countable {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (A J : Set V) (hAJ : A ⊆ J) (hJ : Ordinal.type ((· < ·) : J → J → Prop) = ω₁)
    (hA : ¬ A.Countable) : Ordinal.type ((· < ·) : A → A → Prop) = ω₁ := by
  apply le_antisymm ((Ordinal.type_mono hAJ).trans hJ.le)
  by_contra! h
  apply hA
  have hcard := Cardinal.lt_omega_iff_card_lt.mp h
  rw [Ordinal.card_type] at hcard
  exact Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hcard)

/-- The first uncountable ordinal satisfies the partition property in ZFC. -/
theorem partition_omega_one : Partition (ω₁ : Ordinal.{u}) := by
  intro G hG
  obtain ⟨T, p, _, hp, hsub, _⟩ := exists_normal_rayless_comparability hG
  have hpinj : Function.Injective p := fun v w heq ↦
    Option.some.inj ((hp v).2.symm.trans (heq ▸ (hp w).2))
  let level (n : ℕ) : Set (ω₁ : Ordinal.{u}).ToType := {v | (p v).length = n}
  have hcover : (⋃ n, level n) = univ := by
    ext v
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨(p v).length, rfl⟩
  have hex : ∃ n, ¬ (level n).Countable := by
    by_contra! hc
    have hu := Set.countable_iUnion hc
    rw [hcover, Set.countable_univ_iff, ← Cardinal.mk_le_aleph0_iff,
      Cardinal.mk_toType, Ordinal.card_omega] at hu
    exact Cardinal.aleph0_lt_aleph_one.not_ge hu
  obtain ⟨n, hn⟩ := hex
  have ht : typeLT ↥(Set.univ : Set (ω₁ : Ordinal.{u}).ToType) = ω₁ := by
    exact OrderIso.Set.univ.ordinalType_congr.trans (Ordinal.type_toType _)
  refine ⟨level n, ?_, type_eq_omega_one_of_not_countable _ _ (subset_univ _) ht hn⟩
  intro v w hv hw hadj
  have hlen : (p v).length = (p w).length := (show (p v).length = n from hv).trans hw.symm
  exact (hsub hadj).elim (fun h ↦ (ne_of_lt (h.length_lt hpinj)) hlen)
    (fun h ↦ (ne_of_lt (h.length_lt hpinj)) hlen.symm)

/-- The thinning construction in the countable base case. Every infinite
vertex set in a rayless graph contains an infinite independent subset. -/
theorem infinite_independent_subset {V : Type u} {G : SimpleGraph V} (hG : Rayless G)
    (S : Set V) (hS : S.Infinite) : ∃ A ⊆ S, A.Infinite ∧ GraphIndependent G A := by
  classical
  let InfSet := {s : Set V // s.Infinite}
  have next (s : InfSet) : ∃ (v : V) (b : Bool) (t : InfSet),
      v ∈ s.1 ∧ t.1 ⊆ s.1 \ {v} ∧ (∀ w ∈ t.1, G.Adj v w ↔ b = true) := by
    obtain ⟨v, hv⟩ := s.2.nonempty
    let N := {w ∈ s.1 \ {v} | G.Adj v w}
    let M := {w ∈ s.1 \ {v} | ¬ G.Adj v w}
    have heq : N ∪ M = s.1 \ {v} := by
      ext w
      change (_ ∧ G.Adj v w) ∨ (_ ∧ ¬ G.Adj v w) ↔ w ∈ s.1 \ {v}
      by_cases h : G.Adj v w <;> simp [h]
    have hnm : (N ∪ M).Infinite := heq ▸ s.2.sdiff (finite_singleton v)
    rcases infinite_union.mp hnm with hN | hM
    · exact ⟨v, true, ⟨N, hN⟩, hv, fun _ h ↦ h.1, fun _ h ↦ iff_of_true h.2 rfl⟩
    · exact ⟨v, false, ⟨M, hM⟩, hv, fun _ h ↦ h.1,
        fun _ h ↦ iff_of_false h.2 (by decide)⟩
  choose chooseV chooseB remainder hnext using next
  let R : ℕ → InfSet := Nat.rec ⟨S, hS⟩ (fun _ r ↦ remainder r)
  let f (n : ℕ) := chooseV (R n)
  let b (n : ℕ) := chooseB (R n)
  have hanti : Antitone (fun n ↦ (R n).1) := by
    apply antitone_nat_of_succ_le
    exact fun n ↦ (hnext (R n)).2.1.trans sdiff_subset
  have hf (n : ℕ) : f n ∈ (R n).1 := (hnext (R n)).1
  have hlater (i j : ℕ) (hij : i < j) : f j ∈ (R (i+1)).1 := hanti hij (hf j)
  have hdiff (i j : ℕ) (hij : i < j) : f i ≠ f j := by
    intro heq
    exact ((hnext (R i)).2.1 (hlater i j hij)).2 (mem_singleton_iff.mpr heq.symm)
  have hinj : Function.Injective f := by
    intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (hdiff i j h heq)
    · exact h
    · exact False.elim (hdiff j i h heq.symm)
  have hrel (i j : ℕ) (hij : i < j) : G.Adj (f i) (f j) ↔ b i = true :=
    (hnext (R i)).2.2 _ (hlater i j hij)
  let same (c : Bool) : Set ℕ := {i | b i = c}
  have hUnion : same true ∪ same false = Set.univ := by
    ext n
    cases h : b n <;> simp [same, h]
  have hbig : (same true ∪ same false).Infinite := hUnion ▸ Set.infinite_univ
  rcases infinite_union.mp hbig with htrue | hfalse
  · let k := htrue.natEmbedding (same true)
    have hk : Function.Injective (fun n ↦ (k n).val) := Subtype.val_injective.comp k.injective
    apply False.elim (hG ⟨fun n ↦ f (k n), hinj.comp hk, ?_⟩)
    intro n
    have hneq : (k n).val ≠ (k (n+1)).val := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self n) (hk h)
    rcases lt_or_gt_of_ne hneq with hlt | hlt
    · exact (hrel _ _ hlt).mpr (k n).property
    · exact ((hrel _ _ hlt).mpr (k (n+1)).property).symm
  · let k := hfalse.natEmbedding (same false)
    let out (n : ℕ) := f (k n)
    have hk : Function.Injective (fun n ↦ (k n).val) := Subtype.val_injective.comp k.injective
    refine ⟨Set.range out, ?_, Set.infinite_range_of_injective (hinj.comp hk), ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact hanti (Nat.zero_le _) (hf (k n))
    · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hadj
      have hnone (a : ℕ) : b (k a) ≠ true := by
        have h : b (k a) = false := (k a).property
        simp [h]
      rcases lt_trichotomy (k i).val (k j).val with h | h | h
      · exact hnone i ((hrel _ _ h).mp hadj)
      · exact G.irrefl (by simpa only [out, h] using hadj)
      · exact hnone j ((hrel _ _ h).mp hadj.symm)

#print axioms exists_normal_spanning_path_forest
#print axioms exists_normal_rayless_comparability
#print axioms partition_omega_one
#print axioms infinite_independent_subset

end Erdos601
