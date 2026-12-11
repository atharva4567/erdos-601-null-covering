import Erdos601Graph

namespace Erdos601.BlockQuotient

open Set

private theorem rayless_of_ancestor_relation {J : Type*} {G : SimpleGraph J}
    {r : J → J → Prop} (depth : J → ℕ)
    (depth_lt : ∀ ⦃i j⦄, r i j → depth i < depth j)
    (trans : ∀ ⦃i j k⦄, r i j → r j k → r i k)
    (chain : ∀ ⦃i j k⦄, r i k → r j k → i = j ∨ r i j ∨ r j i)
    (no_branch : ¬ ∃ f : ℕ → J, ∀ n, r (f n) (f (n + 1)))
    (edges : ∀ ⦃i j⦄, G.Adj i j → r i j ∨ r j i) : Rayless G := by
  classical
  rintro ⟨f, injective, adjacent⟩
  have minimum (start : ℕ) : ∃ i ≥ start, ∀ j ≥ start, depth (f i) ≤ depth (f j) := by
    let P : ℕ → Prop := fun k => ∃ i ≥ start, depth (f i) = k
    have exists_depth : ∃ k, P k := ⟨depth (f start), start, le_rfl, rfl⟩
    obtain ⟨i, hi, hdepth⟩ := Nat.find_spec exists_depth
    exact ⟨i, hi, fun j hj => hdepth ▸ Nat.find_min' exists_depth ⟨j, hj, rfl⟩⟩
  choose pick hstart hmin using minimum
  have below_tail (start : ℕ) {j : ℕ} (hj : pick start < j) : r (f (pick start)) (f j) := by
    have hle : pick start + 1 ≤ j := hj
    induction j, hle using Nat.le_induction with
    | base =>
      rcases edges (adjacent (pick start)) with down | up
      · exact down
      · exact ((not_lt_of_ge (hmin start _ ((hstart start).trans (Nat.le_succ _))))
          (depth_lt up)).elim
    | succ k hk ih =>
      have before := ih (show pick start < k by omega)
      rcases edges (adjacent k) with down | up
      · exact trans before down
      · rcases chain before up with eq | down | up
        · have hindex := injective eq
          omega
        · exact down
        · have hk' : start ≤ k + 1 := (hstart start).trans (by omega)
          exact ((not_lt_of_ge (hmin start _ hk')) (depth_lt up)).elim
  let start : ℕ → ℕ := Nat.rec 0 (fun _ last => pick last + 1)
  apply no_branch
  refine ⟨fun n => f (pick (start n)), fun n => ?_⟩
  exact below_tail (start n) (hstart (start (n + 1)))

variable {V J : Type*}

/-- The path to the first child of `a` on the path toward a strict descendant `x`. -/
def childPath (path : V → List V) (a x : V) : List V :=
  (path x).take ((path a).length + 1)

private theorem ancestor_trans {path : V → List V} (injective : Function.Injective path)
    {x y z : V} (hxy : PathAncestor path x y) (hyz : PathAncestor path y z) :
    PathAncestor path x z :=
  ⟨hxy.1.trans hyz.1, fun eq => (Nat.ne_of_lt
    ((hxy.length_lt injective).trans (hyz.length_lt injective)))
    (congrArg (fun v => (path v).length) eq)⟩

/-- Recording a decreasing ordinal rank along each possible path guarantees
raylessness, regardless of whether different paths are jointly realizable. -/
theorem ranked_path_rayless {R : Type*} [Preorder R] [WellFoundedLT R]
    {path : V → List V} (injective : Function.Injective path) (rank : V → R)
    (rank_lt : ∀ ⦃x y⦄, PathAncestor path x y → rank y < rank x) :
    Rayless (pathComparability path) := by
  apply rayless_of_ancestor_relation (r := PathAncestor path) (fun x => (path x).length)
  · intro x y h
    exact h.length_lt injective
  · intro x y z h₁ h₂
    exact ancestor_trans injective h₁ h₂
  · intro x y z h₁ h₂
    exact PathAncestor.predecessor_comparable h₁ h₂
  · rintro ⟨f, step⟩
    have nonempty : (range (rank ∘ f)).Nonempty := ⟨_, 0, rfl⟩
    obtain ⟨n, hn⟩ := wellFounded_lt.min_mem _ nonempty
    exact (wellFounded_lt.not_lt_min _ (show rank (f (n + 1)) ∈ range (rank ∘ f)
      from ⟨n + 1, rfl⟩)) (hn ▸ rank_lt (step n))
  · intro x y h
    exact h

/-- Realized versions preserve the comparability of actual ranked paths. -/
theorem realized_adj_iff {W : Type*} {path : V → List V} {versions : W → List W}
    {realize : V → W} (injective : Function.Injective realize)
    (coherent : ∀ x, versions (realize x) = (path x).map realize) (x y : V) :
    (pathComparability versions).Adj (realize x) (realize y) ↔
      (pathComparability path).Adj x y := by
  have ancestor (v w : V) :
      PathAncestor versions (realize v) (realize w) ↔ PathAncestor path v w := by
    unfold PathAncestor
    rw [coherent, coherent, List.prefix_map_iff_of_injective injective]
    exact and_congr_right (fun _ => ⟨fun h eq => h (congrArg realize eq),
      fun h eq => h (injective eq)⟩)
  exact or_congr (ancestor x y) (ancestor y x)

private theorem childPath_stable {path : V → List V} (injective : Function.Injective path)
    {a x y : V} (hx : PathAncestor path a x) (hxy : PathAncestor path x y) :
    childPath path a x = childPath path a y := by
  have hxlen : (path a).length + 1 ≤ (path x).length := hx.length_lt injective
  have hylen := hxlen.trans hxy.1.length_le
  exact (hxy.1.take _).eq_of_length (by
    simp [Nat.min_eq_left hxlen, Nat.min_eq_left hylen])

/-- A request can precede another request only through one of its allocated children. -/
def Below (path : V → List V) (tag : J → V) (palette : J → Set (List V)) (i j : J) : Prop :=
  PathAncestor path (tag i) (tag j) ∧ childPath path (tag i) (tag j) ∈ palette i

def graph (path : V → List V) (tag : J → V) (palette : J → Set (List V)) : SimpleGraph J where
  Adj i j := Below path tag palette i j ∨ Below path tag palette j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.1.2 rfl) (fun h => h.1.2 rfl)⟩

variable {path : V → List V} {tag : J → V} {palette : J → Set (List V)}

/-- Repeated tags are allowed. Disjoint child palettes make the request graph rayless. -/
theorem graph_rayless (injective : Function.Injective path)
    (rayless : Rayless (pathComparability path))
    (disjoint : ∀ ⦃i j⦄, i ≠ j → tag i = tag j → Disjoint (palette i) (palette j)) :
    Rayless (graph path tag palette) := by
  apply rayless_of_ancestor_relation (r := Below path tag palette) (fun i => (path (tag i)).length)
  · intro i j h
    exact h.1.length_lt injective
  · intro i j k hij hjk
    exact ⟨ancestor_trans injective hij.1 hjk.1,
      (childPath_stable injective hij.1 hjk.1) ▸ hij.2⟩
  · intro i j k hik hjk
    rcases PathAncestor.predecessor_comparable hik.1 hjk.1 with eq | hij | hji
    · apply Or.inl
      by_contra ne
      exact Set.disjoint_left.mp (disjoint ne eq) hik.2 (by simpa only [eq] using hjk.2)
    · exact Or.inr (Or.inl ⟨hij, (childPath_stable injective hij hjk.1).symm ▸ hik.2⟩)
    · exact Or.inr (Or.inr ⟨hji, (childPath_stable injective hji hik.1).symm ▸ hjk.2⟩)
  · rintro ⟨f, step⟩
    have monotone : StrictMono (fun n => (path (tag (f n))).length) :=
      strictMono_nat_of_lt_succ fun n => (step n).1.length_lt injective
    exact rayless ⟨tag ∘ f, fun _ _ eq => monotone.injective (congrArg (fun v => (path v).length) eq),
      fun n => Or.inl (step n).1⟩
  · intro i j h
    exact h

private theorem covers_ancestor (injective : Function.Injective path)
    (disjoint : ∀ ⦃i j⦄, i ≠ j → tag i = tag j → Disjoint (palette i) (palette j))
    {i j : J} (different : i ≠ j) {x y : V}
    (hx : PathAncestor path (tag i) x) (hy : PathAncestor path (tag j) y)
    (px : childPath path (tag i) x ∈ palette i) (py : childPath path (tag j) y ∈ palette j)
    (edge : PathAncestor path x y) : (graph path tag palette).Adj i j := by
  have ancestor_y := ancestor_trans injective hx edge
  have py_i : childPath path (tag i) y ∈ palette i := (childPath_stable injective hx edge) ▸ px
  rcases PathAncestor.predecessor_comparable ancestor_y hy with eq | hij | hji
  · exact (Set.disjoint_left.mp (disjoint different eq) py_i (by simpa only [eq] using py)).elim
  · exact Or.inl ⟨hij, (childPath_stable injective hij hy).symm ▸ py_i⟩
  · exact Or.inr ⟨hji, (childPath_stable injective hji ancestor_y).symm ▸ py⟩

/-- The quotient contains every edge between distinct requests, even when their tags repeat. -/
theorem graph_covers (injective : Function.Injective path)
    (disjoint : ∀ ⦃i j⦄, i ≠ j → tag i = tag j → Disjoint (palette i) (palette j))
    {i j : J} (different : i ≠ j) {x y : V}
    (hx : PathAncestor path (tag i) x) (hy : PathAncestor path (tag j) y)
    (px : childPath path (tag i) x ∈ palette i) (py : childPath path (tag j) y ∈ palette j)
    (edge : (pathComparability path).Adj x y) : (graph path tag palette).Adj i j := by
  rcases edge with xy | yx
  · exact covers_ancestor injective disjoint different hx hy px py xy
  · exact (covers_ancestor injective disjoint different.symm hy hx py px yx).symm

#print axioms graph_rayless
#print axioms graph_covers
#print axioms ranked_path_rayless
#print axioms realized_adj_iff

end Erdos601.BlockQuotient
