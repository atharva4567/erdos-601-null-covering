import Erdos601Adaptive
import Erdos601CohenRows

/-! A single cell coloring preserves all finite-rank tests for every union
of countably indexed pattern classes. No genericity of the coloring. -/
namespace Erdos601.VertexSlices
open Set Erdos601.Adaptive Erdos601.CohenRows
open scoped Ordinal Cardinal

private theorem split (A : ℕ → Set Index) :
    ∃ g : Index → Index, ∀ n, ¬(A n).Countable → ∀ t : Index,
      ¬{i ∈ A n | g i = t}.Countable := by
  classical
  obtain ⟨e⟩ := schedule
  have eq : Nonempty (Index ≃ Index × Index) := by
    apply Cardinal.eq.mp
    rw [Cardinal.mk_prod,Cardinal.lift_id]
    unfold Index
    rw [Cardinal.mk_toType,Ordinal.card_omega]
    exact (Cardinal.mul_eq_self Cardinal.aleph0_lt_aleph_one.le).symm
  obtain ⟨d⟩ := eq
  let u := e.trans (Equiv.prodCongr d (Equiv.refl ℕ))
  let R := fun n ↦ if (A n).Countable then (univ : Set Index) else A n
  have large (n) : ¬(R n).Countable := by
    dsimp [R]
    split
    · exact index_uncountable
    · assumption
  have step (i : Index) (p : ∀ j : Index, j < i → Index) :
      ∃ x ∈ R (u i).2, ∀ j (h : j < i), x ≠ p j h := by
    let _ := (past_countable i).to_subtype
    let f := fun j : Iio i ↦ p j.val j.property
    obtain ⟨x,hx,h⟩ := Set.not_subset.mp (show ¬ R (u i).2 ⊆ range f from
      fun sub ↦ large _ ((countable_range f).mono sub))
    exact ⟨x,hx,fun j lt he ↦ h ⟨⟨j,lt⟩,he.symm⟩⟩
  let f := wellFounded_lt.fix (C := fun _ : Index ↦ Index) (fun i p ↦ (step i p).choose)
  have spec (i) : f i ∈ R (u i).2 ∧ ∀ j < i, f i ≠ f j := by
    have h : f i = (step i (fun j _ ↦ f j)).choose := WellFounded.fix_eq _ _ _
    exact h.symm ▸ (step i (fun j _ ↦ f j)).choose_spec
  have inj : Function.Injective f := by
    intro i j hij
    by_contra h
    exact (lt_or_gt_of_ne h).elim (fun lt ↦ (spec j).2 i lt hij.symm)
      (fun lt ↦ (spec i).2 j lt hij)
  have : Nonempty Index := by
    by_contra h
    exact index_uncountable (countable_empty.mono (fun i _ ↦ (h ⟨i⟩).elim))
  let g := fun x ↦ (u (Function.invFun f x)).1.1
  refine ⟨g,fun n big t sm ↦ ?_⟩
  let w := fun i : Index ↦ f (u.symm ((t,i),n))
  have wi : Function.Injective w := by
    intro i j h
    exact congrArg (fun z : (Index × Index) × ℕ ↦ z.1.2) (u.symm.injective (inj h))
  apply index_uncountable
  apply (sm.preimage wi).mono
  intro i _
  change w i ∈ A n ∧ g (w i) = t
  constructor
  · simpa only [w,u.apply_symm_apply,R,if_neg big] using (spec (u.symm ((t,i),n))).1
  · simp only [g,w,Function.leftInverse_invFun inj _,u.apply_symm_apply]

variable {V P : Type} [LinearOrder V] [Countable P]

theorem preserve (c : V → Index) (A : P → Set V) :
    ∃ g : Index → Index, ∀ J : Set P, ∀ m : ℕ, ∀ t : Index,
      Hit (fun i ↦ {v | c v = i}) m ((⋃ p ∈ J, A p) ∩ {v | g (c v) = t}) ↔
      Hit (fun i ↦ {v | c v = i}) m (⋃ p ∈ J, A p) := by
  classical
  let cell := fun i ↦ {v | c v = i}
  let F := fun z : P × ℕ ↦ {i | Power Index z.2 (A z.1 ∩ cell i)}
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (P × ℕ)
  let D := fun n : ℕ ↦ ⋃ z : P × ℕ, ⋃ (_ : e z = n), F z
  have eq (z : P × ℕ) : D (e z) = F z := by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,h⟩ := mem_iUnion₂.mp hx
      exact (he hw) ▸ h
    · exact fun h ↦ mem_iUnion₂.mpr ⟨z,rfl,h⟩
  obtain ⟨g,hg⟩ := split D
  refine ⟨g,fun J m t ↦ ⟨fun h sm ↦ h (sm.mono ?_),fun h sm ↦ ?_⟩⟩
  · intro i hi
    exact power_mono (fun x hx ↦ ⟨hx.1.1,hx.2⟩) hi
  · have hc : Hit cell m (⋃ p : J, A p.val) := by
      rwa [iUnion_subtype]
    obtain ⟨p,hp⟩ := hit_cover cell m (fun p : J ↦ A p.val) hc
    have big : ¬ (D (e (p.val,m))).Countable := by rw [eq]; exact hp
    apply hg _ big t
    rw [eq]
    apply sm.mono
    intro i hi
    apply power_mono _ hi.1
    intro v hv
    have ci : c v = i := hv.2
    exact ⟨⟨mem_iUnion₂.mpr ⟨p.val,p.property,hv.1⟩,(congrArg g ci).trans hi.2⟩,hv.2⟩

end Erdos601.VertexSlices
#print axioms Erdos601.VertexSlices.split
#print axioms Erdos601.VertexSlices.preserve
