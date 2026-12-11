import Erdos601TreeKernel
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Ordinal.Exponential

/-! One parent at the largest eligible marker, and decision trees.
Tags are total coordinate functions read only below their specified heights. -/
namespace Erdos601.SuslinAudit
open Set Order Erdos601.TreeKernel
universe u

section Parent
variable {V T D : Type*}


def Ext (ht : T → Ordinal.{u}) (bit : T → Ordinal.{u} → D) (x y : T) : Prop :=
  ht y ≤ ht x ∧ ∀ i < ht y, bit x i = bit y i

def Eligible (ht : T → Ordinal.{u}) (bit : T → Ordinal.{u} → D) (tag : V → T)
    (L : V → Finset Ordinal.{u}) (active : Set Ordinal.{u}) (guess : Ordinal.{u} → T) (x : V) (b : Ordinal.{u}) : Prop :=
  b ∈ active ∧ b ∈ L x ∧ b ≤ ht (tag x) ∧ Ext ht bit (tag x) (guess b)

/-- The splitting hypothesis asks for an alternative successor at each
proper prefix of a node. The menu hypothesis is the cut search test. -/
theorem parent_exists (ht : T → Ordinal.{u}) (bit : T → Ordinal.{u} → D) (tag : V → T)
    (L : V → Finset Ordinal.{u}) (active : Set Ordinal.{u}) (guess : Ordinal.{u} → T) (J : Ordinal.{u} → Set V)
    (lim : ∀ b ∈ active, Order.IsSuccLimit b)
    (old : ∀ b ∈ active, ht (guess b) < b)
    (cut : ∀ b ∈ active, ∀ y ∈ J b, ht (tag y) < b ∧ ∀ i ∈ L y, i < b)
    (split : ∀ t h, h < ht t → ∃ v, ht v = Order.succ h ∧
      (∀ i < h, bit v i = bit t i) ∧ bit v h ≠ bit t h)
    (menu : ∀ b ∈ active, ∀ v, Ext ht bit v (guess b) → ht v < b →
      ∀ q : Finset Ordinal.{u}, (∀ i ∈ q, i < b) → ∀ k : ℕ, ∃ y ∈ J b,
        Ext ht bit (tag y) v ∧ q ⊆ L y ∧ k < (L y).card)
    (x : V) (g : Ordinal.{u}) (eg : Eligible ht bit tag L active guess x g)
    (largest : ∀ b, Eligible ht bit tag L active guess x b → b ≤ g) :
    ∃ y ∈ J g, ht (tag y) < g ∧ (∀ i ∈ L y, i < g) ∧
      (∀ i ∈ L x, i < g → i ∈ L y) ∧ (L x).card < (L y).card ∧
      (∃ i < g, i < ht (tag y) ∧ bit (tag x) i ≠ bit (tag y) i) ∧
      ∀ b, Eligible ht bit tag L active guess x b → b ≠ g →
        Eligible ht bit tag L active guess y b ∧ b < ht (tag y) ∧
          ∀ i < b, bit (tag x) i = bit (tag y) i := by
  classical
  let F := (L x).filter (· < g)
  let h := max (ht (guess g)) (F.sup id)
  have oh := old g eg.1
  have hg : h < g := max_lt oh
    ((Finset.sup_lt_iff (bot_le.trans_lt oh)).mpr (fun _ hi ↦ (Finset.mem_filter.mp hi).2))
  have gh : ht (guess g) ≤ h := le_max_left .. 
  obtain ⟨v,hv,eq,ne⟩ := split (tag x) h (hg.trans_le eg.2.2.1)
  have hvg : ht v < g := hv.trans_lt ((lim g eg.1).succ_lt hg)
  have hvh : h < ht v := (Order.lt_succ h).trans_eq hv.symm
  have ev : Ext ht bit v (guess g) := by
    refine ⟨gh.trans hvh.le,fun i hi ↦ ?_⟩
    exact (eq i (hi.trans_le gh)).trans (eg.2.2.2.2 i hi)
  obtain ⟨y,hy,ey,sub,sz⟩ := menu g eg.1 v ev hvg F
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2) (L x).card
  have cp : ∀ i ∈ L x, i < g → i ∈ L y :=
    fun _ hi lt ↦ sub (Finset.mem_filter.mpr ⟨hi,lt⟩)
  refine ⟨y,hy,(cut g eg.1 y hy).1,(cut g eg.1 y hy).2,cp,sz,
    ⟨h,hg,hvh.trans_le ey.1,fun e ↦ ne ((ey.2 h hvh).symm.trans e.symm)⟩,?_⟩
  intro b eb nb
  have bg := (largest b eb).lt_of_ne nb
  have bh : b ≤ h := le_trans
    (Finset.le_sup (f := id) (show b ∈ F from Finset.mem_filter.mpr ⟨eb.2.1,bg⟩))
    (le_max_right ..)
  have byh := (bh.trans_lt hvh).trans_le ey.1
  have eqb (i : Ordinal.{u}) (hi : i < b) : bit (tag x) i = bit (tag y) i :=
    ((ey.2 i ((hi.trans_le bh).trans hvh)).trans (eq i (hi.trans_le bh))).symm
  have ub := old b eb.1
  exact ⟨⟨eb.1,cp b eb.2.1 bg,byh.le, (ub.trans byh).le,
    fun i hi ↦ (eqb i (hi.trans ub)).symm.trans (eb.2.2.2.2 i hi)⟩,byh,eqb⟩
end Parent

section Tree
variable {P T I : Type*} [Preorder P] [PartialOrder T] [LinearOrder I]

def Compatible (p q : P) := ∃ r, r ≤ p ∧ r ≤ q

/-- The indexed Knaster property allows repeated conditions. -/
theorem knaster_branch [Uncountable I] (small : ∀ i : I, (Iic i).Countable)
    (kn : ∀ f : I → P, ∃ A : Set I, ¬ A.Countable ∧
      ∀ i ∈ A, ∀ j ∈ A, Compatible (f i) (f j))
    (height : T → I) (read : P → T → Prop)
    (level : ∀ i, ∃ p t, read p t ∧ height t = i)
    (agree : ∀ p q x y, read p x → read q y → Compatible p q → x ≤ y ∨ y ≤ x) :
    ∃ C : Set T, (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) ∧
      ∀ i, ∃ x ∈ C, i < height x := by
  choose p t ht using level
  obtain ⟨A,big,good⟩ := kn p
  refine ⟨t '' A,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact agree _ _ _ _ (ht i).1 (ht j).1 (good i hi j hj)
  · intro i
    obtain ⟨j,hj,hji⟩ := Set.not_subset.mp (fun h ↦ big ((small i).mono h))
    exact ⟨t j,⟨j,hj,rfl⟩,(lt_of_not_ge hji).trans_eq (ht j).2.symm⟩

theorem ccc_trace (ccc : ∀ S : Set P, (∀ p ∈ S, ∀ q ∈ S, Compatible p q → p = q) →
    S.Countable) (read : P → T → Prop)
    (agree : ∀ p q x y, read p x → read q y → Compatible p q → x ≤ y ∨ y ≤ x)
    (A : Set T) (possible : ∀ x ∈ A, ∃ p, read p x)
    (anti : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) : A.Countable := by
  classical
  choose f hf using (show ∀ x : A, ∃ p, read p x.val from fun x ↦ possible _ x.property)
  have eq (x y : A) (c : Compatible (f x) (f y)) : x = y := by
    apply Subtype.ext
    exact (agree _ _ _ _ (hf x) (hf y) c).elim (anti _ x.property _ y.property)
      (fun h ↦ (anti _ y.property _ x.property h).symm)
  have hc : (range f).Countable := by
    apply ccc
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ c
    exact congrArg f (eq x y c)
  let _ : Countable (range f) := hc.to_subtype
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := fun x : A ↦ (⟨f x,mem_range_self x⟩ : range f))
  intro x y e
  exact eq x y ⟨f x,le_rfl,(congrArg Subtype.val e).le⟩

theorem pruned_in_kernel (ht : T → I) (fil : I → Set T)
    (U : Set T) (down : ∀ x ∈ U, ∀ y < x, y ∈ U)
    (extend : ∀ x ∈ U, ∀ i > ht x, ∃ y ∈ U, x ≤ y ∧ ht y = i)
    (strict : StrictMono ht)
    (capture : ∀ D : Set I, IsClub D → ∀ i, ∃ δ ∈ D, i < δ ∧
      ∀ z ∈ U, ht z < δ → z ∈ fil δ) :
    U ⊆ kernel ht fil := by
  intro t htU
  refine ⟨U,htU,?_⟩
  intro x hx
  refine ⟨hx,?_⟩
  intro D hd
  obtain ⟨δ,hδ,lt,hcap⟩ := capture D hd (ht x)
  obtain ⟨y,hy,le,he⟩ := extend x hx δ lt
  refine ⟨δ,⟨lt,y,hy,le,he,?_⟩,hδ⟩
  intro z hz
  exact ⟨down y hy z hz,hcap z (down y hy z hz) ((strict hz).trans_eq he)⟩

end Tree
end Erdos601.SuslinAudit
#print axioms Erdos601.SuslinAudit.parent_exists
#print axioms Erdos601.SuslinAudit.knaster_branch
#print axioms Erdos601.SuslinAudit.ccc_trace
#print axioms Erdos601.SuslinAudit.pruned_in_kernel
