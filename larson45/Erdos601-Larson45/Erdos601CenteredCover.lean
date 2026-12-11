import Std

namespace Erdos601

def ListIndependent (edge : V → V → Prop) (xs : List V) : Prop :=
  ∀ ⦃x y⦄, x ∈ xs → y ∈ xs → ¬ edge x y

def footprint (out : V → List V) (p : List V) : List V :=
  p ++ p.flatMap out

def Separates (xs : List V) (key : V → K) : Prop :=
  ∀ ⦃x y⦄, x ∈ xs → y ∈ xs → key x = key y → x = y

private theorem no_cross_edge
    {edge : V → V → Prop} {out : V → List V} {p q : List V}
    {key : V → K} (hout : ∀ ⦃x y⦄, edge x y → y ∈ out x)
    (hp : ListIndependent edge p) (hkey : Separates (footprint out p) key)
    (hcode : p.map key = q.map key)
    {x y : V} (hx : x ∈ p) (hy : y ∈ q) : ¬ edge x y := by
  intro hxy
  have hyFoot : y ∈ footprint out p :=
    List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨x, hx, hout hxy⟩))
  have hmem : key y ∈ p.map key := by
    rw [hcode]
    exact List.mem_map.mpr ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hmem
  have hzFoot : z ∈ footprint out p := List.mem_append.mpr (Or.inl hz)
  have heq : z = y := hkey hzFoot hyFoot hzy
  exact hp hx (heq ▸ hz) hxy

def labelPrefix (r : V → Nat → Bool) : Nat → V → List Bool
  | 0, _ => []
  | n + 1, v => r v n :: labelPrefix r n v

private theorem prefix_get
    {r : V → Nat → Bool} {x y : V} {n i : Nat}
    (h : labelPrefix r n x = labelPrefix r n y) (hi : i < n) : r x i = r y i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change r x n :: labelPrefix r n x = r y n :: labelPrefix r n y at h
    have hh := List.cons.inj h
    by_cases heq : i = n
    · simpa only [heq] using hh.1
    · exact ih hh.2 (by omega)

private theorem eventually_forall_mem (xs : List V) (P : V → Nat → Prop)
    (h : ∀ x ∈ xs, ∃ N, ∀ n, N ≤ n → P x n) :
    ∃ N, ∀ n, N ≤ n → ∀ x ∈ xs, P x n := by
  induction xs with
  | nil =>
    refine ⟨0, ?_⟩
    intro n hn x hx
    simp at hx
  | cons a xs ih =>
    obtain ⟨Na, ha⟩ := h a (List.mem_cons_self)
    obtain ⟨Ns, hs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    refine ⟨max Na Ns, ?_⟩
    intro n hn x hx
    rcases List.mem_cons.mp hx with hxa | hxs
    · subst x
      exact ha n (Nat.le_trans (Nat.le_max_left _ _) hn)
    · exact hs n (Nat.le_trans (Nat.le_max_right _ _) hn) x hxs

theorem prefix_separates_list (r : V → Nat → Bool)
    (hinj : Function.Injective r) (xs : List V) :
    ∃ n, Separates xs (labelPrefix r n) := by
  classical
  obtain ⟨N, hN⟩ := eventually_forall_mem xs
      (fun x n => ∀ y ∈ xs, labelPrefix r n x = labelPrefix r n y → x = y) (by
    intro x _
    apply eventually_forall_mem xs
    intro y _
    by_cases hxy : x = y
    · exact ⟨0, fun _ _ _ => hxy⟩
    · have hdiff : ∃ i, r x i ≠ r y i := by
        apply Classical.byContradiction
        intro h
        apply hxy
        apply hinj
        funext i
        exact Classical.byContradiction (fun hi => h ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := hdiff
      exact ⟨i + 1, fun n hn heq => (hi (prefix_get heq (by omega))).elim⟩)
  refine ⟨N, ?_⟩
  intro x y hx hy heq
  exact hN N (Nat.le_refl N) x hx y hy heq

/-- Finite independent sets in a graph with a finite-outdegree orientation admit
countably many signatures whose finite same-signature unions are independent. -/
theorem finite_orientation_centered_cover
    (edge : V → V → Prop) (out : V → List V)
    (hout : ∀ ⦃x y⦄, edge x y → y ∈ out x)
    (r : V → Nat → Bool) (hinj : Function.Injective r) :
    ∃ code : List V → Nat × List (List Bool),
      ∀ (family : List (List V)) (tag : Nat × List (List Bool)),
        (∀ p ∈ family, ListIndependent edge p ∧ code p = tag) →
          ListIndependent edge family.flatten := by
  classical
  let width : List V → Nat := fun p =>
    (prefix_separates_list r hinj (footprint out p)).choose
  have sep (p : List V) : Separates (footprint out p) (labelPrefix r (width p)) :=
    (prefix_separates_list r hinj (footprint out p)).choose_spec
  let code : List V → Nat × List (List Bool) :=
    fun p => (width p, p.map (labelPrefix r (width p)))
  refine ⟨code, ?_⟩
  intro family tag hfamily x y hx hy
  obtain ⟨p, hp, hxp⟩ := List.mem_flatten.mp hx
  obtain ⟨q, hq, hyq⟩ := List.mem_flatten.mp hy
  have htags : code p = code q := (hfamily p hp).2.trans (hfamily q hq).2.symm
  have hw : width p = width q := congrArg Prod.fst htags
  have hm : p.map (labelPrefix r (width p)) = q.map (labelPrefix r (width q)) :=
    congrArg Prod.snd htags
  rw [← hw] at hm
  exact no_cross_edge hout (hfamily p hp).1 (sep p) hm hxp hyq

private def triangular : Nat → Nat
  | 0 => 0
  | n + 1 => triangular n + n + 1

private theorem triangular_mono {a b : Nat} (h : a ≤ b) :
    triangular a ≤ triangular b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ b ih =>
    by_cases hab : a ≤ b
    · have h₁ := ih hab
      rw [triangular]
      omega
    · have : a = b + 1 := by omega
      simp [this]

private def pairCode (a b : Nat) : Nat :=
  triangular (a + b) + a

private theorem pairCode_inj {a b c d : Nat} (h : pairCode a b = pairCode c d) :
    a = c ∧ b = d := by
  have separated (w x y z : Nat) (hlt : w + x < y + z) :
      pairCode w x < pairCode y z := by
    have hm := triangular_mono (show w + x + 1 ≤ y + z by omega)
    rw [triangular] at hm
    unfold pairCode
    omega
  have hs : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with hab | hab | hab
    · exact False.elim ((Nat.ne_of_lt (separated a b c d hab)) h)
    · exact hab
    · exact False.elim ((Nat.ne_of_lt (separated c d a b hab)) h.symm)
  unfold pairCode at h
  rw [hs] at h
  omega

private def natListCode : List Nat → Nat
  | [] => 0
  | a :: as => pairCode a (natListCode as) + 1

private theorem natListCode_inj : Function.Injective natListCode := by
  intro as bs h
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => simp [natListCode] at h
  | cons a as ih =>
    cases bs with
    | nil => simp [natListCode] at h
    | cons b bs =>
      have hab : pairCode a (natListCode as) = pairCode b (natListCode bs) :=
        Nat.succ.inj h
      obtain ⟨rfl, habs⟩ := pairCode_inj hab
      rw [ih habs]

private theorem list_map_inj {f : A → B} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨hxy, htail⟩ := List.cons.inj h
      rw [hf hxy, ih htail]

private def bitCode (b : Bool) : Nat := if b then 1 else 0

private theorem bitCode_inj : Function.Injective bitCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitCode]

private def maskCode (xs : List Bool) : Nat :=
  natListCode (xs.map bitCode)

private theorem maskCode_inj : Function.Injective maskCode :=
  natListCode_inj.comp (list_map_inj bitCode_inj)

private def signatureCode (tag : Nat × List (List Bool)) : Nat :=
  pairCode tag.1 (natListCode (tag.2.map maskCode))

private theorem signatureCode_inj : Function.Injective signatureCode := by
  intro a b h
  obtain ⟨hwidth, hmask⟩ := pairCode_inj h
  exact Prod.ext hwidth (list_map_inj maskCode_inj (natListCode_inj hmask))

/-- A natural-number-indexed centered cover for finite independent conditions. -/
theorem finite_orientation_nat_centered_cover
    (edge : V → V → Prop) (out : V → List V)
    (hout : ∀ ⦃x y⦄, edge x y → y ∈ out x)
    (r : V → Nat → Bool) (hinj : Function.Injective r) :
    ∃ code : List V → Nat,
      ∀ (family : List (List V)) (tag : Nat),
        (∀ p ∈ family, ListIndependent edge p ∧ code p = tag) →
          ListIndependent edge family.flatten := by
  obtain ⟨code, hcode⟩ := finite_orientation_centered_cover edge out hout r hinj
  refine ⟨signatureCode ∘ code, ?_⟩
  intro family tag hfamily
  cases family with
  | nil =>
    intro x y hx hy
    simp at hx
  | cons p rest =>
    have hp := hfamily p List.mem_cons_self
    apply hcode (p :: rest) (code p)
    intro q hq
    have hq' := hfamily q hq
    exact ⟨hq'.1, signatureCode_inj (hq'.2.trans hp.2.symm)⟩
end Erdos601
