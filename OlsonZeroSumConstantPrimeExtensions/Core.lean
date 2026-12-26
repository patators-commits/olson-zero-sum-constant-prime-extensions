module

public import OlsonZeroSumConstantPrimeExtensions.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic

@[expose] public section

open Finset

open scoped Classical

section General

variable {G : Type*} [AddCommGroup G]

theorem olson_le_of {k : ℕ}
    (h : ∀ A : Finset G, A.card = k → ¬ IsZeroSumFree A) :
    olsonConstant G ≤ k := by
  unfold olsonConstant
  exact Nat.sInf_le
    (show k ∈ {j : ℕ | ∀ A : Finset G,
      A.card = j → ¬ IsZeroSumFree A} from h)

theorem olson_spec [Fintype G] :
    ∀ A : Finset G, A.card = olsonConstant G →
      ¬ IsZeroSumFree A := by
  let P := {k : ℕ | ∀ A : Finset G,
    A.card = k → ¬ IsZeroSumFree A}
  have hP : P.Nonempty := by
    refine ⟨Fintype.card G + 1, ?_⟩
    intro A hA _
    have h := card_le_univ A
    omega
  exact Nat.sInf_mem hP

theorem card_lt_olson [Fintype G] {A : Finset G}
    (hA : IsZeroSumFree A) :
    A.card < olsonConstant G := by
  apply lt_of_not_ge
  intro h
  have hn : (A.powersetCard (olsonConstant G)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos h
  obtain ⟨S, hS⟩ := hn
  obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hS
  apply olson_spec S hc
  intro T hT ht
  exact hA T (hT.trans hsub) ht

theorem exists_olson_witness (G : Type*) [AddCommGroup G]
    [Fintype G] :
    ∃ A : Finset G, IsZeroSumFree A ∧
      A.card + 1 = olsonConstant G := by
  have he : IsZeroSumFree (∅ : Finset G) := by
    rintro S hS ⟨x, hx⟩
    have h : x ∈ (∅ : Finset G) := hS hx
    simp at h
  have hp : 0 < olsonConstant G := by
    simpa using card_lt_olson he
  by_contra hn
  have hu : olsonConstant G ≤ olsonConstant G - 1 := by
    apply olson_le_of
    intro A hA hf
    exact hn ⟨A, hf, by omega⟩
  omega

theorem zero_not_mem_free {A : Finset G}
    (hA : IsZeroSumFree A) : (0 : G) ∉ A := by
  intro hz
  exact hA {0} (singleton_subset_iff.mpr hz)
    (singleton_nonempty _) (by simp)

theorem olson_le_card (G : Type*) [AddCommGroup G]
    [Fintype G] : olsonConstant G ≤ Fintype.card G := by
  obtain ⟨A, hA, hc⟩ := exists_olson_witness G
  have h := card_le_univ (insert (0 : G) A)
  rw [card_insert_of_notMem (zero_not_mem_free hA)] at h
  omega

theorem imageFree {ι : Type*} [DecidableEq G]
    {s : Finset ι} {f : ι → G}
    (hi : Set.InjOn f ↑s)
    (hf : ∀ t ⊆ s, t.Nonempty → ∑ i ∈ t, f i ≠ 0) :
    IsZeroSumFree (s.image f) := by
  intro T hT hne
  let t := s.filter (fun i => f i ∈ T)
  have hs : t ⊆ s := filter_subset _ _
  have he : t.image f = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi').2
    · intro hx
      obtain ⟨i, hi', rfl⟩ := mem_image.mp (hT hx)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi', hx⟩, rfl⟩
  have ht : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [← he] at hx
    obtain ⟨i, hi', _⟩ := mem_image.mp hx
    exact ⟨i, hi'⟩
  have hit : Set.InjOn f ↑t := by
    intro i h₁ j h₂ hij
    exact hi (hs h₁) (hs h₂) hij
  rw [← he, sum_image hit]
  exact hf t hs ht

theorem splitSum {α β : Type*} [DecidableEq α]
    [AddCommMonoid β] (s t : Finset α) (f : α → β) :
    (∑ x ∈ s \ t, f x) + (∑ x ∈ s ∩ t, f x) =
      ∑ x ∈ s, f x := by
  have he : s \ t = s \ (s ∩ t) := by
    ext x
    simp only [mem_sdiff, mem_inter]
    by_cases hx : x ∈ s <;> simp [hx]
  rw [he]
  exact sum_sdiff (show s ∩ t ⊆ s from inter_subset_left)

end General

theorem twice_triangle (k : ℕ) :
    2 * (∑ i ∈ range k, (i + 1)) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

theorem cyclic_olson_lower (n k : ℕ)
    (h : k * (k + 1) / 2 < n) :
    k + 1 ≤ olsonConstant (ZMod n) := by
  have ht := twice_triangle k
  have small : (∑ i ∈ range k, (i + 1)) < n := by
    omega
  let _ : NeZero n := ⟨by omega⟩
  let f : ℕ → ZMod n := fun i => ((i + 1 : ℕ) : ZMod n)
  have below (i : ℕ) (hi : i ∈ range k) : i + 1 < n := by
    exact lt_of_le_of_lt
      (single_le_sum (f := fun j : ℕ => j + 1)
        (fun _ _ => Nat.zero_le _) hi) small
  have hin : Set.InjOn f ↑(range k) := by
    intro i hi j hj hij
    have e := congrArg ZMod.val hij
    dsimp [f] at e
    rw [ZMod.val_natCast_of_lt (below i hi),
        ZMod.val_natCast_of_lt (below j hj)] at e
    omega
  have hf : IsZeroSumFree ((range k).image f) := by
    apply imageFree hin
    intro t hsub hne hz
    have hs : (∑ i ∈ t, (i + 1)) < n := by
      exact lt_of_le_of_lt
        (sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => Nat.zero_le _)) small
    obtain ⟨i, hi⟩ := hne
    have hl : i + 1 ≤ ∑ j ∈ t, (j + 1) :=
      single_le_sum (f := fun j : ℕ => j + 1)
        (fun _ _ => Nat.zero_le _) hi
    have hc : ((∑ j ∈ t, (j + 1) : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_sum]
      exact hz
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt hs, ZMod.val_zero] at hv
    omega
  have hc := card_lt_olson hf
  rw [card_image_of_injOn hin, card_range] at hc
  omega

section ExponentTwo

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem powerset_bound_of_exponent_two
    (h₂ : ∀ x : G, x + x = 0)
    {A : Finset G} (hA : IsZeroSumFree A) :
    2 ^ A.card ≤ Fintype.card G := by
  let f : Finset G → G := fun s => ∑ x ∈ s, x
  have split (s t : Finset G) :
      f (s \ t) + f (s ∩ t) = f s :=
    splitSum s t (fun x => x)
  have sub (s t : Finset G) (hs : s ⊆ A) (ht : t ⊆ A)
      (he : f s = f t) : s ⊆ t := by
    intro x hx
    by_contra hxt
    have hsub : (s \ t) ∪ (t \ s) ⊆ A := by
      intro y hy
      rcases mem_union.mp hy with h | h
      · exact hs (mem_sdiff.mp h).1
      · exact ht (mem_sdiff.mp h).1
    have hne : ((s \ t) ∪ (t \ s)).Nonempty :=
      ⟨x, mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx, hxt⟩))⟩
    have hd : Disjoint (s \ t) (t \ s) := by
      refine disjoint_left.mpr ?_
      intro y hy hz
      exact (mem_sdiff.mp hy).2 (mem_sdiff.mp hz).1
    have eq : f (s \ t) = f (t \ s) := by
      have e : f (s \ t) + f (s ∩ t) =
          f (t \ s) + f (s ∩ t) := by
        rw [split, he, inter_comm s t, split]
      exact add_right_cancel e
    apply hA _ hsub hne
    rw [sum_union hd]
    change f (s \ t) + f (t \ s) = 0
    rw [eq, h₂]
  have hin : Set.InjOn f ↑A.powerset := by
    intro s hs t ht he
    have h₁ := mem_powerset.mp hs
    have h₂' := mem_powerset.mp ht
    ext x
    exact ⟨fun hx => sub s t h₁ h₂' he hx,
      fun hx => sub t s h₂' h₁ he.symm hx⟩
  have hc := card_le_univ (A.powerset.image f)
  rw [card_image_of_injOn hin, card_powerset] at hc
  exact hc

end ExponentTwo

theorem binary_card (r : ℕ) :
    Fintype.card (BinaryGroup r) = 2 ^ r := by
  simp [BinaryGroup, ZMod.card]

theorem elementary_two_olson (r : ℕ) :
    olsonConstant (Fin r → ZMod 2) = r + 1 := by
  apply le_antisymm
  · apply olson_le_of
    intro A hcard hA
    have h₂ : ∀ x : BinaryGroup r, x + x = 0 := by
      intro x
      funext i
      change x i + x i = 0
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    have h := powerset_bound_of_exponent_two h₂ hA
    rw [binary_card, hcard, pow_succ] at h
    have hp : 0 < (2 : ℕ) ^ r := by positivity
    omega
  · let e : Fin r → BinaryGroup r :=
      fun i j => if i = j then 1 else 0
    have hin : Set.InjOn e ↑(univ : Finset (Fin r)) := by
      intro i _ j _ he
      by_contra hij
      have h := congrFun he j
      simp [e, hij] at h
    have hf : IsZeroSumFree ((univ : Finset (Fin r)).image e) := by
      apply imageFree hin
      intro t _ hne hz
      obtain ⟨i, hi⟩ := hne
      have h := congrFun hz i
      simp [Finset.sum_apply, e, hi] at h
    have hc := card_lt_olson hf
    rw [card_image_of_injOn hin, card_univ, Fintype.card_fin] at hc
    exact hc

theorem binary_growth (r : ℕ) :
    r * (r + 1) < 2 * 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ]
    by_cases h : 2 ≤ r
    · nlinarith [Nat.mul_le_mul_right (r + 1) h]
    · have h' : r = 0 ∨ r = 1 := by omega
      rcases h' with h₀ | h₁
      · subst r
        decide
      · subst r
        decide

theorem erdos_olson_threshold_binary (r : ℕ)
    (A : Finset (Fin r → ZMod 2))
    (h : Real.sqrt (2 * Fintype.card (Fin r → ZMod 2)) ≤ A.card) :
    ¬ IsZeroSumFree A := by
  intro hf
  have hc := card_lt_olson hf
  rw [elementary_two_olson] at hc
  have ha : A.card ≤ r := by omega
  have hn : A.card * A.card <
      2 * Fintype.card (Fin r → ZMod 2) := by
    rw [binary_card]
    exact lt_of_le_of_lt
      (Nat.mul_le_mul ha (show A.card ≤ r + 1 by omega))
      (binary_growth r)
  have hr : (A.card : ℝ) * A.card <
      2 * (Fintype.card (Fin r → ZMod 2) : ℝ) := by
    exact_mod_cast hn
  have hl := mul_self_le_mul_self (Real.sqrt_nonneg _) h
  rw [← pow_two, Real.sq_sqrt (by positivity)] at hl
  exact (not_le_of_gt hr) hl

theorem subocz_conjecture_binary (r : ℕ) :
    olsonConstant (Fin r → ZMod 2) ≤
      olsonConstant (ZMod (Fintype.card (Fin r → ZMod 2))) := by
  rw [elementary_two_olson, binary_card]
  apply cyclic_olson_lower
  have h := binary_growth r
  omega

theorem prime_olson_upper (p : ℕ) (hp : Nat.Prime p) :
    olsonConstant (ZMod p) ≤ p / 2 + 1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  by_cases hp₂ : p = 2
  · have h := olson_le_card (ZMod p)
    rw [ZMod.card] at h
    omega
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp₂
  have noTwo (x : ZMod p) (hx : x + x = 0) : x = 0 := by
    have hpx : p • x = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have he : k * 2 + 1 = p := by omega
    have ht : (k * 2 + 1) • x = 0 :=
      (congrArg (fun m : ℕ => m • x) he).trans hpx
    rw [add_smul, mul_smul, two_smul, hx,
      smul_zero, one_smul, zero_add] at ht
    exact ht
  obtain ⟨A, hA, hc⟩ := exists_olson_witness (ZMod p)
  let f : ZMod p → ZMod p := fun x => -x
  have hin : Set.InjOn f ↑A := by
    intro x _ y _ h
    exact neg_injective h
  have hd : Disjoint A (A.image f) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y, hy, he⟩ := mem_image.mp hx'
    change -y = x at he
    have hxy : x + y = 0 := by rw [← he, neg_add_cancel]
    by_cases h : x = y
    · subst y
      exact zero_not_mem_free hA ((noTwo x hxy) ▸ hx)
    · have hs : ({x, y} : Finset (ZMod p)) ⊆ A := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      exact hA {x, y} hs (by simp) (by simp [h, hxy])
  have hu := card_le_univ (A ∪ A.image f)
  rw [card_union_of_disjoint hd, card_image_of_injOn hin,
    ZMod.card] at hu
  omega

section Extension

variable {K G Q : Type*}
  [AddCommGroup K] [AddCommGroup G] [AddCommGroup Q]
  [Fintype K] [Fintype G] [Fintype Q]

theorem olson_extension_lower
    (i : K →+ G) (p : G →+ Q)
    (hi : Function.Injective i)
    (hp : Function.Surjective p)
    (hz : ∀ x : K, p (i x) = 0) :
    olsonConstant K + olsonConstant Q ≤ olsonConstant G + 1 := by
  obtain ⟨s, hs, hcs⟩ := exists_olson_witness K
  obtain ⟨t, ht, hct⟩ := exists_olson_witness Q
  let j : Q → G := fun y => Classical.choose (hp y)
  have hj (y : Q) : p (j y) = y := Classical.choose_spec (hp y)
  have hjin : Function.Injective j := by
    intro a b h
    have e := congrArg p h
    rwa [hj, hj] at e
  let A := s.image i
  let B := t.image j
  have hA : IsZeroSumFree A := by
    refine imageFree (s := s) (f := i) hi.injOn ?_
    intro u hu hne he
    rw [← map_sum i (fun x => x) u] at he
    exact hs u hu hne (hi (he.trans (map_zero i).symm))
  have hzero (x : G) (hx : x ∈ A) : p x = 0 := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hz a
  have hproj (x : G) (hx : x ∈ B) : p x ∈ t := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    rwa [hj]
  have hpin : Set.InjOn p ↑B := by
    intro x hx y hy he
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    rw [hj, hj] at he
    exact congrArg j he
  have hd : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x ha hb
    have he := hproj x hb
    rw [hzero x ha] at he
    exact zero_not_mem_free ht he
  have hfree : IsZeroSumFree (A ∪ B) := by
    intro u hu hne he
    by_cases h : u ⊆ A
    · exact hA u h hne he
    have hb : u \ A ⊆ B := by
      intro x hx
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (hu h₁)).resolve_left h₂
    have hn : (u \ A).Nonempty := by
      by_contra hn'
      apply h
      intro x hx
      by_contra hxa
      exact hn' ⟨x, mem_sdiff.mpr ⟨hx, hxa⟩⟩
    have hsub : (u \ A).image p ⊆ t := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact hproj x (hb hx)
    have hin : Set.InjOn p ↑(u \ A) := by
      intro x hx y hy hxy
      exact hpin (hb hx) (hb hy) hxy
    have hn' : ((u \ A).image p).Nonempty := by
      obtain ⟨x, hx⟩ := hn
      exact ⟨p x, mem_image.mpr ⟨x, hx, rfl⟩⟩
    apply ht _ hsub hn'
    rw [sum_image hin]
    have he' : (∑ x ∈ u, p x) = 0 := by
      rw [← map_sum p (fun x => x) u, he, map_zero]
    have hvan : (∑ x ∈ u ∩ A, p x) = 0 := by
      apply sum_eq_zero
      intro x hx
      exact hzero x (mem_inter.mp hx).2
    rw [← splitSum u A p, hvan, add_zero] at he'
    exact he'
  have hc := card_lt_olson hfree
  have ca : A.card = s.card := card_image_of_injOn hi.injOn
  have cb : B.card = t.card := card_image_of_injOn hjin.injOn
  rw [card_union_of_disjoint hd, ca, cb] at hc
  omega

end Extension
