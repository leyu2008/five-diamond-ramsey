import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace RkD5

noncomputable section
open scoped Classical

/-- Uniform average with rational weights on a finite sample space. -/
def average {α : Type*} [Fintype α] (f : α → ℚ) : ℚ :=
  (∑ x, f x) / Fintype.card α

theorem average_mono {α : Type*} [Fintype α] {f g : α → ℚ}
    (h : ∀ x, f x ≤ g x) : average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem average_const_mul {α : Type*} [Fintype α] (q : ℚ) (f : α → ℚ) :
    average (fun x => q * f x) = q * average f := by
  unfold average
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Conditional averaging along equal-sized fibers of a finite map. -/
theorem average_balanced {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → β) (m : ℕ)
    (hm0 : m ≠ 0) (hm : ∀ y, Fintype.card {x // p x = y} = m) (f : β → ℚ) :
    average (fun x => f (p x)) = average f := by
  classical
  have hc : Fintype.card α = Fintype.card β * m := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p), Fintype.card_sigma]
    simp [hm]
  have hs : (∑ x, f (p x)) = (m : ℚ) * ∑ y, f y := by
    calc
      _ = ∑ y : (Σ b : β, {x // p x = b}), f y.1 := by
        apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv p).symm
        intro x
        rfl
      _ = _ := by simp [Fintype.sum_sigma, hm, Finset.mul_sum]
  unfold average
  rw [hc, hs, Nat.cast_mul, mul_comm (↑(Fintype.card β) : ℚ)]
  exact mul_div_mul_left _ _ (by exact_mod_cast hm0)

/-- Permuting labels carries any subset to any other subset of the same size. -/
theorem perm_map_finset {α : Type*} [Fintype α] [DecidableEq α]
    (s t : Finset α) (h : s.card = t.card) :
    ∃ e : Equiv.Perm α, s.map e.toEmbedding = t := by
  let e : s ≃ t := Finset.equivOfCardEq h
  have h' : sᶜ.card = tᶜ.card := by simp [Finset.card_compl, h]
  let e' : (sᶜ : Finset α) ≃ (tᶜ : Finset α) := Finset.equivOfCardEq h'
  let f := Equiv.subtypeCongr e
    (calc
      {x // x ∉ s} ≃ (sᶜ : Finset α) := Equiv.subtypeEquivRight (by simp)
      _ ≃ (tᶜ : Finset α) := e'
      _ ≃ {x // x ∉ t} := Equiv.subtypeEquivRight (by simp))
  have f_apply (y : α) (hy : y ∈ s) : f y = ↑(e ⟨y, hy⟩) := by
    simp [f, Equiv.subtypeCongr, hy]
  use f
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change f y ∈ t
    rw [f_apply y hy]
    exact (e ⟨y, hy⟩).property
  · intro hx
    refine Finset.mem_map.mpr ⟨↑(e.symm ⟨x, hx⟩), (e.symm ⟨x, hx⟩).property, ?_⟩
    change f ↑(e.symm ⟨x, hx⟩) = x
    rw [f_apply _ (e.symm ⟨x, hx⟩).property]
    simp

/-- Images of a fixed subset under a uniformly shuffled order. -/
def imageSubset {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (e : Equiv.Perm α) : {t : Finset α // t ∈ (Finset.univ : Finset α).powersetCard s.card} :=
  ⟨s.map e.toEmbedding, by simp [Finset.mem_powersetCard]⟩

theorem imageSubset_card_fiber {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (u v : {t : Finset α // t ∈ (Finset.univ : Finset α).powersetCard s.card}) :
    Fintype.card {e // imageSubset s e = u} = Fintype.card {e // imageSubset s e = v} := by
  have hu := (Finset.mem_powersetCard.mp u.property).2
  have hv := (Finset.mem_powersetCard.mp v.property).2
  obtain ⟨f, hf⟩ := perm_map_finset u.val v.val (hu.trans hv.symm)
  let e : Equiv.Perm α ≃ Equiv.Perm α :=
    { toFun := fun g => g.trans f, invFun := fun g => g.trans f.symm
      left_inv := fun g => by ext x; simp
      right_inv := fun g => by ext x; simp }
  apply Fintype.card_congr (Equiv.subtypeEquiv e ?_)
  intro g
  have hmap : (imageSubset s (e g)).val = (imageSubset s g).val.map f.toEmbedding := by
    simp [imageSubset, e, Finset.map_map]
  constructor
  · intro h
    apply Subtype.ext
    rw [hmap, congrArg Subtype.val h, hf]
  · intro h
    apply Subtype.ext
    apply Finset.map_injective f.toEmbedding
    rw [← hmap, congrArg Subtype.val h, hf]

/-- The unordered coordinates in a set of positions have the uniform subset law. -/
theorem average_imageSubset {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (f : {t : Finset α // t ∈ (Finset.univ : Finset α).powersetCard s.card} → ℚ) :
    average (fun e => f (imageSubset s e)) = average f := by
  let t := imageSubset s (Equiv.refl α)
  apply average_balanced (imageSubset s) (Fintype.card {e // imageSubset s e = t})
  · exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl α, rfl⟩⟩)
  · intro u
    exact imageSubset_card_fiber s u t


/-- The factor two in the first averaging. A long donor must hit one of at
most four donor-colored middle pairs. For a fixed eligible recipient pair
the conditional probability of selecting it is at most one half. -/
theorem fourStep_donation
    (s : Finset (Fin 4)) (hs : s.card = 2)
    (donor : Finset {t : Finset (Fin 4) //
      t ∈ (Finset.univ : Finset (Fin 4)).powersetCard s.card})
    (hd : donor.card ≤ 4) (eligible : Prop) (q : Equiv.Perm (Fin 4) → ℚ)
    (hq : ∀ e, q e ≤ if eligible ∧ imageSubset s e ∈ donor then 1/2 else 0) :
    average q ≤ if eligible then 2 / 6 else 0 := by
  classical
  refine (average_mono hq).trans ?_
  rw [average_imageSubset s (fun t => if eligible ∧ t ∈ donor then 1/2 else 0)]
  have hc : Fintype.card {t : Finset (Fin 4) //
      t ∈ (Finset.univ : Finset (Fin 4)).powersetCard s.card} = 6 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hs]
    decide
  by_cases he : eligible
  · simp only [average, he, true_and, if_true, hc, Nat.cast_ofNat]
    have hsum : (∑ t, if t ∈ donor then (1/2 : ℚ) else 0) = donor.card * (1/2 : ℚ) := by
      rw [← Finset.sum_filter]
      rw [Finset.filter_univ_mem]
      simp
    rw [hsum]
    have hd' : (donor.card : ℚ) ≤ 4 := by exact_mod_cast hd
    linarith
  · simp [average, he]

/-- With prefix and suffix fixed, the rank-two extension averages over exactly
the binomial number of possible two-sets. This is the right-hand kernel of
the manuscript's rearrangement lemma. -/
theorem middle_rearrangement {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (hs : s.card = 2)
    (g : {t : Finset α // t ∈ (Finset.univ : Finset α).powersetCard s.card} → ℚ) :
    average (fun e => 2 * g (imageSubset s e)) =
      (2 / ((Fintype.card α).choose 2 : ℚ)) * ∑ t, g t := by
  rw [average_const_mul, average_imageSubset]
  unfold average
  have hc : Fintype.card {t : Finset α //
      t ∈ (Finset.univ : Finset α).powersetCard s.card} = (Fintype.card α).choose 2 :=
    (Fintype.card_coe _).trans (by simp [Finset.card_powersetCard, hs])
  rw [hc]
  ring

/-- Replacing the donation by twice the uniform middle-pair charge, with
any nonnegative score that depends on that pair and the fixed exterior. -/
theorem fourStep_weightedDonation
    (s : Finset (Fin 4)) (hs : s.card = 2)
    (donor : Finset {t : Finset (Fin 4) //
      t ∈ (Finset.univ : Finset (Fin 4)).powersetCard s.card})
    (hd : donor.card ≤ 4)
    (recipient : {t : Finset (Fin 4) //
      t ∈ (Finset.univ : Finset (Fin 4)).powersetCard s.card} → Prop)
    (q : Equiv.Perm (Fin 4) → {t : Finset (Fin 4) //
      t ∈ (Finset.univ : Finset (Fin 4)).powersetCard s.card} → ℚ)
    (g : {t : Finset (Fin 4) //
      t ∈ (Finset.univ : Finset (Fin 4)).powersetCard s.card} → ℚ)
    (hg : ∀ t, 0 ≤ g t)
    (hq : ∀ e t, q e t ≤ if recipient t ∧ imageSubset s e ∈ donor then 1/2 else 0) :
    (∑ t, average (fun e => q e t) * g t) ≤
      average (fun e => 2 * if recipient (imageSubset s e) then g (imageSubset s e) else 0) := by
  classical
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    mul_le_mul_of_nonneg_right (fourStep_donation s hs donor hd (recipient t)
      (fun e => q e t) (fun e => hq e t)) (hg t))
  refine h.trans ?_
  apply le_of_eq
  rw [middle_rearrangement s hs (fun t => if recipient t then g t else 0)]
  simp only [Fintype.card_fin]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have h42 : Nat.choose 4 2 = 6 := by decide
  by_cases ht : recipient t <;> simp [ht, h42]

theorem average_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℚ) : average (fun x => f (e x)) = average f := by
  unfold average
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem average_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    average f = average (fun a => average (fun b => f (a, b))) := by
  unfold average
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [div_eq_mul_inv, mul_inv_rev, Finset.sum_mul, mul_assoc]

/-- Reordering a fixed block is measure-preserving, even when averaging
over several reorderings. Each reordering acts by an actual bijection. -/
theorem average_shuffle {Ω K : Type*} [Fintype Ω] [Fintype K] [Nonempty K]
    (shuffle : K → Equiv.Perm Ω) (score : Ω → ℚ) :
    average (fun (z : K × Ω) => score (shuffle z.1 z.2)) = average score := by
  rw [average_prod]
  have h : (fun k => average (fun x => score (shuffle k x))) = fun (_ : K) => average score := by
    funext k
    exact average_equiv (shuffle k) score
  rw [h]
  unfold average
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by
    exact_mod_cast Nat.ne_of_gt (Fintype.card_pos (α := K)))

/-- Extend a permutation of a block of positions by the identity. -/
def blockShuffle {α : Type*} [DecidableEq α] (block : Finset α)
    (e : Equiv.Perm block) : Equiv.Perm α :=
  Equiv.Perm.subtypeCongr e (Equiv.refl {x // x ∉ block})

theorem blockShuffle_fixed {α : Type*} [DecidableEq α] (block : Finset α)
    (e : Equiv.Perm block) (x : α) (hx : x ∉ block) : blockShuffle block e x = x := by
  exact Equiv.Perm.subtypeCongr.right_apply _ _ hx

theorem blockShuffle_mem {α : Type*} [DecidableEq α] (block : Finset α)
    (e : Equiv.Perm block) (x : α) (hx : x ∈ block) : blockShuffle block e x ∈ block := by
  rw [blockShuffle, Equiv.Perm.subtypeCongr.left_apply _ _ hx]
  exact (e ⟨x, hx⟩).property

theorem blockShuffle_boundary {α : Type*} [DecidableEq α] (block positions : Finset α)
    (e : Equiv.Perm block) (h : block ⊆ positions ∨ Disjoint block positions) :
    positions.map (blockShuffle block e).toEmbedding = positions := by
  have incl (q : Equiv.Perm block) : positions.map (blockShuffle block q).toEmbedding ⊆ positions := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change blockShuffle block q y ∈ positions
    by_cases hb : y ∈ block
    · rcases h with hs | hd
      · exact hs (blockShuffle_mem block q y hb)
      · exact False.elim (Finset.disjoint_left.mp hd hb hy)
    · simpa only [blockShuffle_fixed block q y hb] using hy
  refine Finset.Subset.antisymm (incl e) ?_
  apply (Finset.map_subset_map (f := (blockShuffle block e.symm).toEmbedding)).mp
  have hc : (blockShuffle block e).toEmbedding.trans (blockShuffle block e.symm).toEmbedding =
      Function.Embedding.refl α := by
    change ((blockShuffle block e).trans (blockShuffle block e.symm)).toEmbedding = _
    simp [blockShuffle, Equiv.Perm.subtypeCongr.trans]
  simpa [Finset.map_map, hc] using incl e.symm

/-- A maximal-chain vertex from a permutation of its ordered coordinates. -/
def chainVertex {α : Type*} [DecidableEq α] (order : Equiv.Perm α)
    (positions : Finset α) : Finset α := positions.map order.toEmbedding

/-- A positions outside the interior of a contiguous shuffled block has exactly
the same vertex. Thus predicates on such vertices are exterior information. -/
theorem chainVertex_block_fixed {α : Type*} [DecidableEq α]
    (order : Equiv.Perm α) (block positions : Finset α) (e : Equiv.Perm block)
    (h : block ⊆ positions ∨ Disjoint block positions) :
    chainVertex ((blockShuffle block e).trans order) positions = chainVertex order positions := by
  unfold chainVertex
  change positions.map ((blockShuffle block e).toEmbedding.trans order.toEmbedding) = _
  rw [← Finset.map_map, blockShuffle_boundary block positions e h]

/-- The two conditional partitions of one finite sample space. The midpoint
score after replacing the donation is the same function under both
parameterizations. The hypothesis 'hmidpoint' is precisely this identity,
with the earliest-left requirement already relaxed in the first block. -/
theorem rearrangement {E F α : Type*} [Fintype E] [Fintype F] [Fintype α] [DecidableEq α]
    (left : Finset (Fin 4))
    (middle : Finset α) (hmiddle : middle.card = 2)
    (e : E × Equiv.Perm (Fin 4) ≃ F × Equiv.Perm α)
    (raw : E × Equiv.Perm (Fin 4) → ℚ)
    (leftScore : E → {t : Finset (Fin 4) //
      t ∈ (Finset.univ : Finset (Fin 4)).powersetCard left.card} → ℚ)
    (middleScore : F → {t : Finset α //
      t ∈ (Finset.univ : Finset α).powersetCard middle.card} → ℚ)
    (hleftAvg : ∀ x, average (fun σ => raw (x, σ)) ≤
      average (fun σ => 2 * leftScore x (imageSubset left σ)))
    (hmidpoint : ∀ x : E × Equiv.Perm (Fin 4),
      leftScore x.1 (imageSubset left x.2) =
        middleScore (e x).1 (imageSubset middle (e x).2)) :
    average raw ≤ average (fun y =>
      (2 / ((Fintype.card α).choose 2 : ℚ)) * ∑ t, middleScore y t) := by
  calc
    average raw ≤ average (fun x : E × Equiv.Perm (Fin 4) =>
        2 * leftScore x.1 (imageSubset left x.2)) := by
      rw [average_prod raw, average_prod]
      exact average_mono hleftAvg
    _ = average (fun y : F × Equiv.Perm α =>
        2 * middleScore y.1 (imageSubset middle y.2)) := by
      calc
        _ = average (fun x : E × Equiv.Perm (Fin 4) =>
            2 * middleScore (e x).1 (imageSubset middle (e x).2)) := by
          congr 1
          funext x
          rw [hmidpoint x]
        _ = _ := average_equiv e (fun y : F × Equiv.Perm α =>
          2 * middleScore y.1 (imageSubset middle y.2))
    _ = _ := by
      rw [average_prod]
      congr 1
      funext y
      exact middle_rearrangement middle hmiddle (middleScore y)

/-- The transfer inequality from pointwise donor constraints and the common
midpoint score. Additional restrictions on the original long segment can
be absorbed into 'probability' by setting it to zero. -/
theorem rearrangement_from_donations
    {E F α : Type*} [Fintype E] [Fintype F] [Fintype α] [DecidableEq α]
    (left : Finset (Fin 4)) (hleft : left.card = 2)
    (middle : Finset α) (hmiddle : middle.card = 2)
    (e : E × Equiv.Perm (Fin 4) ≃ F × Equiv.Perm α)
    (donor : E → Finset {t : Finset (Fin 4) //
      t ∈ (Finset.univ : Finset (Fin 4)).powersetCard left.card})
    (recipient : E → {t : Finset (Fin 4) //
      t ∈ (Finset.univ : Finset (Fin 4)).powersetCard left.card} → Prop)
    (probability : E → Equiv.Perm (Fin 4) → {t : Finset (Fin 4) //
      t ∈ (Finset.univ : Finset (Fin 4)).powersetCard left.card} → ℚ)
    (g : E → {t : Finset (Fin 4) //
      t ∈ (Finset.univ : Finset (Fin 4)).powersetCard left.card} → ℚ)
    (target : F → {t : Finset α //
      t ∈ (Finset.univ : Finset α).powersetCard middle.card} → ℚ)
    (hd : ∀ x, (donor x).card ≤ 4)
    (hg : ∀ x t, 0 ≤ g x t)
    (hq : ∀ x σ t,
      probability x σ t ≤ if recipient x t ∧ imageSubset left σ ∈ donor x then 1/2 else 0)
    (hmatch : ∀ z : E × Equiv.Perm (Fin 4),
      (if recipient z.1 (imageSubset left z.2) then g z.1 (imageSubset left z.2) else 0) =
        target (e z).1 (imageSubset middle (e z).2)) :
    average (fun z : E × Equiv.Perm (Fin 4) => ∑ t, probability z.1 z.2 t * g z.1 t) ≤
      average (fun y => (2 / ((Fintype.card α).choose 2 : ℚ)) * ∑ t, target y t) := by
  refine rearrangement left middle hmiddle e _ (fun x t => if recipient x t then g x t else 0)
    target ?_ hmatch
  intro x
  have hx := fourStep_weightedDonation left hleft (donor x) (hd x)
    (recipient x) (probability x) (g x) (hg x) (hq x)
  convert hx using 1
  unfold average
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_mul]
  ring

/-- Moving the end to the midpoint shifts the gap by at least two.
Equality requires the new first candidate to be a singleton. -/
theorem newGap {a b j p : ℕ} (hp : p + j + 2 = b) (ha : a ≤ p)
    (isSingleton : Prop) (hend : a = p → isSingleton) :
    j + 2 ≤ b - a ∧ (b - a = j + 2 → isSingleton) := by
  constructor
  · omega
  · intro h
    apply hend
    omega

/-- In a fixed sample a singleton colored midpoint is a candidate. Taking
the minimum of all candidate endings gives the claimed target gap. -/
theorem newGap_earliest (candidateEnds shortEnds : Finset ℕ)
    (hshort : shortEnds ⊆ candidateEnds)
    {b j p : ℕ} (hp : p + j + 2 = b) (hmid : p ∈ shortEnds) :
    let a := candidateEnds.min' ⟨p, hshort hmid⟩
    j + 2 ≤ b - a ∧ (b - a = j + 2 → a ∈ shortEnds) := by
  dsimp only
  apply newGap hp (Finset.min'_le _ _ (hshort hmid))
  intro h
  rw [h]
  exact hmid

/-- The same calculation for the latest starting candidate on the right. -/
theorem newGap_latest (candidateStarts shortStarts : Finset ℕ)
    (hshort : shortStarts ⊆ candidateStarts)
    {a j p : ℕ} (hp : a + j + 2 = p) (hmid : p ∈ shortStarts) :
    let b := candidateStarts.max' ⟨p, hshort hmid⟩
    j + 2 ≤ b - a ∧ (b - a = j + 2 → b ∈ shortStarts) := by
  dsimp only
  have hle := Finset.le_max' candidateStarts p (hshort hmid)
  refine ⟨by omega, ?_⟩
  intro h
  have hb : candidateStarts.max' ⟨p, hshort hmid⟩ = p := by omega
  rwa [hb]

/-- One fixed opposite end and one fixed source gap identify the midpoint
uniquely. Hence this reindexing introduces no multiplicity in one direction. -/
theorem source_midpoint_unique {b j p q : ℕ}
    (hp : p + j + 2 = b) (hq : q + j + 2 = b) : p = q := by omega

/-- Weighted sums of conditional scores. -/
def total {ι : Type*} [Fintype ι] (weight score : ι → ℚ) : ℚ :=
  ∑ i, weight i * score i

theorem total_mono {ι : Type*} [Fintype ι] (w : ι → ℚ)
    (hw : ∀ i, 0 ≤ w i) {f g : ι → ℚ} (h : ∀ i, f i ≤ g i) :
    total w f ≤ total w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem total_add {ι : Type*} [Fintype ι] (w f g : ι → ℚ) :
    total w (fun i => f i + g i) = total w f + total w g := by
  simp [total, mul_add, Finset.sum_add_distrib]

/-- Replace a score by a retained score and a new charge. -/
theorem transfer {ι : Type*} [Fintype ι] (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (before retained sent received : ι → ℚ)
    (hlocal : ∀ i, before i ≤ retained i + sent i)
    (hmoved : total w sent ≤ total w received) :
    total w before ≤ total w (fun i => retained i + received i) := by
  have h := total_mono w hw hlocal
  rw [total_add] at h ⊢
  linarith

/-- Application 1 moves out of gaps 4 and 5. Application 2 starts with the
score *including* the first incoming charge, and moves out of gaps 6 and 7.
In particular no independence of the two moves is used. -/
theorem twoApplications {ι : Type*} [Fintype ι]
    (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) (gap : ι → ℕ)
    (base keptFirst sentFirst incomingFirst keptSecond sentSecond incomingSecond final : ι → ℚ)
    (hFirst : ∀ i, if gap i = 4 ∨ gap i = 5 then
          base i ≤ keptFirst i + sentFirst i
        else base i ≤ keptFirst i ∧ sentFirst i = 0)
    (hSecond : ∀ i, if gap i = 6 ∨ gap i = 7 then
          keptFirst i + incomingFirst i ≤ keptSecond i + sentSecond i
        else keptFirst i + incomingFirst i ≤ keptSecond i ∧ sentSecond i = 0)
    (hMoveFirst : total w sentFirst ≤ total w incomingFirst)
    (hMoveSecond : total w sentSecond ≤ total w incomingSecond)
    (hFinal : ∀ i, keptSecond i + incomingSecond i ≤ final i) :
    total w base ≤ total w final := by
  classical
  have h₁ := transfer w hw base keptFirst sentFirst incomingFirst (fun i => by
    have h := hFirst i
    split at h
    · exact h
    · simpa [h.2] using h.1) hMoveFirst
  have h₂ := transfer w hw (fun i => keptFirst i + incomingFirst i)
    keptSecond sentSecond incomingSecond (fun i => by
      have h := hSecond i
      split at h
      · exact h
      · simpa [h.2] using h.1) hMoveSecond
  exact h₁.trans (h₂.trans (total_mono w hw hFinal))

/-- Concrete minimum target gaps, for both directions of both applications. -/
theorem application_gaps {a b j p : ℕ} (hp : p + j + 2 = b) (ha : a ≤ p) :
    (j = 4 → 6 ≤ b - a) ∧ (j = 5 → 7 ≤ b - a) ∧
    (j = 6 → 8 ≤ b - a) ∧ (j = 7 → 9 ≤ b - a) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Per-direction charge bounds used after the local layer estimates. -/
def C4 : ℚ := (2/15) * (2/3)
def C5 : ℚ := (2/21) * (2/5)
def C6 : ℚ := (2/28) * (11/45)
def C7 : ℚ := (2/36) * (58/315)

/-- Converts the geometric estimate on the sum over two-coordinate
extensions to the corresponding charge for any of the four source gaps. -/
theorem charge_bounds (j : ℕ) (scoreSum : ℚ) :
    (j = 4 → scoreSum ≤ 2/3 → 2 / (Nat.choose (j+2) 2 : ℚ) * scoreSum ≤ C4) ∧
    (j = 5 → scoreSum ≤ 2/5 → 2 / (Nat.choose (j+2) 2 : ℚ) * scoreSum ≤ C5) ∧
    (j = 6 → scoreSum ≤ 11/45 → 2 / (Nat.choose (j+2) 2 : ℚ) * scoreSum ≤ C6) ∧
    (j = 7 → scoreSum ≤ 58/315 → 2 / (Nat.choose (j+2) 2 : ℚ) * scoreSum ≤ C7) := by
  have h6 : Nat.choose 6 2 = 15 := by decide
  have h7 : Nat.choose 7 2 = 21 := by decide
  have h8 : Nat.choose 8 2 = 28 := by decide
  have h9 : Nat.choose 9 2 = 36 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl h
    simp [C4, h6]
    linarith
  · rintro rfl h
    simp [C5, h7]
    linarith
  · rintro rfl h
    simp [C6, h8]
    linarith
  · rintro rfl h
    simp [C7, h9]
    linarith

theorem pay_gap_eight :
    (1 : ℚ) + 8/28 + 24/56 + 12/70 + 2 * (4/28*C4 + 4/8*C5 + C6) =
      125/63 ∧ (125/63 : ℚ) < 2 := by norm_num [C4, C5, C6]

theorem pay_gap_nine :
    (8/9 : ℚ) + 8/36 + 48/84 + 2 * (C4+C5+C6+C7) =
      5647/2835 ∧ (5647/2835 : ℚ) < 2 := by norm_num [C4, C5, C6, C7]

end

end RkD5
