import RkD5.Rearrangement

open scoped BigOperators Classical
open Finset

namespace RkD5

noncomputable section

/-- The three-sets containing a proposed two-coordinate extension. -/
def extensions {α : Type*} [DecidableEq α]
    (triples : Finset (Finset α)) (pair : Finset α) : Finset (Finset α) :=
  triples.filter (pair ⊆ ·)

/-- Among at most four triples, at most one pair belongs to three or more. -/
theorem heavy_pair_unique {α : Type*} [DecidableEq α]
    (triples : Finset (Finset α)) (hcard : triples.card ≤ 4)
    (htriple : ∀ t ∈ triples, t.card = 3)
    {p q : Finset α} (hp : p.card = 2) (hq : q.card = 2)
    (hpHeavy : 3 ≤ (extensions triples p).card)
    (hqHeavy : 3 ≤ (extensions triples q).card) : p = q := by
  by_contra hne
  let P := extensions triples p
  let Q := extensions triples q
  have htotal : (P ∪ Q).card ≤ 4 :=
    (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans hcard
  have hinter : (P ∩ Q).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    have identify (x : Finset α) (hx : x ∈ P ∩ Q) : p ∪ q = x := by
      have hxP := Finset.mem_filter.mp (Finset.mem_inter.mp hx).1
      have hxQ := Finset.mem_filter.mp (Finset.mem_inter.mp hx).2
      have hsub : p ∪ q ⊆ x := Finset.union_subset hxP.2 hxQ.2
      have hproper : p ⊂ p ∪ q := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
        intro he
        have hqp : q ⊆ p := he.symm ▸ Finset.subset_union_right
        exact hne (Finset.eq_of_subset_of_card_le hqp (by omega)).symm
      exact Finset.eq_of_subset_of_card_le hsub
        (by have h := Finset.card_lt_card hproper; have hx' := htriple x hxP.1; omega)
    exact (identify a ha).symm.trans (identify b hb)
  have hc := Finset.card_union_add_card_inter P Q
  change 3 ≤ P.card at hpHeavy
  change 3 ≤ Q.card at hqHeavy
  omega

/-- Hence all positive terms can be bounded by one term, independently of
the number of powerset members in the sum. -/
theorem sum_charge_unique {α : Type*} [DecidableEq α]
    (pairs triples : Finset (Finset α)) (hcard : triples.card ≤ 4)
    (hpair : ∀ p ∈ pairs, p.card = 2)
    (htriple : ∀ t ∈ triples, t.card = 3)
    (g : Finset α → ℚ) (cap : ℚ) (hcap : 0 ≤ cap)
    (hnonneg : ∀ p ∈ pairs, 0 ≤ g p)
    (hbound : ∀ p ∈ pairs, g p ≤ cap)
    (hgate : ∀ p ∈ pairs, 0 < g p → 3 ≤ (extensions triples p).card) :
    ∑ p ∈ pairs, g p ≤ cap := by
  by_cases hex : ∃ p ∈ pairs, 0 < g p
  · obtain ⟨p, hp, hpos⟩ := hex
    rw [Finset.sum_eq_single_of_mem p hp]
    · exact hbound p hp
    · intro q hq hne
      apply le_antisymm _ (hnonneg q hq)
      by_contra! hqpos
      exact hne (heavy_pair_unique triples hcard htriple (hpair q hq) (hpair p hp)
        (hgate q hq hqpos) (hgate p hp hpos))
  · have hzero : ∑ p ∈ pairs, g p = 0 := Finset.sum_eq_zero fun p hp =>
      le_antisymm (le_of_not_gt fun h => hex ⟨p, hp, h⟩) (hnonneg p hp)
    rwa [hzero]

/-- Positive charge on a five-step interval requires at least three
same-color first-layer points. The charge is at most two fifths. -/
def g5 (a b c d : ℚ) : ℚ := max 0 (a/5 + b/10 + c/10 + d/5 - 2)

theorem g5_bound {a b c d : ℚ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : d ≤ 4) :
    g5 a b c d ≤ 2/5 ∧ (a ≤ 2 → g5 a b c d = 0) := by
  unfold g5
  constructor
  · apply max_le <;> linarith
  · intro h
    exact max_eq_left (by linarith)

/-- Six-step excess after deleting the incoming charge on the outgoing side. -/
def g6 (a b x d e : ℚ) : ℚ :=
  max 0 ((a+e)/6 + (b+d)/15 + x/20 + (6-a)*(6-e)/45 - 2 +
    (2/15)*max 0 (x/4+b/6+a/4-2))

theorem g6_bound {a b x d e : ℚ} (ha : a ≤ 4) (hb : b ≤ 4) (hx : x ≤ 4)
    (hd : d ≤ 4) (he : e ≤ 4) (ha0 : 0 ≤ a) (he0 : 0 ≤ e) :
    g6 a b x d e ≤ 11/45 ∧ (a ≤ 2 → g6 a b x d e = 0) := by
  have hmono {A E : ℚ} (hA : a ≤ A) (hE : e ≤ E) :
      (a+e)/6 + (6-a)*(6-e)/45 ≤ (A+E)/6 + (6-A)*(6-E)/45 := by
    have hA0 := ha0.trans hA
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ 3/2+e by linarith),
      mul_nonneg (sub_nonneg.mpr hE) (show 0 ≤ 3/2+A by linarith)]
  unfold g6
  constructor
  · have hbase := hmono ha he
    have hg : max 0 (x/4+b/6+a/4-2) ≤ 2/3 := by apply max_le <;> linarith
    apply max_le <;> linarith
  · intro ha2
    have hbase := hmono ha2 he
    have hg : max 0 (x/4+b/6+a/4-2) ≤ 1/6 := by apply max_le <;> linarith
    apply max_eq_left
    linarith

/-- The one-sided contribution in the seven-step estimate. -/
def W (a x e : Fin 5) : ℚ :=
  45*(a.val : ℚ) + 22*(e.val : ℚ) +
    (9 + 18*(1 - if a.val = 4 then (1/3 : ℚ) else 0) *
      (1 - if e.val = 4 then (1/6 : ℚ) else 0))*(x.val : ℚ)

theorem W_bounds (a x e : Fin 5) :
    W a x e ≤ 344 ∧ (a.val ≤ 2 → W a x e ≤ 274) := by
  have hx : (x.val : ℚ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ x.isLt
  have ha : (a.val : ℚ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  have he : (e.val : ℚ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ e.isLt
  constructor
  · by_cases ha4 : a.val = 4
    · by_cases he4 : e.val = 4
      · simp [W, ha4, he4]
        linarith
      · have he3 : (e.val : ℚ) ≤ 3 := by exact_mod_cast (show e.val ≤ 3 by omega)
        simp [W, ha4, he4]
        linarith
    · have ha3 : (a.val : ℚ) ≤ 3 := by exact_mod_cast (show a.val ≤ 3 by omega)
      by_cases he4 : e.val = 4
      · simp [W, ha4, he4]
        linarith
      · have he3 : (e.val : ℚ) ≤ 3 := by exact_mod_cast (show e.val ≤ 3 by omega)
        simp [W, ha4, he4]
        linarith
  · intro ha2
    have ha2' : (a.val : ℚ) ≤ 2 := by exact_mod_cast ha2
    have ha4 : a.val ≠ 4 := by omega
    by_cases he4 : e.val = 4
    · simp [W, ha4, he4]
      linarith
    · have he3 : (e.val : ℚ) ≤ 3 := by exact_mod_cast (show e.val ≤ 3 by omega)
      simp [W, ha4, he4]
      linarith

def g7 (a b x y e f : Fin 5) : ℚ :=
  max 0 ((W a x e + W f y b)/315 - 2)

theorem g7_bound (a b x y e f : Fin 5) :
    g7 a b x y e f ≤ 58/315 ∧ (a.val ≤ 2 → g7 a b x y e f = 0) := by
  obtain ⟨hleft, hsmall⟩ := W_bounds a x e
  have hright := (W_bounds f y b).1
  unfold g7
  constructor
  · apply max_le <;> linarith
  · intro h
    exact max_eq_left (by linarith [hsmall h])

/-- A local layer score whose first coordinate is the extension count.
This connects the numeric gate to the uniqueness theorem. -/
theorem charge_sum_from_gate {α : Type*} [DecidableEq α]
    (pairs triples : Finset (Finset α)) (hcard : triples.card ≤ 4)
    (hpair : ∀ p ∈ pairs, p.card = 2)
    (htriple : ∀ t ∈ triples, t.card = 3)
    (score : Finset α → ℚ) (cap : ℚ) (hcap : 0 ≤ cap)
    (hscore : ∀ p ∈ pairs, 0 ≤ score p ∧ score p ≤ cap ∧
        ((extensions triples p).card ≤ 2 → score p = 0)) :
    ∑ p ∈ pairs, score p ≤ cap := by
  apply sum_charge_unique pairs triples hcard hpair htriple score cap hcap
  · exact fun p hp => (hscore p hp).1
  · exact fun p hp => (hscore p hp).2.1
  · intro p hp hpos
    by_contra h
    have := (hscore p hp).2.2 (by omega)
    linarith

/-- Gap five in the first move. -/
theorem gapFive_sum {α : Type*} [DecidableEq α]
    (pairs triples : Finset (Finset α)) (hcard : triples.card ≤ 4)
    (hpair : ∀ p ∈ pairs, p.card = 2)
    (htriple : ∀ t ∈ triples, t.card = 3)
    (b c d : Finset α → Fin 5) :
    ∑ p ∈ pairs, g5 (↑(extensions triples p).card) (b p).val (c p).val
        (d p).val ≤ 2/5 := by
  apply charge_sum_from_gate pairs triples hcard hpair htriple _ _ (by norm_num)
  intro p _
  have ha : (extensions triples p).card ≤ 4 :=
    (Finset.card_filter_le _ _).trans hcard
  have hs := g5_bound (a := ((extensions triples p).card : ℚ))
    (b := ((b p).val : ℚ)) (c := ((c p).val : ℚ)) (d := ((d p).val : ℚ))
    (by exact_mod_cast ha)
    (by exact_mod_cast Nat.le_of_lt_succ (b p).isLt)
    (by exact_mod_cast Nat.le_of_lt_succ (c p).isLt)
    (by exact_mod_cast Nat.le_of_lt_succ (d p).isLt)
  exact ⟨le_max_left _ _, hs.1, fun h => hs.2 (by exact_mod_cast h)⟩

/-- Gap six in the second move, with the four other layer sizes supplied
by the target two-coordinate extension. -/
theorem gapSix_sum {α : Type*} [DecidableEq α]
    (pairs triples : Finset (Finset α)) (hcard : triples.card ≤ 4)
    (hpair : ∀ p ∈ pairs, p.card = 2)
    (htriple : ∀ t ∈ triples, t.card = 3)
    (b x d e : Finset α → Fin 5) :
    ∑ p ∈ pairs, g6 (↑(extensions triples p).card) (b p).val (x p).val
        (d p).val (e p).val ≤ 11/45 := by
  apply charge_sum_from_gate pairs triples hcard hpair htriple _ _ (by norm_num)
  intro p _
  have ha : (extensions triples p).card ≤ 4 :=
    (Finset.card_filter_le _ _).trans hcard
  have hs := g6_bound (a := ((extensions triples p).card : ℚ))
    (b := ((b p).val : ℚ)) (x := ((x p).val : ℚ))
    (d := ((d p).val : ℚ)) (e := ((e p).val : ℚ))
    (by exact_mod_cast ha)
    (by exact_mod_cast Nat.le_of_lt_succ (b p).isLt)
    (by exact_mod_cast Nat.le_of_lt_succ (x p).isLt)
    (by exact_mod_cast Nat.le_of_lt_succ (d p).isLt)
    (by exact_mod_cast Nat.le_of_lt_succ (e p).isLt)
    (by positivity) (by positivity)
  exact ⟨le_max_left _ _, hs.1, fun h => hs.2 (by exact_mod_cast h)⟩

/-- The first-layer size, expressed in the range 0 through 4. -/
def firstLayer {α : Type*} [DecidableEq α] (triples : Finset (Finset α))
    (hcard : triples.card ≤ 4) (p : Finset α) : Fin 5 :=
  ⟨(extensions triples p).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hcard)⟩

/-- Gap seven in the second move. -/
theorem gapSeven_sum {α : Type*} [DecidableEq α]
    (pairs triples : Finset (Finset α)) (hcard : triples.card ≤ 4)
    (hpair : ∀ p ∈ pairs, p.card = 2)
    (htriple : ∀ t ∈ triples, t.card = 3)
    (b x y e f : Finset α → Fin 5) :
    ∑ p ∈ pairs, g7 (firstLayer triples hcard p) (b p) (x p) (y p) (e p) (f p) ≤ 58/315 := by
  apply charge_sum_from_gate pairs triples hcard hpair htriple _ _ (by norm_num)
  intro p _
  have hs := g7_bound (firstLayer triples hcard p) (b p) (x p) (y p) (e p) (f p)
  exact ⟨le_max_left _ _, hs.1, hs.2⟩

end

end RkD5
