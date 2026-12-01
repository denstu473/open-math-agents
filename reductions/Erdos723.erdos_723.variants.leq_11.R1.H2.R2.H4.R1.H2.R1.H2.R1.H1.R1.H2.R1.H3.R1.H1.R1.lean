import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1
of Excludes 10 12 (weight-19 layouts 10 and 11):
- Layout 10 (H1): pins the 3 uniquely forced p=10 triples, uses the full order-24 automorphism
  group to collapse all 12 p=2 matchings into 1 canonical orbit, and breaks the remaining
  order-2 stabilizer on the (9, 18) triple.
- Layout 11 (H2..H4): pins the 3 uniquely forced p=10 triples, splits on the exterior (1,5)-(2,4)
  Join center in {3, 13, 18}, and uses the full order-8 automorphism group to collapse all
  16 p=2 matchings into 2 canonical orbits (Orbit11A ∨ Orbit11B).
-/
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D10 (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4],
     [0, 5], [3, 4, 5], [1], [2], [3], [4], [5], [5], [5], []] :
    List (List (Fin 6)))[p.val]!).toFinset

private def D11 (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [0, 5],
     [2, 5], [3, 4, 5], [1], [2], [3], [4], [4], [5], [5], []] :
    List (List (Fin 6)))[p.val]!).toFinset

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

private def Valid (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
  (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)

private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))
private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))

private def Join (M : Model) (x y : Fin 92) (p : Fin 19) : Prop :=
  ∃ c : Fin 68, L M c (.inr x) = true ∧ L M c (.inr y) = true ∧ L M c (.inl p) = true

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma mem_B {M : Model} {p : Points} {b : Fin 37} :
    b ∈ B M p ↔ T M b p = true := by simp [B]

private lemma triple_symm23 {M : Model} {p q r : Fin 19} (h : Triple M p q r) :
    Triple M p r q := by
  rcases h with ⟨b, hp, hq, hr⟩
  exact ⟨b, hp, hr, hq⟩

private lemma triple_symm12 {M : Model} {p q r : Fin 19} (h : Triple M p q r) :
    Triple M q p r := by
  rcases h with ⟨b, hp, hq, hr⟩
  exact ⟨b, hq, hp, hr⟩

private lemma triple_unique {M : Model} (valid : Valid M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h1 : Triple M p q r) (h2 : Triple M p q s) : r = s := by
  obtain ⟨b1, h1p, h1q, h1r⟩ := h1
  obtain ⟨b2, h2p, h2q, h2s⟩ := h2
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have hb : b1 = b2 :=
    Sum.inl.inj (Sum.inr.inj ((only (.inr (.inl b1)) ⟨h1p, h1q⟩).trans
      (only (.inr (.inl b2)) ⟨h2p, h2q⟩).symm))
  subst hb
  by_contra rs
  let S := univ.filter fun t : Fin 19 => T M b1 (.inl t) = true
  have hsub : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have hcard : ({p, q, r, s} : Finset (Fin 19)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [rs]
    · simp [rq.symm, sq.symm]
    · simp [pq, rp.symm, sp.symm]
  have hle := card_le_card hsub
  have hS : S.card = 3 := valid.2.2.2.2.2.1 b1
  omega

private lemma triangle {D : Fin 19 → Finset (Fin 6)} (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.1 b
    have sub : ∃ s ∈ S, s ≠ p ∧ s ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨s, hs, sp, sq⟩ := sub
    have sh := (mem_filter.mp hs).2
    have sep (t : Fin 19) (ne : s ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D s) (D t) := by
      apply disjoint_left.mpr
      intro d hds hdt
      obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp (fixed s ▸ hds), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private lemma conflict {D : Fin 19 → Finset (Fin 6)} (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) {o a b c : Fin 19}
    (h1 : Triple M o a c) (h2 : Triple M o b c)
    (co : c ≠ o) (ab : a ≠ b) (overlap : ¬ Disjoint (D a) (D b)) : False := by
  obtain ⟨u, uo, ua, uc⟩ := h1
  obtain ⟨v, vo, vb, vc⟩ := h2
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl o) (.inl c) (fun h => co (Sum.inl.inj h).symm)
  have eq : u = v :=
    Sum.inl.inj (Sum.inr.inj ((only (.inr (.inl u)) ⟨uo, uc⟩).trans
      (only (.inr (.inl v)) ⟨vo, vc⟩).symm))
  subst v
  apply overlap
  apply disjoint_left.mpr
  intro d da db
  obtain ⟨_, _, unique⟩ := valid.2.2.2.1 (.inl a) (.inl b) (fun eq => ab (Sum.inl.inj eq))
  have eq := (unique (.inl d) ⟨mem_A.mp (fixed a ▸ da), mem_A.mp (fixed b ▸ db)⟩).trans
    (unique (.inr (.inl u)) ⟨ua, vb⟩).symm
  cases eq

private lemma card_filter_relabel {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x => P (e x)).card = (Finset.univ.filter P).card := by
  have mapped := Finset.filter_map (s := Finset.univ) (p := P) (f := e.toEmbedding)
  rw [Finset.map_univ_equiv] at mapped
  rw [mapped, Finset.card_map]
  rfl

private lemma unique_relabel {X Y : Type} (e : X ≃ Y) (P : Y → Prop)
    (h : ∃! y, P y) : ∃! x, P (e x) := by
  obtain ⟨y, yes, only⟩ := h
  refine ⟨e.symm y, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using yes
  · intro x hx
    apply e.injective
    simpa only [Equiv.apply_symm_apply] using only (e x) hx

private def reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19)) (M : Model) : Model :=
  fun l p => M ((Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))) l)
    ((Equiv.sumCongr t (Equiv.refl (Fin 92))) p)

private lemma valid_reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (v : Valid M) : Valid (reindex e t M) := by
  rcases v with ⟨rowSizes, colSizes, rowPairs, colPairs, aSizes, bSizes, cSizes, inside, outside⟩
  let r := Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))
  let c := Equiv.sumCongr t (Equiv.refl (Fin 92))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_filter_relabel c (fun p => M (r l) p = true)).trans (rowSizes (r l))
  · intro p
    exact (card_filter_relabel r (fun l => M l (c p) = true)).trans (colSizes (c p))
  · intro l m ne
    exact unique_relabel c _ (rowPairs (r l) (r m) (fun eq => ne (r.injective eq)))
  · intro p q ne
    exact unique_relabel r _ (colPairs (c p) (c q) (fun eq => ne (c.injective eq)))
  · intro a
    exact (card_filter_relabel t (fun p => M (.inl (e a)) (.inl p) = true)).trans (aSizes (e a))
  · intro b
    exact (card_filter_relabel t (fun p => M (.inr (.inl b)) (.inl p) = true)).trans (bSizes b)
  · intro d
    exact (card_filter_relabel t (fun p => M (.inr (.inr d)) (.inl p) = true)).trans (cSizes d)
  · intro p
    change _ + 2 * (Finset.univ.filter fun a : Fin 6 => M (.inl (e a)) (.inl (t p)) = true).card = 9
    rw [card_filter_relabel e (fun a => M (.inl a) (.inl (t p)) = true)]
    exact inside (t p)
  · intro p
    change _ + 2 * (Finset.univ.filter fun a : Fin 6 => M (.inl (e a)) (.inr p) = true).card = 4
    rw [card_filter_relabel e (fun a => M (.inl a) (.inr p) = true)]
    exact outside p

private lemma fixed_reindex {D : Fin 19 → Finset (Fin 6)}
    (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (fixed : ∀ p, A M (.inl p) = D p)
    (automorphism : ∀ p a, a ∈ D p ↔ e a ∈ D (t p)) :
    ∀ p, A (reindex e t M) (.inl p) = D p := by
  intro p
  ext a
  rw [mem_A]
  change M (.inl (e a)) (.inl (t p)) = true ↔ a ∈ D p
  rw [← mem_A, fixed]
  exact (automorphism p a).symm

private lemma triple_reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) {p q r : Fin 19} (h : Triple M (t p) (t q) (t r)) :
    Triple (reindex e t M) p q r := h

private def Forced10 (M : Model) : Prop :=
  Triple M 10 0 12 ∧ Triple M 10 1 11 ∧ Triple M 10 2 18

private lemma forced10_of_layout {D : Fin 19 → Finset (Fin 6)} (M : Model) (v : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p)
    (h10_2 : Disjoint (D 10) (D 2))
    (h10_0 : Disjoint (D 10) (D 0))
    (h10_1 : Disjoint (D 10) (D 1))
    (c2 : ∀ r : Fin 19, r ≠ 10 → r ≠ 2 → Disjoint (D r) (D 10) → Disjoint (D r) (D 2) → r = 18)
    (c0 : ∀ r : Fin 19, r ≠ 10 → r ≠ 0 → Disjoint (D r) (D 10) → Disjoint (D r) (D 0) →
      r = 12 ∨ r = 18)
    (c1 : ∀ r : Fin 19, r ≠ 10 → r ≠ 1 → Disjoint (D r) (D 10) → Disjoint (D r) (D 1) →
      r = 11 ∨ r = 18)
    (o02 : ¬ Disjoint (D 0) (D 2))
    (o12 : ¬ Disjoint (D 1) (D 2)) : Forced10 M := by
  obtain ⟨r2, r2_10, r2_2, s2_10, s2_2, t2⟩ := triangle M v fixed 10 2 (by decide) h10_2
  have eq2 : r2 = 18 := c2 r2 r2_10 r2_2 s2_10 s2_2
  subst eq2
  obtain ⟨r0, r0_10, r0_0, s0_10, s0_0, t0⟩ := triangle M v fixed 10 0 (by decide) h10_0
  have eq0 : r0 = 12 := by
    rcases c0 r0 r0_10 r0_0 s0_10 s0_0 with rfl | rfl
    · rfl
    · exact (conflict M v fixed t0 t2 (by decide) (by decide) o02).elim
  subst eq0
  obtain ⟨r1, r1_10, r1_1, s1_10, s1_1, t1⟩ := triangle M v fixed 10 1 (by decide) h10_1
  have eq1 : r1 = 11 := by
    rcases c1 r1 r1_10 r1_1 s1_10 s1_1 with rfl | rfl
    · rfl
    · exact (conflict M v fixed t1 t2 (by decide) (by decide) o12).elim
  subst eq1
  exact ⟨t0, t1, t2⟩

-- ============================================================
-- Layout 10: full order-24 symmetry breaking
-- ============================================================

private def Base10 (M : Model) : Prop :=
  Valid M ∧ ∀ p, A M (.inl p) = D10 p

private def Canon10 (M : Model) : Prop :=
  Triple M 2 3 15 ∧ Triple M 2 6 16 ∧ Triple M 2 9 13 ∧ Triple M 2 14 17

private def TieBreak10 (M : Model) : Prop :=
  Triple M 9 18 4 ∨ Triple M 9 18 7 ∨ Triple M 9 18 11 ∨ Triple M 9 18 14

private def e10_34 : Equiv.Perm (Fin 6) := Equiv.swap 3 4
private def t10_34 : Equiv.Perm (Fin 19) :=
  Equiv.swap 3 6 * Equiv.swap 4 7 * Equiv.swap 5 8 * Equiv.swap 13 14

private def e10_12 : Equiv.Perm (Fin 6) := Equiv.swap 1 2
private def t10_12 : Equiv.Perm (Fin 19) :=
  Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 11 12

private lemma auto10_34 : ∀ p a, a ∈ D10 p ↔ e10_34 a ∈ D10 (t10_34 p) := by decide
private lemma auto10_12 : ∀ p a, a ∈ D10 p ↔ e10_12 a ∈ D10 (t10_12 p) := by decide
private lemma auto10_1516 :
    ∀ p a, a ∈ D10 p ↔ (Equiv.refl (Fin 6)) a ∈ D10 ((Equiv.swap 15 16) p) := by decide
private lemma auto10_1517 :
    ∀ p a, a ∈ D10 p ↔ (Equiv.refl (Fin 6)) a ∈ D10 ((Equiv.swap 15 17) p) := by decide
private lemma auto10_1617 :
    ∀ p a, a ∈ D10 p ↔ (Equiv.refl (Fin 6)) a ∈ D10 ((Equiv.swap 16 17) p) := by decide

private lemma layout10_reduce
    (h1 : ∀ M : Model, Base10 M → Forced10 M → Canon10 M → TieBreak10 M → False)
    (M : Model) (base : Base10 M) : False := by
  -- Step 1: Normalize Triple M 2 9 13 via g34 if needed
  have step1 : ∀ M : Model, Base10 M → Triple M 2 9 13 → False := by
    intro M base t2913
    have f10 : Forced10 M :=
      forced10_of_layout M base.1 base.2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    -- Step 2: Normalize Triple M 2 3 15 ∧ Triple M 2 6 16 ∧ Triple M 2 14 17 via S_3 on {15,16,17}
    have step2 : ∀ M : Model, Base10 M → Forced10 M → Canon10 M → False := by
      intro M base f10 can
      -- Step 3: Break remaining 1 <-> 2 symmetry on Triple M 9 18 r
      obtain ⟨r, r9, r18, sr9, sr18, tr⟩ := triangle M base.1 base.2 9 18 (by decide) (by decide)
      have hr : r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by
        have h : ∀ r : Fin 19, r ≠ 9 → r ≠ 18 → Disjoint (D10 r) (D10 9) →
            r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by decide
        exact h r r9 r18 sr9
      have ne2 : r ≠ 2 := by
        rintro rfl
        have eq := triple_unique base.1 (by decide : (9 : Fin 19) ≠ 2)
          (by decide) (by decide) (by decide) (by decide)
          (triple_symm23 tr) (triple_symm12 can.2.2.1)
        exact (by decide : (18 : Fin 19) ≠ 13) eq
      have ne13 : r ≠ 13 := by
        rintro rfl
        have eq := triple_unique base.1 (by decide : (9 : Fin 19) ≠ 13)
          (by decide) (by decide) (by decide) (by decide)
          (triple_symm23 tr) (triple_symm23 (triple_symm12 can.2.2.1))
        exact (by decide : (18 : Fin 19) ≠ 2) eq
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (ne2 rfl).elim
      · exact h1 M base f10 can (Or.inl tr)
      · exact h1 (reindex e10_12 t10_12 M)
          ⟨valid_reindex e10_12 t10_12 M base.1, fixed_reindex e10_12 t10_12 M base.2 auto10_12⟩
          ⟨f10.2.1, f10.1, f10.2.2⟩ can (Or.inl tr)
      · exact h1 M base f10 can (Or.inr (Or.inl tr))
      · exact h1 (reindex e10_12 t10_12 M)
          ⟨valid_reindex e10_12 t10_12 M base.1, fixed_reindex e10_12 t10_12 M base.2 auto10_12⟩
          ⟨f10.2.1, f10.1, f10.2.2⟩ can (Or.inr (Or.inl tr))
      · exact h1 M base f10 can (Or.inr (Or.inr (Or.inl tr)))
      · exact h1 (reindex e10_12 t10_12 M)
          ⟨valid_reindex e10_12 t10_12 M base.1, fixed_reindex e10_12 t10_12 M base.2 auto10_12⟩
          ⟨f10.2.1, f10.1, f10.2.2⟩ can (Or.inr (Or.inr (Or.inl tr)))
      · exact (ne13 rfl).elim
      · exact h1 M base f10 can (Or.inr (Or.inr (Or.inr tr)))
    -- Find partners of 3, 6, 14 on p=2; prove they are a permutation of {15, 16, 17}
    have step2_3 : ∀ M : Model, Base10 M → Forced10 M → Triple M 2 9 13 → Triple M 2 3 15 → False := by
      intro M base f10 t2913 t2315
      obtain ⟨r6, r6_2, r6_6, s6_2, s6_6, t6⟩ := triangle M base.1 base.2 2 6 (by decide) (by decide)
      have hr6 : r6 = 13 ∨ r6 = 15 ∨ r6 = 16 ∨ r6 = 17 ∨ r6 = 18 := by
        have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 6 → Disjoint (D10 r) (D10 2) → Disjoint (D10 r) (D10 6) →
            r = 13 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
        exact h r6 r6_2 r6_6 s6_2 s6_6
      have finish6 : ∀ M : Model, Base10 M → Forced10 M → Triple M 2 9 13 →
          Triple M 2 3 15 → Triple M 2 6 16 → False := by
        intro M base f10 t2913 t2315 t2616
        obtain ⟨r14, r14_2, r14_14, s14_2, s14_14, t14⟩ :=
          triangle M base.1 base.2 2 14 (by decide) (by decide)
        have hr14 : r14 = 3 ∨ r14 = 9 ∨ r14 = 13 ∨ r14 = 15 ∨ r14 = 16 ∨ r14 = 17 ∨ r14 = 18 := by
          have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 14 → Disjoint (D10 r) (D10 2) →
              Disjoint (D10 r) (D10 14) →
              r = 3 ∨ r = 9 ∨ r = 13 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by
            intro r; fin_cases r <;> decide
          exact h r14 r14_2 r14_14 s14_2 s14_14
        rcases hr14 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 3)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14) t2315
          exact (by decide : (14 : Fin 19) ≠ 15) eq
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 9)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14) t2913
          exact (by decide : (14 : Fin 19) ≠ 13) eq
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 13)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14) (triple_symm23 t2913)
          exact (by decide : (14 : Fin 19) ≠ 9) eq
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 15)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14) (triple_symm23 t2315)
          exact (by decide : (14 : Fin 19) ≠ 3) eq
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 16)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t14) (triple_symm23 t2616)
          exact (by decide : (14 : Fin 19) ≠ 6) eq
        · exact step2 M base f10 ⟨t2315, t2616, t2913, t14⟩
        · exact (conflict M base.1 base.2 t14 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim
      rcases hr6 with rfl | rfl | rfl | rfl | rfl
      · exact (conflict M base.1 base.2 t6 t2913 (by decide) (by decide) (by decide)).elim
      · exact (conflict M base.1 base.2 t6 t2315 (by decide) (by decide) (by decide)).elim
      · exact finish6 M base f10 t2913 t2315 t6
      · exact finish6 (reindex (.refl _) (Equiv.swap 16 17) M)
          ⟨valid_reindex _ _ M base.1, fixed_reindex _ _ M base.2 auto10_1617⟩
          f10 t2913 t2315 t6
      · exact (conflict M base.1 base.2 t6 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim
    obtain ⟨r3, r3_2, r3_3, s3_2, s3_3, t3⟩ := triangle M base.1 base.2 2 3 (by decide) (by decide)
    have hr3 : r3 = 14 ∨ r3 = 15 ∨ r3 = 16 ∨ r3 = 17 ∨ r3 = 18 := by
      have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 → Disjoint (D10 r) (D10 2) → Disjoint (D10 r) (D10 3) →
          r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
      exact h r3 r3_2 r3_3 s3_2 s3_3
    rcases hr3 with rfl | rfl | rfl | rfl | rfl
    · -- If Triple M 2 3 14, then 15, 16, 17 can only pair with 6 (at most one of them!), contradiction
      obtain ⟨a15, a15_2, a15_15, s15_2, s15_15, t15⟩ :=
        triangle M base.1 base.2 2 15 (by decide) (by decide)
      obtain ⟨a16, a16_2, a16_16, s16_2, s16_16, t16⟩ :=
        triangle M base.1 base.2 2 16 (by decide) (by decide)
      have ha15 : a15 = 3 ∨ a15 = 6 ∨ a15 = 13 ∨ a15 = 14 ∨ a15 = 18 := by
        have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 15 → Disjoint (D10 r) (D10 2) → Disjoint (D10 r) (D10 15) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
        exact h a15 a15_2 a15_15 s15_2 s15_15
      have ha16 : a16 = 3 ∨ a16 = 6 ∨ a16 = 13 ∨ a16 = 14 ∨ a16 = 18 := by
        have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 16 → Disjoint (D10 r) (D10 2) → Disjoint (D10 r) (D10 16) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 18 := by decide
        exact h a16 a16_2 a16_16 s16_2 s16_16
      have eq15 : a15 = 6 := by
        rcases ha15 with rfl | rfl | rfl | rfl | rfl
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 3)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t15) t3
          exact ((by decide : (15 : Fin 19) ≠ 14) eq).elim
        · rfl
        · exact (conflict M base.1 base.2 t15 t2913 (by decide) (by decide) (by decide)).elim
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 14)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t15) (triple_symm23 t3)
          exact ((by decide : (15 : Fin 19) ≠ 3) eq).elim
        · exact (conflict M base.1 base.2 t15 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim
      have eq16 : a16 = 6 := by
        rcases ha16 with rfl | rfl | rfl | rfl | rfl
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 3)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t16) t3
          exact ((by decide : (16 : Fin 19) ≠ 14) eq).elim
        · rfl
        · exact (conflict M base.1 base.2 t16 t2913 (by decide) (by decide) (by decide)).elim
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 14)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t16) (triple_symm23 t3)
          exact ((by decide : (16 : Fin 19) ≠ 3) eq).elim
        · exact (conflict M base.1 base.2 t16 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim
      subst eq15; subst eq16
      exact conflict M base.1 base.2 t15 t16 (by decide) (by decide) (by decide)
    · exact step2_3 M base f10 t2913 t3
    · exact step2_3 (reindex (.refl _) (Equiv.swap 15 16) M)
        ⟨valid_reindex _ _ M base.1, fixed_reindex _ _ M base.2 auto10_1516⟩
        f10 t2913 t3
    · exact step2_3 (reindex (.refl _) (Equiv.swap 15 17) M)
        ⟨valid_reindex _ _ M base.1, fixed_reindex _ _ M base.2 auto10_1517⟩
        f10 t2913 t3
    · exact (conflict M base.1 base.2 t3 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim
  have f10 : Forced10 M :=
    forced10_of_layout M base.1 base.2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r9, r9_2, r9_9, s9_2, s9_9, t9⟩ := triangle M base.1 base.2 2 9 (by decide) (by decide)
  have hr9 : r9 = 13 ∨ r9 = 14 ∨ r9 = 18 := by
    have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 9 → Disjoint (D10 r) (D10 2) → Disjoint (D10 r) (D10 9) →
        r = 13 ∨ r = 14 ∨ r = 18 := by decide
    exact h r9 r9_2 r9_9 s9_2 s9_9
  rcases hr9 with rfl | rfl | rfl
  · exact step1 M base t9
  · exact step1 (reindex e10_34 t10_34 M)
      ⟨valid_reindex e10_34 t10_34 M base.1, fixed_reindex e10_34 t10_34 M base.2 auto10_34⟩ t9
  · exact (conflict M base.1 base.2 t9 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim

-- ============================================================
-- Layout 11: exterior Join center in {3, 13, 18} + full order-8 symmetry breaking
-- ============================================================

private def Exterior11 (M : Model) (x y : Fin 92) : Prop :=
  A M (.inr x) = {1, 5} ∧ A M (.inr y) = {2, 4}

private def Base11 (M : Model) (x y : Fin 92) : Prop :=
  Valid M ∧ (∀ p, A M (.inl p) = D11 p) ∧ Exterior11 M x y

private def Orbit11A (M : Model) : Prop :=
  Triple M 2 3 14 ∧ Triple M 2 6 16 ∧ Triple M 2 8 13 ∧ Triple M 2 15 17

private def Orbit11B (M : Model) : Prop :=
  Triple M 2 3 14 ∧ Triple M 2 6 16 ∧ Triple M 2 8 15 ∧ Triple M 2 13 17

private def e11_swap : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5
private def t11_swap : Equiv.Perm (Fin 19) :=
  Equiv.swap 0 1 * Equiv.swap 4 5 * Equiv.swap 6 8 * Equiv.swap 7 9 *
    Equiv.swap 11 12 * Equiv.swap 14 16 * Equiv.swap 15 17

private lemma auto11_swap : ∀ p a, a ∈ D11 p ↔ e11_swap a ∈ D11 (t11_swap p) := by decide
private lemma auto11_1415 :
    ∀ p a, a ∈ D11 p ↔ (Equiv.refl (Fin 6)) a ∈ D11 ((Equiv.swap 14 15) p) := by decide
private lemma auto11_1617 :
    ∀ p a, a ∈ D11 p ↔ (Equiv.refl (Fin 6)) a ∈ D11 ((Equiv.swap 16 17) p) := by decide

private lemma exterior_point {D : Fin 19 → Finset (Fin 6)} (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (a b : Fin 6)
    (different : a ≠ b) (missing : ∀ p, a ∈ D p → b ∉ D p) :
    ∃ q : Fin 92, A M (.inr q) = {a, b} := by
  obtain ⟨q, hits, _⟩ := valid.2.2.1 (.inl a) (.inl b) (fun eq => different (Sum.inl.inj eq))
  cases q with
  | inl p =>
    have ha : a ∈ D p := fixed p ▸ mem_A.mpr hits.1
    have hb : b ∈ D p := fixed p ▸ mem_A.mpr hits.2
    exact (missing p ha hb).elim
  | inr q =>
    have bound := valid.2.2.2.2.2.2.2.2 q
    have sub : ({a, b} : Finset (Fin 6)) ⊆ A M (.inr q) := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact mem_A.mpr hits.1
      · have eq := mem_singleton.mp hd
        subst d
        exact mem_A.mpr hits.2
    exact ⟨q, (eq_of_subset_of_card_le sub (by simp [different]; omega)).symm⟩

private lemma no_medium (M : Model) (valid : Valid M) {q : Fin 92}
    (double : (A M (.inr q)).card = 2) (b : Fin 37) : T M b (.inr q) ≠ true := by
  intro hit
  have count := valid.2.2.2.2.2.2.2.2 q
  have pos := card_pos.mpr ⟨b, mem_B.mpr hit⟩
  omega

private lemma avoid_at_center (M : Model) (valid : Valid M)
    {q : Fin 92} {p : Fin 19} {c : Fin 68}
    (hq : L M c (.inr q) = true) (hp : L M c (.inl p) = true) {a : Fin 6}
    (ha : a ∈ A M (.inr q)) : a ∉ A M (.inl p) := by
  intro both
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inr q) (.inl p) (by simp)
  have eq := (only (.inl a) ⟨mem_A.mp ha, mem_A.mp both⟩).trans
    (only (.inr (.inr c)) ⟨hq, hp⟩).symm
  cases eq

private lemma find_join (M : Model) (valid : Valid M) {x y : Fin 92}
    (different : x ≠ y) (apart : Disjoint (A M (.inr x)) (A M (.inr y)))
    (double : (A M (.inr x)).card = 2) :
    ∃ p : Fin 19, Join M x y p ∧
      Disjoint (A M (.inl p)) (A M (.inr x) ∪ A M (.inr y)) := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inr x) (.inr y) (fun eq => different (Sum.inr.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (mem_A.mpr hits.1) (mem_A.mpr hits.2)).elim
  · exact (no_medium M valid double b hits.1).elim
  · obtain ⟨p, hp⟩ := card_pos.mp (show
        0 < (univ.filter fun p : Fin 19 => L M c (.inl p) = true).card by
      rw [valid.2.2.2.2.2.2.1 c]
      decide)
    have hit := (mem_filter.mp hp).2
    refine ⟨p, ⟨c, hits.1, hits.2, hit⟩, disjoint_left.mpr ?_⟩
    intro a ha hxy
    rcases mem_union.mp hxy with hx | hy
    · exact avoid_at_center M valid hits.1 hit hx ha
    · exact avoid_at_center M valid hits.2 hit hy ha

private lemma center11 (M : Model) (v : Valid M) (fixed : ∀ p, A M (.inl p) = D11 p)
    (x y : Fin 92) (ext : Exterior11 M x y) :
    Join M x y 3 ∨ Join M x y 13 ∨ Join M x y 18 := by
  have ne : x ≠ y := by
    rintro rfl
    have impossible : ({1, 5} : Finset (Fin 6)) = {2, 4} := ext.1.symm.trans ext.2
    exact (by decide : ({1, 5} : Finset (Fin 6)) ≠ {2, 4}) impossible
  obtain ⟨p, j, sep⟩ := find_join M v ne
    (by simpa only [ext.1, ext.2] using (show Disjoint ({1, 5} : Finset (Fin 6)) {2, 4} by decide))
    (by rw [ext.1]; decide)
  have test : ∀ p : Fin 19, Disjoint (D11 p) (({1, 5} : Finset (Fin 6)) ∪ {2, 4}) →
      p = 3 ∨ p = 13 ∨ p = 18 := by decide
  have select := test p (by simpa only [fixed p, ext.1, ext.2] using sep)
  rcases select with rfl | rfl | rfl
  · exact Or.inl j
  · exact Or.inr (Or.inl j)
  · exact Or.inr (Or.inr j)

private lemma base11_swap (M : Model) (x y : Fin 92) (base : Base11 M x y) :
    Base11 (reindex e11_swap t11_swap M) y x := by
  refine ⟨valid_reindex e11_swap t11_swap M base.1,
    fixed_reindex e11_swap t11_swap M base.2.1 auto11_swap, ?_, ?_⟩
  · ext a
    rw [mem_A]
    change M (.inl (e11_swap a)) (.inr y) = true ↔ a ∈ ({1, 5} : Finset (Fin 6))
    rw [← mem_A, base.2.2.2]
    revert a; decide
  · ext a
    rw [mem_A]
    change M (.inl (e11_swap a)) (.inr x) = true ↔ a ∈ ({2, 4} : Finset (Fin 6))
    rw [← mem_A, base.2.2.1]
    revert a; decide

private lemma join_symm {M : Model} {x y : Fin 92} {p : Fin 19} (h : Join M x y p) :
    Join M y x p := by
  rcases h with ⟨c, hx, hy, hp⟩
  exact ⟨c, hy, hx, hp⟩

private lemma layout11_reduce
    (h2 : ∀ (M : Model) (x y : Fin 92), Base11 M x y → Join M x y 3 → Forced10 M →
      (Orbit11A M ∨ Orbit11B M) → False)
    (h3 : ∀ (M : Model) (x y : Fin 92), Base11 M x y → Join M x y 13 → Forced10 M →
      (Orbit11A M ∨ Orbit11B M) → False)
    (h4 : ∀ (M : Model) (x y : Fin 92), Base11 M x y → Join M x y 18 → Forced10 M →
      (Orbit11A M ∨ Orbit11B M) → False)
    (M : Model) (x y : Fin 92) (base : Base11 M x y) : False := by
  have dispatch : ∀ (M : Model) (x y : Fin 92), Base11 M x y → Forced10 M →
      (Orbit11A M ∨ Orbit11B M) → False := by
    intro M x y base f10 orb
    rcases center11 M base.1 base.2.1 x y base.2.2 with j | j | j
    · exact h2 M x y base j f10 orb
    · exact h3 M x y base j f10 orb
    · exact h4 M x y base j f10 orb
  have after6 : ∀ (M : Model) (x y : Fin 92), Base11 M x y → Forced10 M →
      Triple M 2 3 14 → Triple M 2 6 16 → False := by
    intro M x y base f10 t2314 t2616
    obtain ⟨r8, r8_2, r8_8, s8_2, s8_8, t8⟩ :=
      triangle M base.1 base.2.1 2 8 (by decide) (by decide)
    have hr8 : r8 = 13 ∨ r8 = 14 ∨ r8 = 15 ∨ r8 = 18 := by
      have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 8 → Disjoint (D11 r) (D11 2) → Disjoint (D11 r) (D11 8) →
          r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
      exact h r8 r8_2 r8_8 s8_2 s8_8
    obtain ⟨r17, r17_2, r17_17, s17_2, s17_17, t17⟩ :=
      triangle M base.1 base.2.1 2 17 (by decide) (by decide)
    have hr17 : r17 = 3 ∨ r17 = 6 ∨ r17 = 13 ∨ r17 = 14 ∨ r17 = 15 ∨ r17 = 18 := by
      have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 17 → Disjoint (D11 r) (D11 2) → Disjoint (D11 r) (D11 17) →
          r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
      exact h r17 r17_2 r17_17 s17_2 s17_17
    have hr17' : r17 = 13 ∨ r17 = 15 := by
      rcases hr17 with rfl | rfl | rfl | rfl | rfl | rfl
      · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 3)
          (by decide) (by decide) (by decide) (by decide) (triple_symm23 t17) t2314
        exact ((by decide : (17 : Fin 19) ≠ 14) eq).elim
      · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 6)
          (by decide) (by decide) (by decide) (by decide) (triple_symm23 t17) t2616
        exact ((by decide : (17 : Fin 19) ≠ 16) eq).elim
      · exact Or.inl rfl
      · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 14)
          (by decide) (by decide) (by decide) (by decide) (triple_symm23 t17) (triple_symm23 t2314)
        exact ((by decide : (17 : Fin 19) ≠ 3) eq).elim
      · exact Or.inr rfl
      · exact (conflict M base.1 base.2.1 t17 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim
    rcases hr8 with rfl | rfl | rfl | rfl
    · rcases hr17' with rfl | rfl
      · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 13)
          (by decide) (by decide) (by decide) (by decide) (triple_symm23 t17) (triple_symm23 t8)
        exact (by decide : (17 : Fin 19) ≠ 8) eq
      · exact dispatch M x y base f10 (Or.inl ⟨t2314, t2616, t8, triple_symm23 t17⟩)
    · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 14)
        (by decide) (by decide) (by decide) (by decide) (triple_symm23 t8) (triple_symm23 t2314)
      exact (by decide : (8 : Fin 19) ≠ 3) eq
    · rcases hr17' with rfl | rfl
      · exact dispatch M x y base f10 (Or.inr ⟨t2314, t2616, t8, triple_symm23 t17⟩)
      · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 15)
          (by decide) (by decide) (by decide) (by decide) (triple_symm23 t17) (triple_symm23 t8)
        exact (by decide : (17 : Fin 19) ≠ 8) eq
    · exact (conflict M base.1 base.2.1 t8 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim
  have after3 : ∀ (M : Model) (x y : Fin 92), Base11 M x y → Triple M 2 3 14 → False := by
    intro M x y base t2314
    have f10 : Forced10 M :=
      forced10_of_layout M base.1 base.2.1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨r6, r6_2, r6_6, s6_2, s6_6, t6⟩ :=
      triangle M base.1 base.2.1 2 6 (by decide) (by decide)
    have hr6 : r6 = 13 ∨ r6 = 16 ∨ r6 = 17 ∨ r6 = 18 := by
      have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 6 → Disjoint (D11 r) (D11 2) → Disjoint (D11 r) (D11 6) →
          r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
      exact h r6 r6_2 r6_6 s6_2 s6_6
    rcases hr6 with rfl | rfl | rfl | rfl
    · -- If Triple M 2 6 13, then 16 and 17 must both pair with 15, contradiction!
      obtain ⟨a16, a16_2, a16_16, s16_2, s16_16, t16⟩ :=
        triangle M base.1 base.2.1 2 16 (by decide) (by decide)
      obtain ⟨a17, a17_2, a17_17, s17_2, s17_17, t17⟩ :=
        triangle M base.1 base.2.1 2 17 (by decide) (by decide)
      have ha16 : a16 = 3 ∨ a16 = 6 ∨ a16 = 13 ∨ a16 = 14 ∨ a16 = 15 ∨ a16 = 18 := by
        have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 16 → Disjoint (D11 r) (D11 2) → Disjoint (D11 r) (D11 16) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
        exact h a16 a16_2 a16_16 s16_2 s16_16
      have ha17 : a17 = 3 ∨ a17 = 6 ∨ a17 = 13 ∨ a17 = 14 ∨ a17 = 15 ∨ a17 = 18 := by
        have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 17 → Disjoint (D11 r) (D11 2) → Disjoint (D11 r) (D11 17) →
            r = 3 ∨ r = 6 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 18 := by decide
        exact h a17 a17_2 a17_17 s17_2 s17_17
      have eq16 : a16 = 15 := by
        rcases ha16 with rfl | rfl | rfl | rfl | rfl | rfl
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 3)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t16) t2314
          exact ((by decide : (16 : Fin 19) ≠ 14) eq).elim
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 6)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t16) t6
          exact ((by decide : (16 : Fin 19) ≠ 13) eq).elim
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 13)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t16) (triple_symm23 t6)
          exact ((by decide : (16 : Fin 19) ≠ 6) eq).elim
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 14)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t16) (triple_symm23 t2314)
          exact ((by decide : (16 : Fin 19) ≠ 3) eq).elim
        · rfl
        · exact (conflict M base.1 base.2.1 t16 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim
      have eq17 : a17 = 15 := by
        rcases ha17 with rfl | rfl | rfl | rfl | rfl | rfl
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 3)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t17) t2314
          exact ((by decide : (17 : Fin 19) ≠ 14) eq).elim
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 6)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t17) t6
          exact ((by decide : (17 : Fin 19) ≠ 13) eq).elim
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 13)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t17) (triple_symm23 t6)
          exact ((by decide : (17 : Fin 19) ≠ 6) eq).elim
        · have eq := triple_unique base.1 (by decide : (2 : Fin 19) ≠ 14)
            (by decide) (by decide) (by decide) (by decide) (triple_symm23 t17) (triple_symm23 t2314)
          exact ((by decide : (17 : Fin 19) ≠ 3) eq).elim
        · rfl
        · exact (conflict M base.1 base.2.1 t17 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim
      subst eq16; subst eq17
      exact conflict M base.1 base.2.1 t16 t17 (by decide) (by decide) (by decide)
    · exact after6 M x y base f10 t2314 t6
    · exact after6 (reindex (.refl _) (Equiv.swap 16 17) M) x y
        ⟨valid_reindex _ _ M base.1, fixed_reindex _ _ M base.2.1 auto11_1617, base.2.2⟩
        f10 t2314 t6
    · exact (conflict M base.1 base.2.1 t6 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim
  have f10 : Forced10 M :=
    forced10_of_layout M base.1 base.2.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r3, r3_2, r3_3, s3_2, s3_3, t3⟩ :=
    triangle M base.1 base.2.1 2 3 (by decide) (by decide)
  have hr3 : r3 = 14 ∨ r3 = 15 ∨ r3 = 16 ∨ r3 = 17 ∨ r3 = 18 := by
    have h : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 → Disjoint (D11 r) (D11 2) → Disjoint (D11 r) (D11 3) →
        r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
    exact h r3 r3_2 r3_3 s3_2 s3_3
  rcases hr3 with rfl | rfl | rfl | rfl | rfl
  · exact after3 M x y base t3
  · exact after3 (reindex (.refl _) (Equiv.swap 14 15) M) x y
      ⟨valid_reindex _ _ M base.1, fixed_reindex _ _ M base.2.1 auto11_1415, base.2.2⟩ t3
  · exact after3 (reindex e11_swap t11_swap M) y x (base11_swap M x y base) t3
  · exact after3 (reindex (.refl _) (Equiv.swap 14 15) (reindex e11_swap t11_swap M)) y x
      ⟨valid_reindex _ _ _ (base11_swap M x y base).1,
       fixed_reindex _ _ _ (base11_swap M x y base).2.1 auto11_1415,
       (base11_swap M x y base).2.2⟩ t3
  · exact (conflict M base.1 base.2.1 t3 (triple_symm12 f10.2.2) (by decide) (by decide) (by decide)).elim

-- ============================================================
-- Public reduction hypotheses and main theorem
-- ============================================================

def H1 : Prop :=
  ∀ M : Model, Base10 M → Forced10 M → Canon10 M → TieBreak10 M → False

def H2 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base11 M x y → Join M x y 3 → Forced10 M →
    (Orbit11A M ∨ Orbit11B M) → False

def H3 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base11 M x y → Join M x y 13 → Forced10 M →
    (Orbit11A M ∨ Orbit11B M) → False

def H4 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base11 M x y → Join M x y 18 → Forced10 M →
    (Orbit11A M ∨ Orbit11B M) → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  change ∀ i : Fin 18, 10 ≤ i.val → i.val < 12 → _
  intro i lo hi
  have hcases : i = 10 ∨ i = 11 := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext (by omega))
  rcases hcases with rfl | rfl
  · rintro ⟨M, v, columns⟩
    have fixed (p : Fin 19) : A M (.inl p) = D10 p := by
      fin_cases p <;> exact columns _
    exact layout10_reduce h1 M ⟨v, fixed⟩
  · rintro ⟨M, v, columns⟩
    have fixed (p : Fin 19) : A M (.inl p) = D11 p := by
      fin_cases p <;> exact columns _
    obtain ⟨x, hx⟩ := exterior_point M v fixed 1 5 (by decide) (by decide)
    obtain ⟨y, hy⟩ := exterior_point M v fixed 2 4 (by decide) (by decide)
    exact layout11_reduce h2 h3 h4 M x y ⟨v, fixed, hx, hy⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
