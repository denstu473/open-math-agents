import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2
import Mathlib.Combinatorics.Colex
import Mathlib.Tactic.FinCases

/-!
Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1
of the non-seeded weight-16 clique cover (`Cover P K ∧ ¬ Seeded P K`):
1. Proves that both 3-star seed cliques (`{34,132,1808,10305,53256}` and
   `{17,72,6432,17026,41988}`) are uniquely forced in every `Cover P K`.
2. Classifies the unique `(S0, S1)` (`15, 240`) clique into its 8 valid 2-star completions
   and uses the order-4 star automorphism group (`aut1`, `aut2`) to collapse the 7 non-seed
   completions into 4 canonical orbits (`H1`..`H4`).
3. When the `(S0, S1)` clique matches `seed[2]`, collapses `seed[4]`-missing into
   `seed[3]`-missing via `aut1`, leaving 4 `seed[0,1,2]`-pinned missing-seed cases (`H5`..`H8`).
-/
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

open Finset
open scoped BigOperators

private def stars : Finset (Finset (Fin 16)) :=
  {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

private def vertices : Finset (Finset (Fin 16)) :=
  stars ∪ (Finset.univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

private abbrev Vertex := ↥vertices
private abbrev Cliques := Fin 111 → Finset Vertex

private def seed : Finset (Finset Nat) :=
  {{34,132,1808,10305,53256}, {17,72,6432,17026,41988}, {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816}, {15,1088,6432,8320,16400,33280},
    {240,513,2056,4098,16640,41988}, {240,257,516,3072,8194,53256}, {20,264,5120,10305,17026,32800}}

private def code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
private def mask (v : Vertex) : Nat := code v.val

private def Cover (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  P.card = 95 ∧
  (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
  (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
  ∀ x y : Vertex, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
    (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)

private def Seeded (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  ∀ b ∈ seed, ∃ p ∈ P, (K p).image mask = b

private def HasBlock (P : Finset (Fin 111)) (K : Cliques) (b : Finset Nat) : Prop :=
  ∃ p ∈ P, (K p).image mask = b

private def Forced3 (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  HasBlock P K {34,132,1808,10305,53256} ∧ HasBlock P K {17,72,6432,17026,41988}

private theorem mask_injective : Function.Injective mask := by
  intro v w same
  have recover (x : Vertex) : (mask x).bitIndices.toFinset = x.val.image Fin.val := by
    rw [mask, code, ← Finset.sum_image (s := x.val) (g := Fin.val) (f := fun i => 2 ^ i)
      (fun _ _ _ _ h => Fin.ext h)]
    exact Finset.toFinset_bitIndices_sum_two_pow _
  apply Subtype.ext
  have h := (recover v).symm.trans ((congrArg (fun n : Nat => n.bitIndices.toFinset) same).trans (recover w))
  exact Finset.image_injective (fun _ _ h => Fin.ext h) h

private theorem vertex_size (v : Vertex) :
    v.val.card = 2 + (if v.val ∈ stars then 2 else 0) := by
  by_cases hv : v.val ∈ stars
  · have size (s : Finset (Fin 16)) (hs : s ∈ stars) : s.card = 4 := by
      simp only [stars, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simpa [hv] using size _ hv
  · have row := (mem_union.mp v.property).resolve_left hv
    simpa [hv] using (mem_powersetCard.mp (mem_filter.mp row).1).2

private theorem covers_coordinate {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P) (i : Fin 16) : ∃ v ∈ K p, i ∈ v.val := by
  have disjoint : Set.PairwiseDisjoint (K p : Set Vertex) Subtype.val := by
    intro x hx y hy ne
    exact (h.2.2.2 x y ne).2 p hp hx hy
  have weight := h.2.2.1 p hp
  have total : ((K p).biUnion Subtype.val).card = 16 := by
    rw [card_biUnion disjoint]
    simp only [vertex_size, sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
    rw [← sum_filter]
    simp only [sum_const, Nat.nsmul_eq_mul]
    omega
  have all : (K p).biUnion Subtype.val = Finset.univ := by
    apply eq_univ_of_card
    simpa using total
  exact mem_biUnion.mp (all ▸ mem_univ i)

private theorem unique_vertex_at {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P) {x y : Vertex} (hx : x ∈ K p) (hy : y ∈ K p)
    {i : Fin 16} (hix : i ∈ x.val) (hiy : i ∈ y.val) : x = y := by
  by_contra ne
  exact disjoint_left.mp ((h.2.2.2 x y ne).2 p hp hx hy) hix hiy

private theorem row_of_not_star {v : Vertex} (hn : v.val ∉ stars) :
    v.val.card = 2 ∧ ∀ s ∈ stars, (v.val ∩ s).card ≤ 1 := by
  have row := (mem_union.mp v.property).resolve_left hn
  exact ⟨(mem_powersetCard.mp (mem_filter.mp row).1).2, (mem_filter.mp row).2⟩

private theorem pair_of_mem_row {v : Vertex} (hn : v.val ∉ stars) {i : Fin 16} (hi : i ∈ v.val) :
    ∃ j : Fin 16, j ≠ i ∧ v.val = {i, j} ∧ ∀ s ∈ stars, (({i, j} : Finset (Fin 16)) ∩ s).card ≤ 1 := by
  obtain ⟨hcard, hgood⟩ := row_of_not_star hn
  have one : (v.val.erase i).card = 1 := by rw [card_erase_of_mem hi, hcard]
  obtain ⟨j, hj⟩ := card_eq_one.mp one
  have hj_in : j ∈ v.val.erase i := by simp [hj]
  have eq : v.val = {i, j} := by rw [← insert_erase hi, hj]
  exact ⟨j, (mem_erase.mp hj_in).1, eq, eq ▸ hgood⟩

private theorem image_mask_eq_of_subset_card {S : Finset Vertex} {T : Finset Nat}
    (hcard : S.card = T.card) (hsub : T ⊆ S.image mask) : S.image mask = T :=
  (eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ mask_injective, hcard])).symm

-- ============================================================
-- Part 1: Both 3-star seed cliques are uniquely forced
-- ============================================================

private def s0 : Vertex := ⟨{0,1,2,3}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def s1 : Vertex := ⟨{4,5,6,7}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def s2 : Vertex := ⟨{4,8,9,10}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def s3 : Vertex := ⟨{5,8,11,12}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def s4 : Vertex := ⟨{0,6,11,13}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def s5 : Vertex := ⟨{1,7,9,14}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def s6 : Vertex := ⟨{2,10,13,15}, mem_union.mpr (Or.inl (by simp [stars]))⟩
private def s7 : Vertex := ⟨{3,12,14,15}, mem_union.mpr (Or.inl (by simp [stars]))⟩

private def starAt : Fin 8 → Finset (Fin 16)
  | 0 => {0,1,2,3}
  | 1 => {4,5,6,7}
  | 2 => {4,8,9,10}
  | 3 => {5,8,11,12}
  | 4 => {0,6,11,13}
  | 5 => {1,7,9,14}
  | 6 => {2,10,13,15}
  | 7 => {3,12,14,15}

private theorem starAt_mem (i : Fin 8) : starAt i ∈ stars := by
  fin_cases i <;> simp [starAt, stars]

private theorem mem_stars_exists {s : Finset (Fin 16)} (hs : s ∈ stars) :
    ∃ i : Fin 8, s = starAt i := by
  simp only [stars, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩

private theorem forall_stars_to_fin {P : Finset (Fin 16) → Prop} (h : ∀ s ∈ stars, P s) :
    ∀ i : Fin 8, P (starAt i) := fun i => h (starAt i) (starAt_mem i)

private theorem three_star_classify {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P)
    (h3 : ((K p).filter fun v => v.val ∈ stars).card = 3) :
    (K p).image mask = {34,132,1808,10305,53256} ∨
    (K p).image mask = {17,72,6432,17026,41988} := by
  let S := (K p).filter fun v => v.val ∈ stars
  have hS3 : S.card = 3 := h3
  have hK5 : (K p).card = 5 := by
    have w := h.2.2.1 p hp
    omega
  obtain ⟨a, b, c, hab, hac, hbc, hEq⟩ := Finset.card_eq_three.mp hS3
  have ha : a ∈ S := hEq ▸ by simp
  have hb : b ∈ S := hEq ▸ by simp
  have hc : c ∈ S := hEq ▸ by simp
  have haK : a ∈ K p := (mem_filter.mp ha).1
  have hbK : b ∈ K p := (mem_filter.mp hb).1
  have hcK : c ∈ K p := (mem_filter.mp hc).1
  have haS : a.val ∈ stars := (mem_filter.mp ha).2
  have hbS : b.val ∈ stars := (mem_filter.mp hb).2
  have hcS : c.val ∈ stars := (mem_filter.mp hc).2
  have dab : Disjoint a.val b.val := (h.2.2.2 a b hab).2 p hp haK hbK
  have dac : Disjoint a.val c.val := (h.2.2.2 a c hac).2 p hp haK hcK
  have dbc : Disjoint b.val c.val := (h.2.2.2 b c hbc).2 p hp hbK hcK
  have htri : (s2 ∈ K p ∧ s4 ∈ K p ∧ s7 ∈ K p) ∨ (s3 ∈ K p ∧ s5 ∈ K p ∧ s6 ∈ K p) := by
    obtain ⟨ia, hia⟩ := mem_stars_exists haS
    obtain ⟨ib, hib⟩ := mem_stars_exists hbS
    obtain ⟨ic, hic⟩ := mem_stars_exists hcS
    have key : ∀ i j k : Fin 8,
        Disjoint (starAt i) (starAt j) → Disjoint (starAt i) (starAt k) →
        Disjoint (starAt j) (starAt k) →
        ({i, j, k} : Finset (Fin 8)) = {2, 4, 7} ∨ ({i, j, k} : Finset (Fin 8)) = {3, 5, 6} := by
      decide
    have eq := key ia ib ic (hia ▸ hib ▸ dab) (hia ▸ hic ▸ dac) (hib ▸ hic ▸ dbc)
    have mem_of_idx {u : Vertex} {idx : Fin 8} (hu : u.val = starAt idx)
        (hidx : idx ∈ ({ia, ib, ic} : Finset (Fin 8))) : u ∈ K p := by
      simp only [mem_insert, mem_singleton] at hidx
      rcases hidx with rfl | rfl | rfl
      · exact Subtype.ext (hu.trans hia.symm) ▸ haK
      · exact Subtype.ext (hu.trans hib.symm) ▸ hbK
      · exact Subtype.ext (hu.trans hic.symm) ▸ hcK
    rcases eq with eq | eq
    · left
      refine ⟨mem_of_idx (idx := 2) rfl (by rw [eq]; simp),
        mem_of_idx (idx := 4) rfl (by rw [eq]; simp),
        mem_of_idx (idx := 7) rfl (by rw [eq]; simp)⟩
    · right
      refine ⟨mem_of_idx (idx := 3) rfl (by rw [eq]; simp),
        mem_of_idx (idx := 5) rfl (by rw [eq]; simp),
        mem_of_idx (idx := 6) rfl (by rw [eq]; simp)⟩
  rcases htri with ⟨h2, h4, h7⟩ | ⟨h3', h5, h6⟩
  · left
    obtain ⟨v1, hv1, h1m⟩ := covers_coordinate h hp 1
    obtain ⟨v2, hv2, h2m⟩ := covers_coordinate h hp 2
    have v1_ns : v1.val ∉ stars := by
      intro hs
      obtain ⟨iv, hiv⟩ := mem_stars_exists hs
      have d2 : Disjoint (starAt iv) s2.val :=
        hiv ▸ (h.2.2.2 v1 s2 (fun eq => (by decide : (1 : Fin 16) ∉ s2.val) (eq ▸ h1m))).2 p hp hv1 h2
      have d4 : Disjoint (starAt iv) s4.val :=
        hiv ▸ (h.2.2.2 v1 s4 (fun eq => (by decide : (1 : Fin 16) ∉ s4.val) (eq ▸ h1m))).2 p hp hv1 h4
      have d7 : Disjoint (starAt iv) s7.val :=
        hiv ▸ (h.2.2.2 v1 s7 (fun eq => (by decide : (1 : Fin 16) ∉ s7.val) (eq ▸ h1m))).2 p hp hv1 h7
      have no : ∀ i : Fin 8, ¬ ((1 : Fin 16) ∈ starAt i ∧ Disjoint (starAt i) s2.val ∧
          Disjoint (starAt i) s4.val ∧ Disjoint (starAt i) s7.val) := by decide
      exact no iv ⟨hiv ▸ h1m, d2, d4, d7⟩
    obtain ⟨j1, hj1ne, hv1eq, hgood1⟩ := pair_of_mem_row v1_ns h1m
    have d1_2 : Disjoint ({1, j1} : Finset (Fin 16)) s2.val :=
      hv1eq ▸ (h.2.2.2 v1 s2 (fun eq => (by decide : (1 : Fin 16) ∉ s2.val) (eq ▸ h1m))).2 p hp hv1 h2
    have d1_4 : Disjoint ({1, j1} : Finset (Fin 16)) s4.val :=
      hv1eq ▸ (h.2.2.2 v1 s4 (fun eq => (by decide : (1 : Fin 16) ∉ s4.val) (eq ▸ h1m))).2 p hp hv1 h4
    have d1_7 : Disjoint ({1, j1} : Finset (Fin 16)) s7.val :=
      hv1eq ▸ (h.2.2.2 v1 s7 (fun eq => (by decide : (1 : Fin 16) ∉ s7.val) (eq ▸ h1m))).2 p hp hv1 h7
    have hj1 : j1 = 5 := by
      have f : ∀ j : Fin 16, j ≠ 1 → Disjoint ({1, j} : Finset (Fin 16)) s2.val →
          Disjoint ({1, j} : Finset (Fin 16)) s4.val → Disjoint ({1, j} : Finset (Fin 16)) s7.val →
          (∀ i : Fin 8, (({1, j} : Finset (Fin 16)) ∩ starAt i).card ≤ 1) → j = 5 := by
        intro j; fin_cases j <;> decide
      exact f j1 hj1ne d1_2 d1_4 d1_7 (forall_stars_to_fin hgood1)
    subst hj1
    have hv1mask : mask v1 = 34 := by unfold mask; rw [hv1eq]; decide
    have v2_ns : v2.val ∉ stars := by
      intro hs
      obtain ⟨iv, hiv⟩ := mem_stars_exists hs
      have d2 : Disjoint (starAt iv) s2.val :=
        hiv ▸ (h.2.2.2 v2 s2 (fun eq => (by decide : (2 : Fin 16) ∉ s2.val) (eq ▸ h2m))).2 p hp hv2 h2
      have d4 : Disjoint (starAt iv) s4.val :=
        hiv ▸ (h.2.2.2 v2 s4 (fun eq => (by decide : (2 : Fin 16) ∉ s4.val) (eq ▸ h2m))).2 p hp hv2 h4
      have d7 : Disjoint (starAt iv) s7.val :=
        hiv ▸ (h.2.2.2 v2 s7 (fun eq => (by decide : (2 : Fin 16) ∉ s7.val) (eq ▸ h2m))).2 p hp hv2 h7
      have no : ∀ i : Fin 8, ¬ ((2 : Fin 16) ∈ starAt i ∧ Disjoint (starAt i) s2.val ∧
          Disjoint (starAt i) s4.val ∧ Disjoint (starAt i) s7.val) := by decide
      exact no iv ⟨hiv ▸ h2m, d2, d4, d7⟩
    obtain ⟨j2, hj2ne, hv2eq, _⟩ := pair_of_mem_row v2_ns h2m
    have d2_2 : Disjoint ({2, j2} : Finset (Fin 16)) s2.val :=
      hv2eq ▸ (h.2.2.2 v2 s2 (fun eq => (by decide : (2 : Fin 16) ∉ s2.val) (eq ▸ h2m))).2 p hp hv2 h2
    have d2_4 : Disjoint ({2, j2} : Finset (Fin 16)) s4.val :=
      hv2eq ▸ (h.2.2.2 v2 s4 (fun eq => (by decide : (2 : Fin 16) ∉ s4.val) (eq ▸ h2m))).2 p hp hv2 h4
    have d2_7 : Disjoint ({2, j2} : Finset (Fin 16)) s7.val :=
      hv2eq ▸ (h.2.2.2 v2 s7 (fun eq => (by decide : (2 : Fin 16) ∉ s7.val) (eq ▸ h2m))).2 p hp hv2 h7
    have d2_1 : Disjoint ({2, j2} : Finset (Fin 16)) {1, 5} := by
      have ne : v2 ≠ v1 := fun eq => (by decide : (2 : Fin 16) ∉ ({1, 5} : Finset (Fin 16))) (hv1eq ▸ eq ▸ h2m)
      simpa only [hv2eq, hv1eq] using (h.2.2.2 v2 v1 ne).2 p hp hv2 hv1
    have hj2 : j2 = 7 := by
      have f : ∀ j : Fin 16, j ≠ 2 → Disjoint ({2, j} : Finset (Fin 16)) s2.val →
          Disjoint ({2, j} : Finset (Fin 16)) s4.val → Disjoint ({2, j} : Finset (Fin 16)) s7.val →
          Disjoint ({2, j} : Finset (Fin 16)) {1, 5} → j = 7 := by
        intro j; fin_cases j <;> decide
      exact f j2 hj2ne d2_2 d2_4 d2_7 d2_1
    subst hj2
    have hv2mask : mask v2 = 132 := by unfold mask; rw [hv2eq]; decide
    apply image_mask_eq_of_subset_card (by rw [hK5]; decide)
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hv1mask ▸ mem_image_of_mem mask hv1
    · exact hv2mask ▸ mem_image_of_mem mask hv2
    · exact (by decide : mask s2 = 1808) ▸ mem_image_of_mem mask h2
    · exact (by decide : mask s4 = 10305) ▸ mem_image_of_mem mask h4
    · exact (by decide : mask s7 = 53256) ▸ mem_image_of_mem mask h7
  · right
    obtain ⟨v0, hv0, h0m⟩ := covers_coordinate h hp 0
    obtain ⟨v3, hv3, h3m⟩ := covers_coordinate h hp 3
    have v0_ns : v0.val ∉ stars := by
      intro hs
      obtain ⟨iv, hiv⟩ := mem_stars_exists hs
      have d3 : Disjoint (starAt iv) s3.val :=
        hiv ▸ (h.2.2.2 v0 s3 (fun eq => (by decide : (0 : Fin 16) ∉ s3.val) (eq ▸ h0m))).2 p hp hv0 h3'
      have d5 : Disjoint (starAt iv) s5.val :=
        hiv ▸ (h.2.2.2 v0 s5 (fun eq => (by decide : (0 : Fin 16) ∉ s5.val) (eq ▸ h0m))).2 p hp hv0 h5
      have d6 : Disjoint (starAt iv) s6.val :=
        hiv ▸ (h.2.2.2 v0 s6 (fun eq => (by decide : (0 : Fin 16) ∉ s6.val) (eq ▸ h0m))).2 p hp hv0 h6
      have no : ∀ i : Fin 8, ¬ ((0 : Fin 16) ∈ starAt i ∧ Disjoint (starAt i) s3.val ∧
          Disjoint (starAt i) s5.val ∧ Disjoint (starAt i) s6.val) := by decide
      exact no iv ⟨hiv ▸ h0m, d3, d5, d6⟩
    obtain ⟨j0, hj0ne, hv0eq, hgood0⟩ := pair_of_mem_row v0_ns h0m
    have d0_3 : Disjoint ({0, j0} : Finset (Fin 16)) s3.val :=
      hv0eq ▸ (h.2.2.2 v0 s3 (fun eq => (by decide : (0 : Fin 16) ∉ s3.val) (eq ▸ h0m))).2 p hp hv0 h3'
    have d0_5 : Disjoint ({0, j0} : Finset (Fin 16)) s5.val :=
      hv0eq ▸ (h.2.2.2 v0 s5 (fun eq => (by decide : (0 : Fin 16) ∉ s5.val) (eq ▸ h0m))).2 p hp hv0 h5
    have d0_6 : Disjoint ({0, j0} : Finset (Fin 16)) s6.val :=
      hv0eq ▸ (h.2.2.2 v0 s6 (fun eq => (by decide : (0 : Fin 16) ∉ s6.val) (eq ▸ h0m))).2 p hp hv0 h6
    have hj0 : j0 = 4 := by
      have f : ∀ j : Fin 16, j ≠ 0 → Disjoint ({0, j} : Finset (Fin 16)) s3.val →
          Disjoint ({0, j} : Finset (Fin 16)) s5.val → Disjoint ({0, j} : Finset (Fin 16)) s6.val →
          (∀ i : Fin 8, (({0, j} : Finset (Fin 16)) ∩ starAt i).card ≤ 1) → j = 4 := by
        intro j; fin_cases j <;> decide
      exact f j0 hj0ne d0_3 d0_5 d0_6 (forall_stars_to_fin hgood0)
    subst hj0
    have hv0mask : mask v0 = 17 := by unfold mask; rw [hv0eq]; decide
    have v3_ns : v3.val ∉ stars := by
      intro hs
      obtain ⟨iv, hiv⟩ := mem_stars_exists hs
      have d3 : Disjoint (starAt iv) s3.val :=
        hiv ▸ (h.2.2.2 v3 s3 (fun eq => (by decide : (3 : Fin 16) ∉ s3.val) (eq ▸ h3m))).2 p hp hv3 h3'
      have d5 : Disjoint (starAt iv) s5.val :=
        hiv ▸ (h.2.2.2 v3 s5 (fun eq => (by decide : (3 : Fin 16) ∉ s5.val) (eq ▸ h3m))).2 p hp hv3 h5
      have d6 : Disjoint (starAt iv) s6.val :=
        hiv ▸ (h.2.2.2 v3 s6 (fun eq => (by decide : (3 : Fin 16) ∉ s6.val) (eq ▸ h3m))).2 p hp hv3 h6
      have no : ∀ i : Fin 8, ¬ ((3 : Fin 16) ∈ starAt i ∧ Disjoint (starAt i) s3.val ∧
          Disjoint (starAt i) s5.val ∧ Disjoint (starAt i) s6.val) := by decide
      exact no iv ⟨hiv ▸ h3m, d3, d5, d6⟩
    obtain ⟨j3, hj3ne, hv3eq, _⟩ := pair_of_mem_row v3_ns h3m
    have d3_3 : Disjoint ({3, j3} : Finset (Fin 16)) s3.val :=
      hv3eq ▸ (h.2.2.2 v3 s3 (fun eq => (by decide : (3 : Fin 16) ∉ s3.val) (eq ▸ h3m))).2 p hp hv3 h3'
    have d3_5 : Disjoint ({3, j3} : Finset (Fin 16)) s5.val :=
      hv3eq ▸ (h.2.2.2 v3 s5 (fun eq => (by decide : (3 : Fin 16) ∉ s5.val) (eq ▸ h3m))).2 p hp hv3 h5
    have d3_6 : Disjoint ({3, j3} : Finset (Fin 16)) s6.val :=
      hv3eq ▸ (h.2.2.2 v3 s6 (fun eq => (by decide : (3 : Fin 16) ∉ s6.val) (eq ▸ h3m))).2 p hp hv3 h6
    have d3_0 : Disjoint ({3, j3} : Finset (Fin 16)) {0, 4} := by
      have ne : v3 ≠ v0 := fun eq => (by decide : (3 : Fin 16) ∉ ({0, 4} : Finset (Fin 16))) (hv0eq ▸ eq ▸ h3m)
      simpa only [hv3eq, hv0eq] using (h.2.2.2 v3 v0 ne).2 p hp hv3 hv0
    have hj3 : j3 = 6 := by
      have f : ∀ j : Fin 16, j ≠ 3 → Disjoint ({3, j} : Finset (Fin 16)) s3.val →
          Disjoint ({3, j} : Finset (Fin 16)) s5.val → Disjoint ({3, j} : Finset (Fin 16)) s6.val →
          Disjoint ({3, j} : Finset (Fin 16)) {0, 4} → j = 6 := by
        intro j; fin_cases j <;> decide
      exact f j3 hj3ne d3_3 d3_5 d3_6 d3_0
    subst hj3
    have hv3mask : mask v3 = 72 := by unfold mask; rw [hv3eq]; decide
    apply image_mask_eq_of_subset_card (by rw [hK5]; decide)
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hv0mask ▸ mem_image_of_mem mask hv0
    · exact hv3mask ▸ mem_image_of_mem mask hv3
    · exact (by decide : mask s3 = 6432) ▸ mem_image_of_mem mask h3'
    · exact (by decide : mask s5 = 17026) ▸ mem_image_of_mem mask h5
    · exact (by decide : mask s6 = 41988) ▸ mem_image_of_mem mask h6

private theorem mem_of_mask_mem {S : Finset Vertex} {b : Finset Nat}
    (hb : S.image mask = b) {v : Vertex} (hv : mask v ∈ b) : v ∈ S := by
  rw [← hb] at hv
  obtain ⟨w, hw, eq⟩ := mem_image.mp hv
  exact mask_injective eq ▸ hw

private theorem forced3_of_cover {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K) :
    Forced3 P K := by
  let T := Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3
  have hT2 : T.card = 2 := h.2.1
  obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hp1P : p1 ∈ P := (mem_filter.mp hp1).2.1
  have hp2P : p2 ∈ P := (mem_filter.mp hp2).2.1
  have c1 := three_star_classify h hp1P (mem_filter.mp hp1).2.2
  have c2 := three_star_classify h hp2P (mem_filter.mp hp2).2.2
  rcases c1 with e1 | e1 <;> rcases c2 with e2 | e2
  · exfalso
    have hs2_1 : s2 ∈ K p1 := mem_of_mask_mem e1 (by decide)
    have hs4_1 : s4 ∈ K p1 := mem_of_mask_mem e1 (by decide)
    have hs2_2 : s2 ∈ K p2 := mem_of_mask_mem e2 (by decide)
    have hs4_2 : s4 ∈ K p2 := mem_of_mask_mem e2 (by decide)
    have h24 : s2 ≠ s4 := fun eq => (by decide : s2.val ≠ s4.val) (congrArg Subtype.val eq)
    obtain ⟨_, _, uniq⟩ := (h.2.2.2 s2 s4 h24).1.mp (by decide)
    exact hne ((uniq p1 ⟨hp1P, hs2_1, hs4_1⟩).trans (uniq p2 ⟨hp2P, hs2_2, hs4_2⟩).symm)
  · exact ⟨⟨p1, hp1P, e1⟩, ⟨p2, hp2P, e2⟩⟩
  · exact ⟨⟨p2, hp2P, e2⟩, ⟨p1, hp1P, e1⟩⟩
  · exfalso
    have hs3_1 : s3 ∈ K p1 := mem_of_mask_mem e1 (by decide)
    have hs5_1 : s5 ∈ K p1 := mem_of_mask_mem e1 (by decide)
    have hs3_2 : s3 ∈ K p2 := mem_of_mask_mem e2 (by decide)
    have hs5_2 : s5 ∈ K p2 := mem_of_mask_mem e2 (by decide)
    have h35 : s3 ≠ s5 := fun eq => (by decide : s3.val ≠ s5.val) (congrArg Subtype.val eq)
    obtain ⟨_, _, uniq⟩ := (h.2.2.2 s3 s5 h35).1.mp (by decide)
    exact hne ((uniq p1 ⟨hp1P, hs3_1, hs5_1⟩).trans (uniq p2 ⟨hp2P, hs3_2, hs5_2⟩).symm)

-- ============================================================
-- Part 2: Classification of the unique (S0, S1) clique (8 completions)
-- ============================================================

set_option maxRecDepth 8192 in
private theorem classify_s0_s1 {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K) :
    HasBlock P K {15, 240, 4608, 8448, 17408, 34816} ∨
    HasBlock P K {15, 240, 5120, 8448, 18432, 33280} ∨
    HasBlock P K {15, 240, 5120, 8704, 16640, 34816} ∨
    HasBlock P K {15, 240, 3072, 12288, 16640, 33280} ∨
    HasBlock P K {15, 240, 2560, 5120, 24576, 33024} ∨
    HasBlock P K {15, 240, 2560, 12288, 17408, 33024} ∨
    HasBlock P K {15, 240, 3072, 4608, 24576, 33024} ∨
    HasBlock P K {15, 240, 5120, 8704, 18432, 33024} := by
  have h01ne : s0 ≠ s1 := fun eq => (by decide : s0.val ≠ s1.val) (congrArg Subtype.val eq)
  obtain ⟨p, ⟨hp, hs0, hs1⟩, _⟩ := (h.2.2.2 s0 s1 h01ne).1.mp (by decide)
  have no_third_star (v : Vertex) (hv : v ∈ K p) (hvs : v.val ∈ stars) : v = s0 ∨ v = s1 := by
    by_contra hno
    push Not at hno
    obtain ⟨iv, hiv⟩ := mem_stars_exists hvs
    have d0 : Disjoint (starAt iv) s0.val := hiv ▸ (h.2.2.2 v s0 hno.1).2 p hp hv hs0
    have d1 : Disjoint (starAt iv) s1.val := hiv ▸ (h.2.2.2 v s1 hno.2).2 p hp hv hs1
    have imp : ∀ i : Fin 8, ¬ (Disjoint (starAt i) s0.val ∧ Disjoint (starAt i) s1.val) := by decide
    exact imp iv ⟨d0, d1⟩
  have hstars_eq : ((K p).filter fun v => v.val ∈ stars) = {s0, s1} := by
    ext v
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, hvs⟩; exact no_third_star v hv hvs
    · rintro (rfl | rfl)
      · exact ⟨hs0, by simp [s0, stars]⟩
      · exact ⟨hs1, by simp [s1, stars]⟩
  have hK6 : (K p).card = 6 := by
    have w := h.2.2.1 p hp
    rw [hstars_eq, card_pair h01ne] at w
    omega
  -- Helper: any coordinate i >= 8 is covered by a non-star row {i, j} disjoint from s0 and s1
  have row_at (i : Fin 16) (hi0 : i ∉ s0.val) (hi1 : i ∉ s1.val) :
      ∃ v ∈ K p, ∃ j : Fin 16, j ≠ i ∧ v.val = {i, j} ∧
        Disjoint ({i, j} : Finset (Fin 16)) s0.val ∧
        Disjoint ({i, j} : Finset (Fin 16)) s1.val ∧
        ∀ s ∈ stars, (({i, j} : Finset (Fin 16)) ∩ s).card ≤ 1 := by
    obtain ⟨v, hv, hiv⟩ := covers_coordinate h hp i
    have hv_ns : v.val ∉ stars := by
      intro hvs
      rcases no_third_star v hv hvs with rfl | rfl
      · exact hi0 hiv
      · exact hi1 hiv
    obtain ⟨j, jne, hveq, hgood⟩ := pair_of_mem_row hv_ns hiv
    have d0 : Disjoint ({i, j} : Finset (Fin 16)) s0.val :=
      hveq ▸ (h.2.2.2 v s0 (fun eq => hi0 (eq ▸ hiv))).2 p hp hv hs0
    have d1 : Disjoint ({i, j} : Finset (Fin 16)) s1.val :=
      hveq ▸ (h.2.2.2 v s1 (fun eq => hi1 (eq ▸ hiv))).2 p hp hv hs1
    exact ⟨v, hv, j, jne, hveq, d0, d1, hgood⟩
  obtain ⟨v8, hv8, j8, hj8ne, hv8eq, d8_0, d8_1, g8⟩ := row_at 8 (by decide) (by decide)
  obtain ⟨v9, hv9, j9, hj9ne, hv9eq, d9_0, d9_1, g9⟩ := row_at 9 (by decide) (by decide)
  obtain ⟨v10, hv10, j10, hj10ne, hv10eq, d10_0, d10_1, g10⟩ := row_at 10 (by decide) (by decide)
  have hj8 : j8 = 13 ∨ j8 = 14 ∨ j8 = 15 := by
    have f : ∀ j : Fin 16, j ≠ 8 → Disjoint ({8, j} : Finset (Fin 16)) s0.val →
        Disjoint ({8, j} : Finset (Fin 16)) s1.val →
        (∀ i : Fin 8, (({8, j} : Finset (Fin 16)) ∩ starAt i).card ≤ 1) →
        j = 13 ∨ j = 14 ∨ j = 15 := by intro j; fin_cases j <;> decide
    exact f j8 hj8ne d8_0 d8_1 (forall_stars_to_fin g8)
  have hj9 : j9 = 11 ∨ j9 = 12 ∨ j9 = 13 ∨ j9 = 15 := by
    have f : ∀ j : Fin 16, j ≠ 9 → Disjoint ({9, j} : Finset (Fin 16)) s0.val →
        Disjoint ({9, j} : Finset (Fin 16)) s1.val →
        (∀ i : Fin 8, (({9, j} : Finset (Fin 16)) ∩ starAt i).card ≤ 1) →
        j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 15 := by intro j; fin_cases j <;> decide
    exact f j9 hj9ne d9_0 d9_1 (forall_stars_to_fin g9)
  have hj10 : j10 = 11 ∨ j10 = 12 ∨ j10 = 14 := by
    have f : ∀ j : Fin 16, j ≠ 10 → Disjoint ({10, j} : Finset (Fin 16)) s0.val →
        Disjoint ({10, j} : Finset (Fin 16)) s1.val →
        (∀ i : Fin 8, (({10, j} : Finset (Fin 16)) ∩ starAt i).card ≤ 1) →
        j = 11 ∨ j = 12 ∨ j = 14 := by intro j; fin_cases j <;> decide
    exact f j10 hj10ne d10_0 d10_1 (forall_stars_to_fin g10)
  have ne89 : v8 ≠ v9 := fun eq => by
    have h8in : (8 : Fin 16) ∈ ({9, j9} : Finset (Fin 16)) := hv9eq ▸ eq ▸ (hv8eq ▸ by simp)
    rcases hj9 with rfl | rfl | rfl | rfl <;> exact (by decide : (8 : Fin 16) ∉ ({9, _} : Finset (Fin 16))) h8in
  have ne810 : v8 ≠ v10 := fun eq => by
    have h8in : (8 : Fin 16) ∈ ({10, j10} : Finset (Fin 16)) := hv10eq ▸ eq ▸ (hv8eq ▸ by simp)
    rcases hj10 with rfl | rfl | rfl <;> exact (by decide : (8 : Fin 16) ∉ ({10, _} : Finset (Fin 16))) h8in
  have ne910 : v9 ≠ v10 := fun eq => by
    have h9in : (9 : Fin 16) ∈ ({10, j10} : Finset (Fin 16)) := hv10eq ▸ eq ▸ (hv9eq ▸ by simp)
    rcases hj10 with rfl | rfl | rfl <;> exact (by decide : (9 : Fin 16) ∉ ({10, _} : Finset (Fin 16))) h9in
  have d89 : Disjoint ({8, j8} : Finset (Fin 16)) {9, j9} := by
    simpa only [hv8eq, hv9eq] using (h.2.2.2 v8 v9 ne89).2 p hp hv8 hv9
  have d810 : Disjoint ({8, j8} : Finset (Fin 16)) {10, j10} := by
    simpa only [hv8eq, hv10eq] using (h.2.2.2 v8 v10 ne810).2 p hp hv8 hv10
  have d910 : Disjoint ({9, j9} : Finset (Fin 16)) {10, j10} := by
    simpa only [hv9eq, hv10eq] using (h.2.2.2 v9 v10 ne910).2 p hp hv9 hv10
  -- Helper to close a valid 4th row {a, b} given 3 disjoint rows covering 6 of {8..15}
  have finish (a b : Fin 16) (ha0 : a ∉ s0.val) (ha1 : a ∉ s1.val)
      (ha8 : a ∉ ({8, j8} : Finset (Fin 16))) (ha9 : a ∉ ({9, j9} : Finset (Fin 16)))
      (ha10 : a ∉ ({10, j10} : Finset (Fin 16)))
      (hb : ∀ j : Fin 16, j ≠ a →
        Disjoint ({a, j} : Finset (Fin 16)) s0.val →
        Disjoint ({a, j} : Finset (Fin 16)) s1.val →
        Disjoint ({a, j} : Finset (Fin 16)) {8, j8} →
        Disjoint ({a, j} : Finset (Fin 16)) {9, j9} →
        Disjoint ({a, j} : Finset (Fin 16)) {10, j10} → j = b)
      (T : Finset Nat) (hTcard : T.card = 6)
      (hTsub : T ⊆ {15, 240, code {8, j8}, code {9, j9}, code {10, j10}, code {a, b}}) :
      HasBlock P K T := by
    obtain ⟨va, hva, ja, hjane, hvaeq, da0, da1, _⟩ := row_at a ha0 ha1
    have nea8 : va ≠ v8 := fun eq => ha8 (hv8eq ▸ eq ▸ (hvaeq ▸ by simp))
    have nea9 : va ≠ v9 := fun eq => ha9 (hv9eq ▸ eq ▸ (hvaeq ▸ by simp))
    have nea10 : va ≠ v10 := fun eq => ha10 (hv10eq ▸ eq ▸ (hvaeq ▸ by simp))
    have da8 : Disjoint ({a, ja} : Finset (Fin 16)) {8, j8} := by
      simpa only [hvaeq, hv8eq] using (h.2.2.2 va v8 nea8).2 p hp hva hv8
    have da9 : Disjoint ({a, ja} : Finset (Fin 16)) {9, j9} := by
      simpa only [hvaeq, hv9eq] using (h.2.2.2 va v9 nea9).2 p hp hva hv9
    have da10 : Disjoint ({a, ja} : Finset (Fin 16)) {10, j10} := by
      simpa only [hvaeq, hv10eq] using (h.2.2.2 va v10 nea10).2 p hp hva hv10
    have hja : ja = b := hb ja hjane da0 da1 da8 da9 da10
    subst hja
    refine ⟨p, hp, image_mask_eq_of_subset_card (by rw [hK6, hTcard]) ?_⟩
    intro x hx
    have hx' := hTsub hx
    simp only [mem_insert, mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : mask s0 = 15) ▸ mem_image_of_mem mask hs0
    · exact (by decide : mask s1 = 240) ▸ mem_image_of_mem mask hs1
    · exact (show mask v8 = code {8, j8} by unfold mask; rw [hv8eq]) ▸ mem_image_of_mem mask hv8
    · exact (show mask v9 = code {9, j9} by unfold mask; rw [hv9eq]) ▸ mem_image_of_mem mask hv9
    · exact (show mask v10 = code {10, j10} by unfold mask; rw [hv10eq]) ▸ mem_image_of_mem mask hv10
    · exact (show mask va = code {a, ja} by unfold mask; rw [hvaeq]) ▸ mem_image_of_mem mask hva
  -- Helper to refute an invalid remaining pair {a, b} (when {a, b} shares 2 elements with a star)
  have refute_rem (a : Fin 16) (ha0 : a ∉ s0.val) (ha1 : a ∉ s1.val)
      (ha8 : a ∉ ({8, j8} : Finset (Fin 16))) (ha9 : a ∉ ({9, j9} : Finset (Fin 16)))
      (ha10 : a ∉ ({10, j10} : Finset (Fin 16)))
      (hbad : ∀ j : Fin 16, j ≠ a →
        Disjoint ({a, j} : Finset (Fin 16)) s0.val →
        Disjoint ({a, j} : Finset (Fin 16)) s1.val →
        Disjoint ({a, j} : Finset (Fin 16)) {8, j8} →
        Disjoint ({a, j} : Finset (Fin 16)) {9, j9} →
        Disjoint ({a, j} : Finset (Fin 16)) {10, j10} →
        ¬ ∀ i : Fin 8, (({a, j} : Finset (Fin 16)) ∩ starAt i).card ≤ 1) : False := by
    obtain ⟨va, hva, ja, hjane, hvaeq, da0, da1, ga⟩ := row_at a ha0 ha1
    have nea8 : va ≠ v8 := fun eq => ha8 (hv8eq ▸ eq ▸ (hvaeq ▸ by simp))
    have nea9 : va ≠ v9 := fun eq => ha9 (hv9eq ▸ eq ▸ (hvaeq ▸ by simp))
    have nea10 : va ≠ v10 := fun eq => ha10 (hv10eq ▸ eq ▸ (hvaeq ▸ by simp))
    have da8 : Disjoint ({a, ja} : Finset (Fin 16)) {8, j8} := by
      simpa only [hvaeq, hv8eq] using (h.2.2.2 va v8 nea8).2 p hp hva hv8
    have da9 : Disjoint ({a, ja} : Finset (Fin 16)) {9, j9} := by
      simpa only [hvaeq, hv9eq] using (h.2.2.2 va v9 nea9).2 p hp hva hv9
    have da10 : Disjoint ({a, ja} : Finset (Fin 16)) {10, j10} := by
      simpa only [hvaeq, hv10eq] using (h.2.2.2 va v10 nea10).2 p hp hva hv10
    exact hbad ja hjane da0 da1 da8 da9 da10 (forall_stars_to_fin ga)
  rcases hj8 with rfl | rfl | rfl <;>
    rcases hj9 with rfl | rfl | rfl | rfl <;>
    rcases hj10 with rfl | rfl | rfl
  all_goals first
    | exact ((by decide : ¬ Disjoint ({8, _} : Finset (Fin 16)) {9, _}) d89).elim
    | exact ((by decide : ¬ Disjoint ({8, _} : Finset (Fin 16)) {10, _}) d810).elim
    | exact ((by decide : ¬ Disjoint ({9, _} : Finset (Fin 16)) {10, _}) d910).elim
    | exact Or.inl (finish 11 15 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide) _ (by decide) (by decide))
    | exact Or.inr (Or.inl (finish 11 14 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide) _ (by decide) (by decide)))
    | exact Or.inr (Or.inr (Or.inl (finish 11 15 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide) _ (by decide) (by decide))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (finish 12 13 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide) _ (by decide) (by decide)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finish 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide) _ (by decide) (by decide))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finish 12 13 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide) _ (by decide) (by decide)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finish 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide) _ (by decide) (by decide))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (finish 11 14 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide) _ (by decide) (by decide))))))))
    | (exfalso; exact refute_rem 12 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide))
    | (exfalso; exact refute_rem 11 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide))
    | (exfalso; exact refute_rem 13 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide))
    | (exfalso; exact refute_rem 14 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro j; fin_cases j <;> decide))

-- ============================================================
-- Part 3: Coordinate automorphisms (aut1, aut2) preserving Cover & Forced3
-- ============================================================

private def σ1 : Equiv.Perm (Fin 16) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 * Equiv.swap 6 7 *
    Equiv.swap 9 11 * Equiv.swap 10 12 * Equiv.swap 13 14

private def σ2 : Equiv.Perm (Fin 16) :=
  Equiv.swap 0 7 * Equiv.swap 1 6 * Equiv.swap 2 4 * Equiv.swap 3 5 *
    Equiv.swap 8 15 * Equiv.swap 9 13 * Equiv.swap 11 14

private theorem σ1_stars : ∀ s ∈ stars, s.map σ1.toEmbedding ∈ stars := by
  intro s hs
  obtain ⟨i, rfl⟩ := mem_stars_exists hs
  have h : ∀ i : Fin 8, ∃ j : Fin 8, (starAt i).map σ1.toEmbedding = starAt j := by decide
  obtain ⟨j, hj⟩ := h i
  exact hj ▸ starAt_mem j

private theorem σ1_inv : ∀ i : Fin 16, σ1 (σ1 i) = i := by decide

private theorem σ2_stars : ∀ s ∈ stars, s.map σ2.toEmbedding ∈ stars := by
  intro s hs
  obtain ⟨i, rfl⟩ := mem_stars_exists hs
  have h : ∀ i : Fin 8, ∃ j : Fin 8, (starAt i).map σ2.toEmbedding = starAt j := by decide
  obtain ⟨j, hj⟩ := h i
  exact hj ▸ starAt_mem j

private theorem σ2_inv : ∀ i : Fin 16, σ2 (σ2 i) = i := by decide

private def mapVertex (σ : Equiv.Perm (Fin 16))
    (hstars : ∀ s ∈ stars, s.map σ.toEmbedding ∈ stars)
    (hinv : ∀ i : Fin 16, σ (σ i) = i) : Vertex ≃ Vertex :=
  let f : Vertex → Vertex := fun v =>
    ⟨v.val.map σ.toEmbedding, by
      rcases mem_union.mp v.property with hs | hr
      · exact mem_union.mpr (Or.inl (hstars v.val hs))
      · apply mem_union.mpr; right
        obtain ⟨hcard, hgood⟩ := mem_filter.mp hr
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_map, (mem_powersetCard.mp hcard).2]⟩, ?_⟩
        intro s hs
        have hsinv : s.map σ.toEmbedding ∈ stars := hstars s hs
        have hsub : (v.val.map σ.toEmbedding ∩ s).map σ.toEmbedding ⊆ v.val ∩ s.map σ.toEmbedding := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
          obtain ⟨hy1, hy2⟩ := mem_inter.mp hy
          obtain ⟨z, hz, rfl⟩ := mem_map.mp hy1
          refine mem_inter.mpr ⟨?_, mem_map.mpr ⟨σ z, hy2, rfl⟩⟩
          simpa [hinv z] using hz
        have hle := card_le_card hsub
        rw [card_map] at hle
        exact hle.trans (hgood _ hsinv)⟩
  { toFun := f
    invFun := f
    left_inv := fun v => by
      apply Subtype.ext
      ext x
      simp only [f, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [hinv z] using hz
      · intro hx; exact ⟨σ x, ⟨x, hx, rfl⟩, hinv x⟩
    right_inv := fun v => by
      apply Subtype.ext
      ext x
      simp only [f, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [hinv z] using hz
      · intro hx; exact ⟨σ x, ⟨x, hx, rfl⟩, hinv x⟩ }

private theorem mapVertex_mem_stars (σ : Equiv.Perm (Fin 16))
    (hstars : ∀ s ∈ stars, s.map σ.toEmbedding ∈ stars)
    (hinv : ∀ i : Fin 16, σ (σ i) = i) (v : Vertex) :
    ((mapVertex σ hstars hinv) v).val ∈ stars ↔ v.val ∈ stars := by
  constructor
  · intro hv
    have h2 := hstars _ hv
    have heq : (v.val.map σ.toEmbedding).map σ.toEmbedding = v.val := by
      ext x; simp only [mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa [hinv z] using hz
      · intro hx; exact ⟨σ x, ⟨x, hx, rfl⟩, hinv x⟩
    exact heq ▸ h2
  · intro hv; exact hstars v.val hv

private theorem mapVertex_disjoint (σ : Equiv.Perm (Fin 16))
    (hstars : ∀ s ∈ stars, s.map σ.toEmbedding ∈ stars)
    (hinv : ∀ i : Fin 16, σ (σ i) = i) (x y : Vertex) :
    Disjoint ((mapVertex σ hstars hinv) x).val ((mapVertex σ hstars hinv) y).val ↔
      Disjoint x.val y.val := by
  simp only [mapVertex, Equiv.coe_fn_mk, disjoint_left, mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro h a ha hb
    exact h ⟨a, ha, rfl⟩ ⟨a, hb, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact h ha (σ.injective hab ▸ hb)

private def reindexCliques (σ : Equiv.Perm (Fin 16))
    (hstars : ∀ s ∈ stars, s.map σ.toEmbedding ∈ stars)
    (hinv : ∀ i : Fin 16, σ (σ i) = i) (K : Cliques) : Cliques :=
  fun p => (K p).map (mapVertex σ hstars hinv).toEmbedding

private theorem cover_reindex (σ : Equiv.Perm (Fin 16))
    (hstars : ∀ s ∈ stars, s.map σ.toEmbedding ∈ stars)
    (hinv : ∀ i : Fin 16, σ (σ i) = i) {P : Finset (Fin 111)} {K : Cliques}
    (h : Cover P K) : Cover P (reindexCliques σ hstars hinv K) := by
  let e := mapVertex σ hstars hinv
  have hstar_card (p : Fin 111) :
      ((reindexCliques σ hstars hinv K p).filter fun v => v.val ∈ stars).card =
      ((K p).filter fun v => v.val ∈ stars).card := by
    unfold reindexCliques
    rw [filter_map, card_map]
    congr 1
    ext v
    simp only [mem_filter, Function.comp_apply, Equiv.toEmbedding_apply]
    exact and_congr_right fun _ => mapVertex_mem_stars σ hstars hinv v
  refine ⟨h.1, ?_, ?_, ?_⟩
  · simpa only [hstar_card] using h.2.1
  · intro p hp
    have w := h.2.2.1 p hp
    unfold reindexCliques at *
    rw [card_map, hstar_card p]
    exact w
  · intro x y hxy
    have hxy' : e.symm x ≠ e.symm y := fun eq => hxy (e.symm.injective eq)
    have hmem (p : Fin 111) (z : Vertex) :
        z ∈ reindexCliques σ hstars hinv K p ↔ e.symm z ∈ K p := by
      unfold reindexCliques
      change z ∈ (K p).map e.toEmbedding ↔ e.symm z ∈ K p
      simp only [mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa only [e.symm_apply_apply] using hw
      · intro hw; exact ⟨e.symm z, hw, e.apply_symm_apply z⟩
    have hdisj : Disjoint x.val y.val ↔ Disjoint (e.symm x).val (e.symm y).val := by
      have h0 := mapVertex_disjoint σ hstars hinv (e.symm x) (e.symm y)
      change Disjoint (e (e.symm x)).val (e (e.symm y)).val ↔ Disjoint (e.symm x).val (e.symm y).val at h0
      simpa only [e.apply_symm_apply] using h0
    constructor
    · rw [hdisj]
      simpa only [hmem] using (h.2.2.2 (e.symm x) (e.symm y) hxy').1
    · intro p hp hx hy
      rw [hdisj]
      exact (h.2.2.2 (e.symm x) (e.symm y) hxy').2 p hp ((hmem p x).mp hx) ((hmem p y).mp hy)

private def maskMap (σ : Equiv.Perm (Fin 16)) (n : Nat) : Nat :=
  ∑ i ∈ (Finset.univ.filter fun i : Fin 16 => i.val ∈ n.bitIndices), (2 : Nat) ^ (σ i).val

private theorem mask_mapVertex (σ : Equiv.Perm (Fin 16))
    (hstars : ∀ s ∈ stars, s.map σ.toEmbedding ∈ stars)
    (hinv : ∀ i : Fin 16, σ (σ i) = i) (v : Vertex) :
    mask (mapVertex σ hstars hinv v) = maskMap σ (mask v) := by
  have hbits : (Finset.univ.filter fun i : Fin 16 => i.val ∈ (mask v).bitIndices) = v.val := by
    have hrec : (mask v).bitIndices.toFinset = v.val.image Fin.val := by
      rw [mask, code, ← Finset.sum_image (s := v.val) (g := Fin.val) (f := fun i => 2 ^ i)
        (fun _ _ _ _ h => Fin.ext h)]
      exact Finset.toFinset_bitIndices_sum_two_pow _
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [← List.mem_toFinset, hrec, mem_image]
    constructor
    · rintro ⟨j, hj, hji⟩; exact (Fin.ext hji) ▸ hj
    · intro hi; exact ⟨i, hi, rfl⟩
  unfold maskMap
  rw [hbits]
  change ∑ i ∈ v.val.map σ.toEmbedding, (2 : Nat) ^ i.val = ∑ i ∈ v.val, (2 : Nat) ^ (σ i).val
  rw [Finset.sum_map]
  rfl

private theorem hasBlock_reindex (σ : Equiv.Perm (Fin 16))
    (hstars : ∀ s ∈ stars, s.map σ.toEmbedding ∈ stars)
    (hinv : ∀ i : Fin 16, σ (σ i) = i) {P : Finset (Fin 111)} {K : Cliques}
    {src dst : Finset Nat} (hsrc : HasBlock P K src)
    (heq : src.image (maskMap σ) = dst) :
    HasBlock P (reindexCliques σ hstars hinv K) dst := by
  obtain ⟨p, hp, hKp⟩ := hsrc
  refine ⟨p, hp, ?_⟩
  rw [← heq, ← hKp]
  unfold reindexCliques
  ext n
  simp only [mem_image, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨mask v, ⟨v, hv, rfl⟩, (mask_mapVertex σ hstars hinv v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨mapVertex σ hstars hinv v, ⟨v, hv, rfl⟩, mask_mapVertex σ hstars hinv v⟩

private theorem not_hasBlock_reindex (σ : Equiv.Perm (Fin 16))
    (hstars : ∀ s ∈ stars, s.map σ.toEmbedding ∈ stars)
    (hinv : ∀ i : Fin 16, σ (σ i) = i) {P : Finset (Fin 111)} {K : Cliques}
    {src dst : Finset Nat} (hno : ¬ HasBlock P K src)
    (heq : dst.image (maskMap σ) = src) :
    ¬ HasBlock P (reindexCliques σ hstars hinv K) dst := by
  intro hdst
  apply hno
  have hback := hasBlock_reindex σ hstars hinv hdst heq
  have hKK : reindexCliques σ hstars hinv (reindexCliques σ hstars hinv K) = K := by
    let e := mapVertex σ hstars hinv
    have hinv_e (w : Vertex) : e (e w) = w := e.left_inv w
    funext p
    unfold reindexCliques
    change ((K p).map e.toEmbedding).map e.toEmbedding = K p
    ext v
    simp only [mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      simpa only [hinv_e w] using hw
    · intro hv
      exact ⟨e v, ⟨v, hv, rfl⟩, hinv_e v⟩
  exact hKK ▸ hback

-- ============================================================
-- Public reduction hypotheses and main theorem
-- ============================================================

def H1 : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques),
    Cover P K ∧ Forced3 P K ∧ HasBlock P K {15, 240, 4608, 8448, 17408, 34816}

def H2 : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques),
    Cover P K ∧ Forced3 P K ∧ HasBlock P K {15, 240, 5120, 8448, 18432, 33280}

def H3 : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques),
    Cover P K ∧ Forced3 P K ∧ HasBlock P K {15, 240, 2560, 5120, 24576, 33024}

def H4 : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques),
    Cover P K ∧ Forced3 P K ∧ HasBlock P K {15, 240, 2560, 12288, 17408, 33024}

def H5 : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques),
    Cover P K ∧ Forced3 P K ∧
    HasBlock P K {15, 240, 5120, 8704, 18432, 33024} ∧
    ¬ HasBlock P K {15, 1808, 4224, 8224, 16448, 34816}

def H6 : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques),
    Cover P K ∧ Forced3 P K ∧
    HasBlock P K {15, 240, 5120, 8704, 18432, 33024} ∧
    ¬ HasBlock P K {240, 513, 2056, 4098, 16640, 41988}

def H7 : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques),
    Cover P K ∧ Forced3 P K ∧
    HasBlock P K {15, 240, 5120, 8704, 18432, 33024} ∧
    ¬ HasBlock P K {240, 257, 516, 3072, 8194, 53256}

def H8 : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques),
    Cover P K ∧ Forced3 P K ∧
    HasBlock P K {15, 240, 5120, 8704, 18432, 33024} ∧
    ¬ HasBlock P K {20, 264, 5120, 10305, 17026, 32800}

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → H5 → H6 → H7 → H8 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4 h5 h6 h7 h8
  change ¬ ∃ (P : Finset (Fin 111)) (K : Cliques), Cover P K ∧ ¬ Seeded P K
  rintro ⟨P, K, cov, unseeded⟩
  have f3 : Forced3 P K := forced3_of_cover cov
  rcases classify_s0_s1 cov with b | b | b | b | b | b | b | b
  · exact h1 ⟨P, K, cov, f3, b⟩
  · exact h2 ⟨P, K, cov, f3, b⟩
  · have cov' := cover_reindex σ1 σ1_stars σ1_inv cov
    exact h2 ⟨P, reindexCliques σ1 σ1_stars σ1_inv K, cov', forced3_of_cover cov',
      hasBlock_reindex σ1 σ1_stars σ1_inv b (by decide)⟩
  · have cov' := cover_reindex σ1 σ1_stars σ1_inv cov
    exact h1 ⟨P, reindexCliques σ1 σ1_stars σ1_inv K, cov', forced3_of_cover cov',
      hasBlock_reindex σ1 σ1_stars σ1_inv b (by decide)⟩
  · exact h3 ⟨P, K, cov, f3, b⟩
  · exact h4 ⟨P, K, cov, f3, b⟩
  · have cov' := cover_reindex σ2 σ2_stars σ2_inv cov
    exact h4 ⟨P, reindexCliques σ2 σ2_stars σ2_inv K, cov', forced3_of_cover cov',
      hasBlock_reindex σ2 σ2_stars σ2_inv b (by decide)⟩
  · by_cases h3s : HasBlock P K {15, 1808, 4224, 8224, 16448, 34816}
    · by_cases h4s : HasBlock P K {15, 1088, 6432, 8320, 16400, 33280}
      · by_cases h5s : HasBlock P K {240, 513, 2056, 4098, 16640, 41988}
        · by_cases h6s : HasBlock P K {240, 257, 516, 3072, 8194, 53256}
          · by_cases h7s : HasBlock P K {20, 264, 5120, 10305, 17026, 32800}
            · apply unseeded
              intro s hs
              simp only [seed, mem_insert, mem_singleton] at hs
              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact f3.1
              · exact f3.2
              · exact b
              · exact h3s
              · exact h4s
              · exact h5s
              · exact h6s
              · exact h7s
            · exact h8 ⟨P, K, cov, f3, b, h7s⟩
          · exact h7 ⟨P, K, cov, f3, b, h6s⟩
        · exact h6 ⟨P, K, cov, f3, b, h5s⟩
      · have cov' := cover_reindex σ1 σ1_stars σ1_inv cov
        exact h5 ⟨P, reindexCliques σ1 σ1_stars σ1_inv K, cov', forced3_of_cover cov',
          hasBlock_reindex σ1 σ1_stars σ1_inv b (by decide),
          not_hasBlock_reindex σ1 σ1_stars σ1_inv h4s (by decide)⟩
    · exact h5 ⟨P, K, cov, f3, b, h3s⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
