import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset

/-! Enumerate the pairwise disjoint supports among the first selected points. -/

open Finset

private def support (p : Fin 12) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [1, 4], [2, 3, 4], [0, 5], [2, 5], [3, 5], [4, 5], [1], [2], [3], [4], [5], [], []] : List (List (Fin 6)))[p.val]!).toFinset

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private lemma triples : ∀ p q r : Fin 12, p ≠ q → p ≠ r → q ≠ r →
    Disjoint (support p) (support q) → Disjoint (support p) (support r) →
    Disjoint (support q) (support r) →
    ({p, q, r} : Finset (Fin 12)) = {1, 4, 11} ∨
    ({p, q, r} : Finset (Fin 12)) = {1, 6, 10} ∨
    ({p, q, r} : Finset (Fin 12)) = {2, 3, 11} ∨
    ({p, q, r} : Finset (Fin 12)) = {2, 5, 10} ∨
    ({p, q, r} : Finset (Fin 12)) = {3, 6, 9} ∨
    ({p, q, r} : Finset (Fin 12)) = {4, 5, 9} := by decide

private lemma eq_of_maximal {s t : Finset (Fin 12)}
    (compatible : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (support p) (support q))
    (inside : t ⊆ s)
    (maximal : ∀ p, p ∉ t → ∃ q ∈ t, ¬ Disjoint (support p) (support q)) : s = t := by
  apply Subset.antisymm _ inside
  intro p hp
  by_contra hn
  obtain ⟨q, hq, bad⟩ := maximal p hn
  exact bad (compatible p hp q (inside hq) (fun eq => hn (eq.symm ▸ hq)))

private theorem main : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro s compatible size
  change ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (support p) (support q) at compatible
  obtain ⟨t, inside, ht⟩ := exists_subset_card_eq size
  obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := card_eq_three.mp ht
  have hp : p ∈ s := inside (by simp)
  have hq : q ∈ s := inside (by simp)
  have hr : r ∈ s := inside (by simp)
  rcases triples p q r pq pr qr (compatible p hp q hq pq)
    (compatible p hp r hr pr) (compatible q hq r hr qr) with eq | eq | eq | eq | eq | eq
  all_goals rw [eq] at inside
  · exact Or.inl (eq_of_maximal compatible inside (by decide))
  · exact Or.inr (Or.inl (eq_of_maximal compatible inside (by decide)))
  · exact Or.inr (Or.inr (Or.inl (eq_of_maximal compatible inside (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of_maximal compatible inside (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of_maximal compatible inside (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_of_maximal compatible inside (by decide))))))

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  have checked := main
  exact checked
