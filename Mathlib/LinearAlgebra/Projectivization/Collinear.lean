/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie, Bhavik Mehta
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Subspace

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Independence

/-!
# Collinearity in Projective Space

This file defines collinearity of points in projective space and proves
the uniqueness of the line through two distinct points.

## Main Results

* `Projectivization.IsCollinear`: A family of points in projective space is collinear if there
  exists a submodule of dimension at most 2 containing all points in the family.
* `Projectivization.line_unique`: Given two distinct points in projective space, there is a unique
  line (submodule of dimension 2) containing both points.
* `Projectivization.isCollinear_triple_iff_mem_span_pair`: For `x ≠ y`, the points `x`, `y`, `z` are
  collinear if and only if `z` is in the span of `x` and `y`.
* `Projectivization.IsCollinear.union`: The union of two collinear sets that have at least two
  common points is collinear.

## Tags

Projective space, collinearity, projective geometry
-/

@[expose] public section

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  (M : Submodule K V) (S : Set (Projectivization K V))

namespace Projectivization

/-- If there exists a submodule of dimension at most `2` containing all points in
  `S`, then `S` is collinear. The finite-dimensionality is required so that this notion is
  meaningful even when `V` is infinite-dimensional. -/
def IsCollinear : Prop := ∃ (M : Subspace K V), Module.Finite K M.submodule ∧
  Module.finrank K M.submodule ≤ 2 ∧ S ⊆ M

lemma IsCollinear_iff : IsCollinear S ↔ ∃ (M : Subspace K V), Module.Finite K M.submodule ∧
  Module.finrank K M.submodule ≤ 2 ∧ S ⊆ M := Iff.rfl

lemma IsCollinear_iff_rank :
    IsCollinear S ↔
      ∃ (M : Subspace K V), Module.rank K M.submodule ≤ 2 ∧ S ⊆ M := by
  rw [IsCollinear_iff]
  refine ⟨fun ⟨M, hM1, hM2, hM3⟩ ↦ ⟨M, ?_, hM3⟩, fun ⟨M, hM1, hM2⟩ ↦ ⟨M, ?_, ?_, hM2⟩⟩
  · exact FiniteDimensional.finrank_le_iff_rank_le (K := K) (V := M.submodule) (n := 2)|>.1 hM2
  · exact Module.rank_lt_aleph0_iff.1 (hM1.trans_lt (by simp))
  · exact Module.finrank_le_of_rank_le hM1

@[simp]
lemma isCollinear_empty : IsCollinear (∅ : Set (Projectivization K V)) := by
  rw [IsCollinear_iff_rank]
  use ⊥
  rw [map_bot]
  simp

open scoped LinearAlgebra.Projectivization

lemma isCollinear_subset (s t : Set (ℙ K V)) (hst : s ⊆ t) (h : IsCollinear t) : IsCollinear s := by
  obtain ⟨M, hMfin, hM1, hM2⟩ := h
  exact ⟨M, hMfin, hM1, hst.trans hM2⟩

@[simp]
lemma isCollinear_singleton' (a : ℙ K V) : IsCollinear {a} := by
  induction a using ind with | h v hv =>
  refine ⟨(Submodule.span K {v}).projectivization, ?_, ?_, ?_⟩
  · rw [Subspace.submodule.apply_symm_apply]
    exact Module.Finite.span_of_finite _ (Set.toFinite _)
  · rw [Subspace.submodule.apply_symm_apply, finrank_span_singleton hv]
    omega
  · simp [Submodule.mem_span_of_mem]

lemma isCollinear_subsingleton (hS : S.Subsingleton) :
    IsCollinear S := by
  obtain hS' | ⟨x, hx⟩ := hS.eq_empty_or_singleton <;> simp_all

lemma isCollinear_pair (a b : ℙ K V) : IsCollinear {a, b} := by
  if h : a = b then simp [h] else
  induction a using Projectivization.ind with | h v hv =>
  induction b using Projectivization.ind with | h w hw =>
  rw [← ne_eq, ← independent_pair_iff_ne, independent_mk_iff_LinearIndependent] at h
  refine ⟨(Submodule.span K {v, w}).projectivization, ?_, ?_, fun s hs ↦ hs.casesOn ?_ ?_⟩
  · rw [Subspace.submodule.apply_symm_apply]
    exact Module.Finite.span_of_finite _ (Set.toFinite _)
  · rw [Subspace.submodule.apply_symm_apply, ← Matrix.range_cons_cons_empty v w ![]]
    simp [finrank_span_eq_card h]
  all_goals rintro rfl; simp [Submodule.mem_span_of_mem]

lemma isCollinear_of_card_eq_two (hS : S.ncard = 2) : IsCollinear S := by
  obtain ⟨x, y, _, rfl⟩ := Set.ncard_eq_two.1 hS
  exact isCollinear_pair x y

lemma line_unique' {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (huv : LinearIndependent K ![u, v])
    (p : Submodule K V) (hp1 : Module.finrank K p = 2)
    (hp2 : mk K u hu ∈ p.projectivization) (hp3 : mk K v hv ∈ p.projectivization) :
    p = Submodule.span K {u, v} := by
  have h1 : Submodule.span K {u, v} ≤ p := by
    refine Submodule.span_le.2 fun x hx ↦ ?_
    simp only [Submodule.mk_mem_projectivization_iff] at hp2 hp3
    refine hx.casesOn ?_ ?_ <;> simp_all
  have : Module.Finite K p := Module.finite_of_finrank_eq_succ hp1
  refine Submodule.eq_of_le_of_finrank_eq h1 ?_ |>.symm
  rw [hp1, ← Matrix.range_cons_cons_empty _ _ ![]]
  simp [finrank_span_eq_card huv]

lemma line_unique {x y : ℙ K V} (hxy : x ≠ y) (p q : Submodule K V) (hp1 : Module.finrank K p = 2)
    (hq1 : Module.finrank K q = 2) (hp2 : x ∈ p.projectivization) (hp3 : y ∈ p.projectivization)
    (hq2 : x ∈ q.projectivization) (hq3 : y ∈ q.projectivization) : p = q := by
  induction x using ind with | h v hv =>
  induction y using ind with | h w hw =>
  rw [← independent_pair_iff_ne, independent_mk_iff_LinearIndependent] at hxy
  rw [line_unique' hv hw hxy p hp1 hp2 hp3, line_unique' hv hw hxy q hq1 hq2 hq3]

variable {S}

@[simp]
lemma isCollinear_span : IsCollinear (Subspace.span S : Set (ℙ K V)) ↔ IsCollinear S :=
  ⟨isCollinear_subset _ _ (Subspace.subset_span S), fun ⟨M, hfin, hM, hSM⟩ ↦
    ⟨M, hfin, hM, Subspace.span_le_subspace_iff.2 hSM⟩⟩

lemma IsCollinear.mem_span_of_mem_of_ne (hS : IsCollinear S) {x y z : ℙ K V}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) : z ∈ Subspace.span {x, y} := by
  obtain ⟨M, hfin, hM, hSM⟩ := hS
  have hle : Subspace.span {x, y} ≤ M :=
    Subspace.span_le_subspace_iff.2 (Set.pair_subset (hSM hx) (hSM hy))
  have hlt : Subspace.span {x} < Subspace.span {x, y} :=
    lt_of_le_of_ne (Subspace.span_le_span (by simp)) fun h ↦ hxy.symm <|
      Subspace.mem_span_singleton.1 (h ▸ Subspace.subset_span _ (by simp))
  have := Submodule.finiteDimensional_of_le (Subspace.submodule.monotone hle)
  have hrank := Submodule.finrank_lt_finrank_of_lt (Subspace.submodule.strictMono hlt)
  rw [Subspace.submodule_span, iSup_singleton, finrank_submodule] at hrank
  suffices Subspace.span {x, y} = M from this ▸ hSM hz
  exact Subspace.submodule.injective <|
    Submodule.eq_of_le_of_finrank_le (Subspace.submodule.monotone hle) (hM.trans hrank)

lemma isCollinear_triple_iff_mem_span_pair {x y z : ℙ K V} (hxy : x ≠ y) :
    IsCollinear {x, y, z} ↔ z ∈ Subspace.span {x, y} := by
  refine ⟨fun h ↦ h.mem_span_of_mem_of_ne (by simp) (by simp) (by simp) hxy, fun h ↦
    isCollinear_subset _ _ ?_ (isCollinear_span.2 (isCollinear_pair x y))⟩
  simp [Set.insert_subset_iff, h, Subspace.subset_span {x, y} _]

lemma IsCollinear.union {T : Set (ℙ K V)} (hS : IsCollinear S) (hT : IsCollinear T)
    (h : (S ∩ T).Nontrivial) : IsCollinear (S ∪ T) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  refine isCollinear_subset _ _ (Set.union_subset (fun _ hz ↦ ?_) fun _ hz ↦ ?_)
    (isCollinear_span.2 (isCollinear_pair x y))
  · exact hS.mem_span_of_mem_of_ne hx.1 hy.1 hz hxy
  · exact hT.mem_span_of_mem_of_ne hx.2 hy.2 hz hxy

end Projectivization
