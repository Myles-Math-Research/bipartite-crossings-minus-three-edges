import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Field.ZMod

/-
  Crossing numbers after deleting three independent edges.
  SPDX-License-Identifier: MIT
  Parts adapted from Bipartite Crossings Minus Two Edges v1.0.0
  (c) 2026 Bipartite Crossings Minus Two Edges contributors.
  See LICENSE and THIRD_PARTY.md. Tournament method after Schaefer and Štefankovič.
  All assertions below concern finite polygonal drawings. The passage from
  topological drawings is a separate argument in the paper.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace M3

abbrev Edge (K : Type) := K × K
abbrev Pair (K : Type) := Edge K × Edge K
abbrev Test (K : Type) := K → K → K → K → K
variable {K : Type} [Field K]

namespace Plane
def labels (r : ℕ) := range (2*r+1)
def full (r s : ℕ) : Finset (Edge ℕ) := labels r ×ˢ labels s
def apart (z : Pair ℕ) := z.1.1 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2
instance (z : Pair ℕ) : Decidable (apart z) := by unfold apart; infer_instance
structure Point where
  x : ℤ
  y : ℤ

structure Seg where
  a : Point
  b : Point

def det (c : Seg) (p : Point) : ℤ :=
  (c.b.x-c.a.x)*(p.y-c.a.y) - (c.b.y-c.a.y)*(p.x-c.a.x)

def straddle (x y : ℤ) := (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)
instance (x y : ℤ) : Decidable (straddle x y) := by unfold straddle; infer_instance

def crosses (c d : Seg) : Prop :=
  straddle (det c d.a) (det c d.b) ∧ straddle (det d c.a) (det d c.b)
instance (c d : Seg) : Decidable (crosses c d) := by unfold crosses; infer_instance

def count (c d : Seg) : ℕ := if crosses c d then 1 else 0

def hitsList (C D : List Seg) : ℕ :=
  (C.map fun c => (D.map fun d => count c d).sum).sum

inductive Path : Point → Point → List Seg → Prop
  | nil (x : Point) : Path x x []
  | step {x y z : Point} {D : List Seg} (ne : x.x ≠ y.x) (tail : Path y z D) :
      Path x z (⟨x,y⟩ :: D)

def Generic (c d : Seg) : Prop :=
  (c.a.x ≠ d.a.x ∧ c.a.x ≠ d.b.x ∧ c.b.x ≠ d.a.x ∧ c.b.x ≠ d.b.x) ∧
  det c d.a ≠ 0 ∧ det c d.b ≠ 0 ∧ det d c.a ≠ 0 ∧ det d c.b ≠ 0

/-- We allow self-intersections and repeated segments. Generic position is
only required between independent edges. Concurrences count pairwise. -/
structure On (r s : ℕ) (E : Finset (Edge ℕ)) where
  left : ℕ → Point
  right : ℕ → Point
  pieces : Edge ℕ → List Seg
  injL : ∀ i ∈ labels r, ∀ k ∈ labels r, i ≠ k → (left i).x ≠ (left k).x
  injR : ∀ p ∈ labels s, ∀ q ∈ labels s, p ≠ q → (right p).x ≠ (right q).x
  disj : ∀ i ∈ labels r, ∀ p ∈ labels s, (left i).x ≠ (right p).x
  path : ∀ e ∈ E, Path (left e.1) (right e.2) (pieces e)
  general : ∀ e ∈ E, ∀ g ∈ E, apart (e,g) →
    ∀ c ∈ pieces e, ∀ d ∈ pieces g, Generic c d

def first (z : Pair ℕ) : Prop :=
  z.1.1 < z.2.1 ∨ (z.1.1 = z.2.1 ∧ z.1.2 < z.2.2)
instance (z : Pair ℕ) : Decidable (first z) := by unfold first; infer_instance

def once (E : Finset (Edge ℕ)) (w : Pair ℕ → ℕ) : ℕ :=
  ∑ z ∈ E ×ˢ E, if first z then w z else 0

def cost (A : Edge ℕ → List Seg) (z : Pair ℕ) : ℕ :=
  if z.1 = z.2 then 0 else hitsList (A z.1) (A z.2)
def bitCost (A : Edge ℕ → List Seg) (z : Pair ℕ) : ℕ :=
  if apart z ∧ hitsList (A z.1) (A z.2) % 2 = 1 then 1 else 0

def onLine (A B : Point) (X Y Z : ℤ) : Prop :=
  (B.x-A.x)*(Y-A.y*Z) - (B.y-A.y)*(X-A.x*Z) = 0


/-- The homogeneous condition forbids concurrence of independent lines. -/
def Clean {r s : ℕ} {E : Finset (Edge ℕ)} (D : On r s E) : Prop :=
  (∀ e ∈ E, D.pieces e = [⟨D.left e.1,D.right e.2⟩]) ∧
  (∀ i ∈ labels r, ∀ p ∈ labels s,
    (∀ j ∈ labels r, i ≠ j → det ⟨D.left i,D.right p⟩ (D.left j) ≠ 0) ∧
    (∀ q ∈ labels s, p ≠ q → det ⟨D.left i,D.right p⟩ (D.right q) ≠ 0)) ∧
  (∀ i ∈ labels r, ∀ j ∈ labels r, ∀ k ∈ labels r, i ≠ j → i ≠ k → j ≠ k →
    ∀ p ∈ labels s, ∀ q ∈ labels s, ∀ z ∈ labels s, p ≠ q → p ≠ z → q ≠ z →
    ∀ X Y Z : ℤ, Z ≠ 0 →
      onLine (D.left i) (D.right p) X Y Z →
      onLine (D.left j) (D.right q) X Y Z →
      ¬onLine (D.left k) (D.right z) X Y Z)

def DeletionClaim : Prop :=
  ∀ r s : ℕ, 2 ≤ r → 2 ≤ s → ∀ H : Finset (Edge ℕ), H ⊆ full r s →
    Set.InjOn Prod.fst (↑H : Set (Edge ℕ)) → H.card ≤ 2*r →
    let E := full r s \ H
    ∀ D : On r s E,
      (r*s-H.card/2)*(r*s-(H.card+1)/2) ≤ once E (bitCost D.pieces) ∧
      once E (bitCost D.pieces) ≤ once E (cost D.pieces)

def ExactClaim : Prop :=
  ∀ r s : ℕ, 2 ≤ r → 2 ≤ s → ∀ H : Finset (Edge ℕ), H ⊆ full r s → H.card = 3 →
    Set.InjOn Prod.fst (↑H : Set (Edge ℕ)) → Set.InjOn Prod.snd (↑H : Set (Edge ℕ)) →
    let E := full r s \ H
    (∀ D : On r s E, (r*s-1)*(r*s-2) ≤ once E (bitCost D.pieces) ∧
      once E (bitCost D.pieces) ≤ once E (cost D.pieces)) ∧
    (∃ D : On r s E, Clean D ∧ once E (bitCost D.pieces) = (r*s-1)*(r*s-2) ∧
      once E (cost D.pieces) = (r*s-1)*(r*s-2))
end Plane

end M3