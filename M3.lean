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

/-- Polynomial functions of degree strictly less than n, by Horner expansion. -/
def Low : ℕ → (K → K) → Prop
  | 0, f => ∀ x, f x = 0
  | n+1, f => ∃ a : K, ∃ g : K → K, Low n g ∧ ∀ x, f x = a + x * g x

structure Two (s : ℕ) (F : K → K → K) : Prop where
  left : ∀ v, Low s (fun u => F u v)
  right : ∀ u, Low s (fun v => F u v)

structure Box (r s : ℕ) (P : Test K) : Prop where
  x : ∀ u y v, Low r (fun x => P x u y v)
  u : ∀ x y v, Low s (fun u => P x u y v)
  y : ∀ x u v, Low r (fun y => P x u y v)
  v : ∀ x u y, Low s (fun v => P x u y v)

def atPair (P : Test K) (e : Pair K) : K := P e.1.1 e.1.2 e.2.1 e.2.2

variable [DecidableEq K]
def wt (a b : K → K) (R : Test K) (x u y v : K) :=
  a x * a y * b u * b v * R x u y v

/-- Schaefer–Štefankovič (47) for the completed array. -/
def Cycle (r s : ℕ) (A B : Finset K) (a b : K → K) (R : Test K) : Prop :=
  ∀ H : Test K, Box (2*r) (2*s) H →
    ∑ x ∈ A, ∑ y ∈ A, ∑ u ∈ B, ∑ v ∈ B,
      wt a b R x u y v * H x u y v = 0

section Polynomials
variable {n m : ℕ} {f g : K → K}
omit [DecidableEq K] in
lemma Low.zero (n : ℕ) : Low n (fun _ : K => (0 : K)) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact ⟨0, _, ih, by simp⟩

omit [DecidableEq K] in
lemma Low.const (hn : 0 < n) (c : K) : Low n (fun _ : K => c) := by
  cases n with
  | zero => omega
  | succ n => exact ⟨c, _, Low.zero n, by simp⟩

omit [DecidableEq K] in
lemma Low.mono (h : Low n f) (e : n ≤ m) : Low m f := by
  induction n generalizing m f with
  | zero =>
    have : f = fun _ => 0 := funext h
    rw [this]
    exact Low.zero _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨c,g,hg,hf⟩ := h
      exact ⟨c,g,ih hg (by omega),hf⟩

omit [DecidableEq K] in
lemma Low.add (h : Low n f) (k : Low n g) : Low n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact fun x => by dsimp only; rw [h x, k x, add_zero]
  | succ n ih =>
    obtain ⟨a,F,hF,hf⟩ := h
    obtain ⟨b,G,hG,hg⟩ := k
    exact ⟨a+b,_,ih hF hG,fun x => by dsimp only; rw [hf,hg]; ring⟩

omit [DecidableEq K] in
lemma Low.scale (h : Low n f) (c : K) : Low n (fun x => c * f x) := by
  induction n generalizing f with
  | zero => exact fun x => by dsimp only; rw [h x, mul_zero]
  | succ n ih =>
    obtain ⟨a,F,hF,hf⟩ := h
    exact ⟨c*a,_,ih hF,fun x => by dsimp only; rw [hf]; ring⟩

omit [DecidableEq K] in
lemma Low.rscale (h : Low n f) (c : K) : Low n (fun x => f x * c) := by
  simpa only [mul_comm c] using h.scale c

omit [DecidableEq K] in
lemma Low.sub (h : Low n f) (k : Low n g) : Low n (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (k.scale (-1))

omit [DecidableEq K] in
lemma Low.mulX (h : Low n f) : Low (n+1) (fun x => x*f x) :=
  ⟨0,f,h,by simp⟩

omit [DecidableEq K] in
lemma Low.linear (h : Low n f) (c : K) : Low (n+1) (fun x => (x-c)*f x) := by
  simpa only [sub_mul] using h.mulX.sub ((h.scale c).mono (Nat.le_succ _))

omit [DecidableEq K] in
lemma Low.linear' (h : Low n f) (c : K) : Low (n+1) (fun x => (c-x)*f x) := by
  simpa only [sub_mul] using ((h.scale c).mono (Nat.le_succ _)).sub h.mulX

omit [DecidableEq K] in
lemma Low.mul {d : ℕ} (h : Low n f) (k : Low m g) (e : n+m ≤ d+1) :
    Low d (fun x => f x*g x) := by
  induction n generalizing f d with
  | zero =>
    have : f = fun _ => 0 := funext h
    rw [this]; simp only [zero_mul]; exact Low.zero _
  | succ n ih =>
    obtain ⟨a,F,hF,hf⟩ := h
    cases d with
    | zero =>
      have h0 : m = 0 := by omega
      subst m
      exact fun x => by dsimp only; rw [k x, mul_zero]
    | succ d =>
      have hh := ((k.scale a).mono (show m ≤ d+1 by omega)).add (ih hF (d:=d) (by omega)).mulX
      convert hh using 1
      funext x
      rw [hf]
      ring

omit [DecidableEq K] in
lemma Low.sum {ι : Type} (S : Finset ι) (p : ι → K → K)
    (h : ∀ i ∈ S, Low n (p i)) : Low n (fun x => ∑ i ∈ S, p i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Low.zero _
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

omit [DecidableEq K] in
lemma Low.factor (h : Low (n+1) f) (z : K) :
    ∃ g, Low n g ∧ ∀ x, f x = f z + (x-z)*g x := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a,F,hF,hf⟩ := h
    refine ⟨_, Low.zero 0, fun x => ?_⟩
    rw [hf,hf,hF x,hF z]
    ring
  | succ n ih =>
    obtain ⟨a,F,hF,hf⟩ := h
    obtain ⟨q,hq,eq⟩ := ih hF
    refine ⟨_, hF.add ((hq.scale z).mono (Nat.le_succ _)), fun x => ?_⟩
    rw [hf,hf,eq x]
    ring

lemma Low.roots (h : Low n f) (S : Finset K) (hn : n ≤ S.card)
    (hz : ∀ z ∈ S, f z = 0) : ∀ x, f x = 0 := by
  induction n generalizing f S with
  | zero => exact h
  | succ n ih =>
    obtain ⟨z,hzS⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨q,hq,eq⟩ := h.factor z
    have aux : ∀ x, q x = 0 := by
      apply ih hq (S.erase z)
      · rw [card_erase_of_mem hzS]; omega
      intro x hx
      obtain ⟨hxz,hxS⟩ := mem_erase.mp hx
      have t := eq x
      rw [hz x hxS,hz z hzS,zero_add] at t
      exact (mul_eq_zero.mp t.symm).resolve_left (sub_ne_zero.mpr hxz)
    intro x
    rw [eq,hz z hzS,aux,mul_zero,add_zero]

lemma Low.agree (h : Low n f) (k : Low n g) (S : Finset K) (hn : n ≤ S.card)
    (hz : ∀ z ∈ S, f z = g z) : ∀ x, f x = g x :=
  fun x => sub_eq_zero.mp ((h.sub k).roots S hn (fun z hz' => sub_eq_zero.mpr (hz z hz')) x)

def vanish (S : Finset K) (x : K) := ∏ t ∈ S, (x-t)

lemma vanish_low (S : Finset K) : Low (S.card+1) (vanish S) := by
  induction S using Finset.induction_on with
  | empty => simp only [show vanish (∅ : Finset K) = fun _ => 1 by ext; simp [vanish]]
             exact Low.const (by simp) _
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha, show vanish (insert a S) = fun x => (x-a)*vanish S x by
      ext; simp [vanish,ha]]
    exact ih.linear a

omit [DecidableEq K] in
lemma vanish_zero {S : Finset K} {x : K} : vanish S x = 0 ↔ x ∈ S := by
  simp [vanish, Finset.prod_eq_zero_iff, sub_eq_zero]

def lag (S : Finset K) (t x : K) := (vanish (S.erase t) t)⁻¹ * vanish (S.erase t) x

lemma lag_low {S : Finset K} {t : K} (ht : t ∈ S) : Low S.card (lag S t) := by
  apply ((vanish_low (S.erase t)).scale _).mono
  rw [card_erase_of_mem ht]
  have := card_pos.mpr ⟨_,ht⟩
  omega

lemma lag_eval {S : Finset K} {t x : K} (hx : x ∈ S) :
    lag S t x = if t = x then 1 else 0 := by
  by_cases e : t = x
  · subst t
    simp [lag, inv_mul_cancel₀ (show vanish (S.erase x) x ≠ 0 by simp [vanish_zero])]
  · rw [if_neg e,lag,vanish_zero.mpr (mem_erase.mpr ⟨Ne.symm e,hx⟩),mul_zero]

lemma Low.interp (h : Low n f) (S : Finset K) (hn : n = S.card) (x : K) :
    f x = ∑ t ∈ S, lag S t x * f t := by
  subst n
  refine h.agree (Low.sum S (fun t z => lag S t z * f t)
    (fun t ht => (lag_low ht).rscale _)) S le_rfl ?_ x
  intro z hz
  simp [lag_eval hz,hz]

end Polynomials

section Division
variable {r s : ℕ} {P : Test K} {A : Finset K}

lemma Box.diagonal (h : Box r s P) (S : Finset K) (hS : S.card = r) (u v : K) :
    Low (r+r-1) (fun x => P x u x v) := by
  have L := Low.sum (n:=r+r-1) S (fun t x => lag S t x * P t u x v)
    (fun t ht => (lag_low ht).mul (h.y t u v) (by omega))
  have e : (fun x => P x u x v) = fun x => ∑ t ∈ S, lag S t x * P t u x v :=
    funext fun x => (h.x u x v).interp S hS.symm x
  rw [e]
  exact L

/-- Interpolating away from the diagonal avoids any division by zero in the proof. -/
def quotient (X Y : Finset K) (P : Test K) : Test K :=
  fun x u y v => ∑ i ∈ X, ∑ k ∈ Y,
    lag X i x * lag Y k y * (P i u k v / (i-k))

lemma quotient_box (h : Box (r+1) s P) {X Y : Finset K}
    (hX : X.card = r) (hY : Y.card = r) :
    Box r s (quotient X Y P) := by
  constructor
  · intro u y v
    exact Low.sum X (fun i x => ∑ k ∈ Y, lag X i x * lag Y k y * (P i u k v / (i-k)))
      (fun i hi => Low.sum Y (fun k x => lag X i x * lag Y k y * (P i u k v / (i-k)))
        (fun k _ => (((lag_low hi).rscale _).rscale _).mono hX.le))
  · intro x y v
    unfold quotient
    simp only [div_eq_mul_inv]
    exact Low.sum X (fun i u => ∑ k ∈ Y, lag X i x * lag Y k y * (P i u k v * (i-k)⁻¹))
      (fun i _ => Low.sum Y (fun k u => lag X i x * lag Y k y * (P i u k v * (i-k)⁻¹))
        (fun k _ => ((h.u i k v).rscale _).scale _))
  · intro x u v
    exact Low.sum X (fun i y => ∑ k ∈ Y, lag X i x * lag Y k y * (P i u k v / (i-k)))
      (fun i _ => Low.sum Y (fun k y => lag X i x * lag Y k y * (P i u k v / (i-k)))
        (fun k hk => (((lag_low hk).scale _).rscale _).mono hY.le))
  · intro x u y
    unfold quotient
    simp only [div_eq_mul_inv]
    exact Low.sum X (fun i v => ∑ k ∈ Y, lag X i x * lag Y k y * (P i u k v * (i-k)⁻¹))
      (fun i _ => Low.sum Y (fun k v => lag X i x * lag Y k y * (P i u k v * (i-k)⁻¹))
        (fun k _ => ((h.v i u k).rscale _).scale _))

lemma quotient_node {X Y : Finset K} {i k : K}
    (hi : i ∈ X) (hk : k ∈ Y) (P : Test K) (u v : K) :
    quotient X Y P i u k v = P i u k v / (i-k) := by
  simp [quotient,lag_eval hi,lag_eval hk,hi,hk,ite_mul,mul_ite]

lemma divide (h : Box (r+1) s P) (hA : 2*r+1 ≤ A.card)
    (d : ∀ x u v, P x u x v = 0) :
    ∃ Q : Test K, Box r s Q ∧ ∀ x u y v, P x u y v = (x-y)*Q x u y v := by
  obtain ⟨X,hXA,hX⟩ := exists_subset_card_eq (show r ≤ A.card by omega)
  have hAX : r+1 ≤ (A \ X).card := by rw [card_sdiff_of_subset hXA]; omega
  obtain ⟨Y,hYA,hY⟩ := exists_subset_card_eq (show r ≤ (A \ X).card by omega)
  let Q := quotient X Y P
  have hQ : Box r s Q := quotient_box h hX hY
  refine ⟨Q,hQ,?_⟩
  intro x u y v
  have first (i : K) (hi : i ∈ X) : ∀ z, P i u z v = (i-z)*Q i u z v := by
    have hiY : i ∉ Y := fun hy => (mem_sdiff.mp (hYA hy)).2 hi
    apply (h.y i u v).agree ((hQ.y i u v).linear' i) (insert i Y)
    · rw [card_insert_of_notMem hiY,hY]
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · simp [d]
    have hne : i ≠ k := fun e => hiY (e.symm ▸ hk)
    dsimp [Q]
    rw [quotient_node hi hk]
    exact (mul_div_cancel₀ _ (sub_ne_zero.mpr hne)).symm
  have second (k : K) (hk : k ∈ A \ X) : ∀ z, P z u k v = (z-k)*Q z u k v := by
    apply (h.x u k v).agree ((hQ.x u k v).linear k) (insert k X)
    · rw [card_insert_of_notMem (mem_sdiff.mp hk).2,hX]
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simp [d]
    exact first i hi k
  exact (h.y x u v).agree ((hQ.y x u v).linear' x) (A \ X) hAX
    (fun k hk => second k hk x) y

end Division

variable {r s : ℕ} {A B : Finset K}
  {a b : K → K} {R P Q : Test K}
/-! ## From Lagrange weights and the vertex terms to the four-variable identity -/

def bary (S : Finset K) (t : K) := (vanish (S.erase t) t)⁻¹

lemma bary_ne (S : Finset K) (t : K) : bary S t ≠ 0 := by
  simp [bary,vanish_zero]

lemma bary_relation {S : Finset K} {t x : K} (ht : t ∈ S) (hx : x ∈ S) (ne : t ≠ x) :
    bary S x * lag (S.erase x) t x = -bary S t := by
  let U := (S.erase x).erase t
  have hv : vanish (S.erase x) x = (x-t)*vanish U x := by
    have hm : t ∈ S.erase x := mem_erase.mpr ⟨ne,ht⟩
    exact (mul_prod_erase (S.erase x) (fun z => x-z) hm).symm
  have ht' : vanish (S.erase t) t = (t-x)*vanish U t := by
    dsimp [U]
    rw [erase_right_comm]
    exact (mul_prod_erase (S.erase t) (fun z => t-z) (mem_erase.mpr ⟨Ne.symm ne,hx⟩)).symm
  have hU : vanish U x ≠ 0 := by simp [vanish_zero,U]
  have hV : vanish U t ≠ 0 := by simp [vanish_zero,U]
  have hxt : x-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  unfold bary lag
  rw [hv,ht',show t-x = -(x-t) by ring]
  change ((x-t)*vanish U x)⁻¹ * ((vanish U t)⁻¹ * vanish U x) = -(-(x-t)*vanish U t)⁻¹
  field_simp

lemma moment {S : Finset K} {n : ℕ} {p : K → K} (hc : S.card = n+1) (h : Low n p) :
    ∑ t ∈ S, bary S t * p t = 0 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have e := h.interp (S.erase x) (by rw [card_erase_of_mem hx,hc];omega) x
  have hi : bary S x * p x = -(∑ t ∈ S.erase x, bary S t * p t) := by
    rw [e, mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro t ht
    obtain ⟨ne,hm⟩ := mem_erase.mp ht
    rw [← mul_assoc,bary_relation hm hx ne,neg_mul]
  rw [← add_sum_erase _ _ hx,hi,neg_add_cancel]

/-- Each summand forgets one endpoint. Equivalently, the rectangle pairings vanish. -/
def VertexTerms (A B : Finset K) (R : Test K) : Prop :=
  ∃ X U Y V : K → K → K → K, ∀ x ∈ A, ∀ u ∈ B, ∀ y ∈ A, ∀ v ∈ B,
    R x u y v = X u y v + U x y v + Y x u v + V x u y

theorem vertex_cycle (ha : A.card = 2*r+1) (hb : B.card = 2*s+1)
    (hv : VertexTerms A B R) : Cycle r s A B (bary A) (bary B) R := by
  obtain ⟨X,U,Y,V,e⟩ := hv
  intro H h
  let T (P : Test K) := ∑ x ∈ A, ∑ y ∈ A, ∑ u ∈ B, ∑ v ∈ B, P x u y v
  have ex : T (fun x u y v => bary A y * bary B u * bary B v * X u y v *
      (bary A x * H x u y v)) = 0 := by
    dsimp [T]
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun u _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun v _ => ?_
    rw [← mul_sum,moment ha (h.x u y v),mul_zero]
  have eu : T (fun x u y v => bary A x * bary A y * bary B v * U x y v *
      (bary B u * H x u y v)) = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun v _ => ?_
    rw [← mul_sum,moment hb (h.u x y v),mul_zero]
  have ey : T (fun x u y v => bary A x * bary B u * bary B v * Y x u v *
      (bary A y * H x u y v)) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun u _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun v _ => ?_
    rw [← mul_sum,moment ha (h.y x u v),mul_zero]
  have ev : T (fun x u y v => bary A x * bary A y * bary B u * V x u y *
      (bary B v * H x u y v)) = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun u _ => ?_
    rw [← mul_sum,moment hb (h.v x u y),mul_zero]
  have mix := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ex eu) ey) ev
  simp only [T,← sum_add_distrib,add_zero] at mix
  refine Eq.trans ?_ mix
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
    sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  unfold wt
  rw [e x hx u hu y hy v hv]
  ring

/-! ## A short proof of the square tournament test
The derivations are an explicit field hypothesis. For the application use formal
partial derivatives in independent indeterminates over the two-element field.
-/

class Binary (K : Type) [Field K] : Prop where
  twice : ∀ x : K, x + x = 0

structure Diff (K : Type) [Field K] where
  d : K → K
  add : ∀ x y, d (x+y) = d x + d y
  mul : ∀ x y, d (x*y) = d x*y + x*d y

structure Frame (S : Finset K) where
  delta : K → Diff K
  coord : ∀ i ∈ S, ∀ j ∈ S, (delta i).d j = if i = j then 1 else 0

section Differential
variable [Binary K]
omit [DecidableEq K] in
lemma minus (x : K) : -x = x := neg_eq_of_add_eq_zero_right (Binary.twice x)

omit [DecidableEq K] in
lemma plus (x y : K) : x - y = x + y := by rw [sub_eq_add_neg,minus]

omit [DecidableEq K] in
lemma add_sq_two (x y : K) : (x+y)^2 = x^2 + y^2 := by
  calc
    _ = x^2 + y^2 + (x*y+x*y) := by ring
    _ = _ := by rw [Binary.twice,add_zero]

omit [DecidableEq K] in
lemma sum_sq_two {ι : Type} (S : Finset ι) (h : ι → K) :
    (∑ x ∈ S, h x)^2 = ∑ x ∈ S, (h x)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih => rw [sum_insert hx,sum_insert hx,add_sq_two,ih]

namespace Diff
variable (d : Diff K)

omit [DecidableEq K] in
lemma zero : d.d 0 = 0 := by
  have := d.add 0 0
  rw [zero_add,Binary.twice] at this
  exact this

omit [DecidableEq K] in
lemma one : d.d 1 = 0 := by
  have := d.mul 1 1
  rw [one_mul,one_mul,mul_one,Binary.twice] at this
  exact this

omit [DecidableEq K] in
lemma bit {x : K} (h : x = 0 ∨ x = 1) : d.d x = 0 := by
  rcases h with rfl|rfl
  · exact d.zero
  exact d.one

omit [DecidableEq K] in
lemma sq (x : K) : d.d (x^2) = 0 := by
  rw [pow_two,d.mul,mul_comm (d.d x),Binary.twice]

omit [DecidableEq K] in
lemma sum {ι : Type} (S : Finset ι) (h : ι → K) :
    d.d (∑ x ∈ S, h x) = ∑ x ∈ S, d.d (h x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [d.zero]
  | @insert x S hx ih => rw [sum_insert hx,sum_insert hx,d.add,ih]

omit [DecidableEq K] in
lemma const_prod {ι : Type} (S : Finset ι) (f : ι → K)
    (h : ∀ x ∈ S, d.d (f x) = 0) : d.d (∏ x ∈ S, f x) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [d.one]
  | @insert x S hx ih =>
    rw [prod_insert hx,d.mul,h x (mem_insert_self ..),ih (fun t ht => h t (mem_insert_of_mem ht))]
    simp

omit [DecidableEq K] in
lemma inv {x : K} (hx : x ≠ 0) : d.d x⁻¹ = x⁻¹ * x⁻¹ * d.d x := by
  have h := d.mul x x⁻¹
  rw [mul_inv_cancel₀ hx,d.one] at h
  have he : x * d.d x⁻¹ = d.d x * x⁻¹ := by
    have t := neg_eq_of_add_eq_zero_right h.symm
    rw [minus] at t
    exact t.symm
  rw [← inv_mul_cancel_left₀ hx (d.d x⁻¹),he]
  ring

end Diff

namespace Frame
variable (J : Frame B)

include J in
lemma off {x t : K} (hx : x ∈ B) (ht : t ∈ B) (hne : t ≠ x) :
    (J.delta t).d (bary B x) = bary B x / (x-t) := by
  let U := (B.erase x).erase t
  have e : vanish (B.erase x) x = (x-t)*vanish U x :=
    (mul_prod_erase _ (fun i => x-i) (mem_erase.mpr ⟨hne,ht⟩)).symm
  have c : (J.delta t).d (vanish U x) = 0 := by
    apply Diff.const_prod
    intro y hy
    obtain ⟨yt,ym⟩ := mem_erase.mp hy
    rw [plus,(J.delta t).add,J.coord t ht x hx,J.coord t ht y (mem_erase.mp ym).2,
      if_neg hne,if_neg (Ne.symm yt),add_zero]
  have l : (J.delta t).d (x-t) = 1 := by
    rw [plus,(J.delta t).add,J.coord t ht x hx,J.coord t ht t ht,if_neg hne,if_pos rfl,zero_add]
  have nu : vanish U x ≠ 0 := by simp [vanish_zero,U]
  have nx := sub_ne_zero.mpr (Ne.symm hne)
  unfold bary
  rw [e,(J.delta t).inv (mul_ne_zero nx nu),(J.delta t).mul,c,l]
  field_simp
  simp

include J in
lemma cross {x t : K} (hx : x ∈ B) (ht : t ∈ B) :
    bary B t * (J.delta t).d (bary B x) = bary B x * (J.delta x).d (bary B t) := by
  by_cases e : t = x
  · subst t; rfl
  rw [J.off hx ht e,J.off ht hx (Ne.symm e),plus,plus,add_comm x t]
  ring

def along (J : Frame B) (H : K → K) : Diff K where
  d w := ∑ t ∈ B, bary B t * H t * (J.delta t).d w
  add x y := by simp only [Diff.add,mul_add,sum_add_distrib]
  mul x y := by
    simp only [Diff.mul,mul_add,sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by ring

omit [Binary K] in
include J in
lemma at_node (H : K → K) {i : K} (hi : i ∈ B) :
    (J.along H).d i = bary B i * H i := by
  dsimp [along]
  rw [sum_eq_single_of_mem i hi]
  · rw [J.coord i hi i hi,if_pos rfl,mul_one]
  intro j hj ne
  rw [J.coord j hj i hi,if_neg ne,mul_zero]

include J in
lemma at_weight {H : K → K} (m : ∑ t ∈ B, bary B t * H t = 0)
    {i : K} (hi : i ∈ B) :
    (J.along H).d (bary B i) = bary B i * ∑ t ∈ B, bary B t * (J.delta i).d (H t) := by
  have em := congrArg (J.delta i).d m
  rw [Diff.sum,Diff.zero] at em
  simp only [Diff.mul,sum_add_distrib] at em
  have ef := neg_eq_of_add_eq_zero_right em
  rw [minus] at ef
  rw [← ef,Finset.mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have h := J.cross hi ht
  calc
    _ = H t * (bary B t * (J.delta t).d (bary B i)) := by ring
    _ = _ := by rw [h];ring

include J in
lemma even_weight (hb : B.card = 2*s+1) {p : K → K}
    (hp : Low s p) {i : K} (hi : i ∈ B) :
    (J.along (fun x => p x ^ 2)).d (bary B i) = 0 := by
  have h : Low (2*s) (fun x => p x ^ 2) := by
    simp only [pow_two]; exact hp.mul hp (by omega)
  rw [J.at_weight (moment hb h) hi]
  simp [Diff.sq]

include J in
lemma odd_weight (hb : B.card = 2*s+1) (hs : 0 < s) {p : K → K}
    (hp : Low s p) {i : K} (hi : i ∈ B) :
    (J.along (fun x => x * p x ^ 2)).d (bary B i) = (bary B i * p i)^2 := by
  have h : Low (2*s) (fun x => x * p x ^ 2) := by
    simp only [pow_two]
    exact (hp.mul (d:=2*s-1) hp (by omega)).mulX.mono (by omega)
  rw [J.at_weight (moment hb h) hi,sum_eq_single_of_mem i hi]
  · rw [Diff.mul,Diff.sq,J.coord i hi i hi,if_pos rfl]
    ring
  intro t ht ne
  rw [Diff.mul,Diff.sq,J.coord i hi t ht,if_neg (Ne.symm ne)]
  simp

end Frame
end Differential

section LocalTest
variable [Binary K]

structure Tournament (B : Finset K) (L : K → K → K) : Prop where
  bit : ∀ i ∈ B, ∀ j ∈ B, L i j = 0 ∨ L i j = 1
  flip : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → L i j + L j i = 1
/-- On a row with one hole c, tests vanish at v = c. On intact rows C is empty. -/
def kernel (B C : Finset K) (L F : K → K → K) (s : ℕ) : Prop :=
  ∀ G : K → K → K, Two s G → (∀ c ∈ C, ∀ i, G i c = 0) →
    ∑ i ∈ B, ∑ j ∈ B, bary B i * bary B j * L i j * (i-j) * F i j * G i j = 0

variable {C : Finset K}
variable {L F : K → K → K}

lemma split_sum (t : Tournament B L) (H : K → K → K) :
    (∑ i ∈ B, ∑ j ∈ B, L i j * (H i j + H j i)) + (∑ i ∈ B, H i i) =
      ∑ i ∈ B, ∑ j ∈ B, H i j := by
  simp only [mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun i j => L i j * H j i)]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib]
  conv_rhs => rw [← add_sum_erase _ _ hi]
  rw [← add_sum_erase _ _ hi]
  have h : L i i * H i i + L i i * H i i = 0 := Binary.twice _
  rw [h,zero_add,add_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [← add_mul,t.flip i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1),one_mul]

lemma diag_sum (t : Tournament B L) (hb : B.card = 2*s+1)
    (h : Two s F) (fc : ∀ c ∈ C, ∀ j, F c j = 0) (k : kernel B C L F s) :
    ∑ i ∈ B, i * (bary B i * F i i)^2 = 0 := by
  let H := fun i j => bary B i * i * (bary B j * (F i j * F j i))
  have allH : ∑ i ∈ B, ∑ j ∈ B, H i j = 0 := by
    refine sum_eq_zero fun i _ => ?_
    dsimp [H]
    rw [← mul_sum,moment hb ((h.right i).mul (h.left i) (by omega)),mul_zero]
  have he : ∑ i ∈ B, ∑ j ∈ B, L i j * (H i j + H j i) = 0 := by
    refine Eq.trans ?_ (k (fun i j => F j i) ⟨h.right,h.left⟩ fc)
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp [H]
    rw [plus]
    ring
  have key := split_sum t H
  rw [he,zero_add,allH] at key
  refine Eq.trans ?_ key
  exact sum_congr rfl fun i _ => by dsimp [H]; ring

lemma diag_zero (J : Frame B) (t : Tournament B L) (hb : B.card = 2*s+1)
    (h : Two s F) (fc : ∀ c ∈ C, ∀ j, F c j = 0) (k : kernel B C L F s) : ∀ x, F x x = 0 := by
  have e := diag_sum t hb h fc k
  have hz : ∀ i ∈ B, F i i = 0 := by
    intro i hi
    have he := congrArg (J.delta i).d e
    rw [Diff.sum,Diff.zero,sum_eq_single_of_mem i hi] at he
    · rw [Diff.mul,Diff.sq,J.coord i hi i hi,if_pos rfl,one_mul,mul_zero,add_zero,
          pow_two,mul_self_eq_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (bary_ne _ _)
    intro j hj ne
    rw [Diff.mul,Diff.sq,J.coord i hi j hj,if_neg (Ne.symm ne)]
    simp
  let P : Test K := fun x _ y _ => F x y
  have box : Box s 1 P :=
    ⟨fun _ y _ => h.left y,fun _ _ _ => Low.const (by decide) _,
     fun x _ _ => h.right x,fun _ _ _ => Low.const (by decide) _⟩
  obtain ⟨S,_,c⟩ := exists_subset_card_eq (show s ≤ B.card by omega)
  exact (box.diagonal S c 0 0).roots B (by omega) hz

omit [Binary K] in
lemma two_divide (hb : B.card = 2*s+1) {k : ℕ} (hk : k+1 ≤ s)
    (h : Two (k+1) F) (hz : ∀ x, F x x = 0) :
    ∃ G, Two k G ∧ ∀ x y, F x y = (x-y)*G x y := by
  let P : Test K := fun x _ y _ => F x y
  have box : Box (k+1) 1 P :=
    ⟨fun _ y _ => h.left y,fun _ _ _ => Low.const (by decide) _,
     fun x _ _ => h.right x,fun _ _ _ => Low.const (by decide) _⟩
  obtain ⟨Q,hQ,e⟩ := divide (A:=B) box (by omega) (fun x _ _ => hz x)
  exact ⟨fun x y => Q x 0 y 0,⟨fun y => hQ.x 0 y 0,fun x => hQ.y x 0 0⟩,fun x y => e x 0 y 0⟩


/- A shift of the multiplier restores the admissibility of the quotient test. -/
omit [Binary K] in
lemma square_test {k : ℕ} {G : K → K → K} (hk : k+1 ≤ s) (g : Two k G)
    (eq : ∀ x y, F x y = (x-y)*G x y) (hf : kernel B C L F s)
    (c : K) (hc : ∀ z ∈ C, z = c) :
    ∑ i ∈ B, ∑ j ∈ B, bary B i * bary B j * L i j * (j-c) * F i j ^ 2 = 0 := by
  have tt : Two s (fun i j => (j-c) * G i j) :=
    ⟨fun j => ((g.left j).scale _).mono (by omega),fun i => ((g.right i).linear c).mono hk⟩
  refine Eq.trans ?_ (hf _ tt (fun z hz i => by rw [hc _ hz, sub_self, zero_mul]))
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [eq]; ring

lemma differentiate_twice (J : Frame B) (t : Tournament B L)
    (hb : B.card = 2*s+1) (hs : 0 < s)
    (c : K) (eq : ∑ i ∈ B, ∑ j ∈ B, bary B i * bary B j * L i j * (j-c) * F i j ^ 2 = 0)
    {p q : K → K} (hp : Low s p) (hq : Low s q) (hc : c = 0 ∨ (c ∈ B ∧ q c = 0)) :
    ∑ i ∈ B, ∑ j ∈ B, bary B i * bary B j * L i j * F i j * (p i * q j) = 0 := by
  let Z := fun i => ∑ j ∈ B, bary B j * L i j * F i j * q j
  let d := J.along (fun j => q j ^ 2)
  have e₁ : ∑ i ∈ B, bary B i * (Z i)^2 = 0 := by
    have ee := congrArg d.d eq
    rw [d.zero] at ee
    simp only [Diff.sum] at ee
    refine Eq.trans ?_ ee
    refine sum_congr rfl fun i hi => ?_
    dsimp [Z]
    rw [sum_sq_two,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have di : d.d (bary B i) = 0 := J.even_weight hb hq hi
    have dj : d.d (bary B j) = 0 := J.even_weight hb hq hj
    have dx : d.d j = bary B j * q j ^ 2 := J.at_node _ hj
    have dc : d.d c = 0 := by
      rcases hc with rfl|⟨hc,hq⟩
      · exact d.zero
      change (J.along _).d _ = _
      rw [J.at_node _ hc,hq]
      simp
    have dshift : d.d (j-c) = bary B j * q j ^ 2 := by rw [plus,d.add,dx,dc,add_zero]
    have bL := t.bit i hi j hj
    rw [d.mul,d.sq,d.mul,d.mul,d.mul,di,dj,d.bit bL,dshift]
    rcases bL with e|e <;> rw [e] <;> ring
  let d' := J.along (fun i => i * p i ^ 2)
  have e₂ := congrArg d'.d e₁
  rw [Diff.sum,d'.zero] at e₂
  have e₃ : (∑ i ∈ B, (bary B i * p i) * Z i)^2 = 0 := by
    rw [sum_sq_two]
    refine Eq.trans ?_ e₂
    refine sum_congr rfl fun i hi => ?_
    have di : d'.d (bary B i) = (bary B i * p i)^2 := J.odd_weight hb hs hp hi
    rw [d'.mul,d'.sq,di]
    ring
  rw [pow_two,mul_self_eq_zero] at e₃
  refine Eq.trans ?_ e₃
  refine sum_congr rfl fun i _ => ?_
  dsimp [Z]
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring


omit [Binary K] in
lemma extend_tests {G : K → K → K} (hb : B.card = 2*s+1) (hc : C ⊆ B) (sz : C.card ≤ s)
    (h : ∀ p q : K → K, Low s p → Low s q → (∀ c ∈ C, q c = 0) →
      ∑ i ∈ B, ∑ j ∈ B, bary B i * bary B j * L i j * (i-j) * G i j * (p i * q j) = 0) :
    kernel B C L G s := by
  intro F hF hC
  obtain ⟨S,hCS,_,he⟩ := exists_subsuperset_card_eq hc sz (by omega)
  let w := fun i j => bary B i * bary B j * L i j * (i-j) * G i j
  have e : ∑ z ∈ S, ∑ i ∈ B, ∑ j ∈ B, w i j * (F i z * lag S z j) = 0 := by
    refine sum_eq_zero fun z hz => ?_
    by_cases e : z ∈ C
    · simp [hC z e]
    exact h (fun i => F i z) (lag S z) (hF.left z) ((lag_low hz).mono he.le)
      (fun c hc => by rw [lag_eval (hCS hc),if_neg (show z ≠ c from fun r => e (r.symm ▸ hc))])
  refine Eq.trans ?_ e
  rw [sum_comm (s:=S) (t:=B)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=S) (t:=B)]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,(hF.right i).interp S he.symm j]
  exact congrArg (w i j * ·) (sum_congr rfl (fun z _ => mul_comm _ _))


theorem detector (J : Frame B) (t : Tournament B L) (hb : B.card = 2*s+1)
    (sub : C ⊆ B) (sz : C.card ≤ 1)
    {k : ℕ} (hk : k ≤ s) (h : Two k F) (fc : ∀ c ∈ C, ∀ j, F c j = 0)
    (hf : kernel B C L F s) : ∀ x y, F x y = 0 := by
  induction k generalizing F with
  | zero => exact fun x y => h.left y x
  | succ k ih =>
    have h' : Two s F := ⟨fun y => (h.left y).mono hk,fun x => (h.right x).mono hk⟩
    obtain ⟨G,hG,eq⟩ := two_divide hb hk h (diag_zero J t hb h' fc hf)
    have gc : ∀ c ∈ C, ∀ j, G c j = 0 := by
      intro c hc
      apply (hG.right c).roots (B.erase c)
      · rw [card_erase_of_mem (sub hc)]; omega
      intro j hj
      have e := fc c hc j
      rw [eq] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hj).1))
    obtain ⟨c,ce,cs⟩ : ∃ c : K, (c = 0 ∨ c ∈ C) ∧ ∀ z ∈ C, z = c := by
      by_cases ne : C.Nonempty
      · obtain ⟨c,hc⟩ := ne
        exact ⟨c,.inr hc,fun _ hz => card_le_one.mp sz _ hz _ hc⟩
      exact ⟨0,.inl rfl,fun z hz => (ne ⟨z,hz⟩).elim⟩
    have e := square_test hk hG eq hf c cs
    have g : kernel B C L G s := by
      apply extend_tests hb sub (by omega)
      intro p q hp hq hq0
      refine Eq.trans ?_ (differentiate_twice J t hb (by omega) c e hp hq
        (ce.imp_right fun hc => ⟨sub hc,hq0 _ hc⟩))
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [eq]; ring
    intro x y
    rw [eq,ih (by omega) hG gc g,mul_zero]

end LocalTest
#print axioms M3.detector
def NullOn (P : Test K) (T : Finset (Pair K)) := ∀ z ∈ T, atPair P z = 0
section Counting
/-- A finite interpolation argument in place of dimension theory. -/
def subMul (P Q : Test K) (c d : K) : Test K :=
  fun x u y v => c * P x u y v - d * Q x u y v

def Stable (E : Test K → Prop) :=
  ∀ P Q, E P → E Q → ∀ c d : K, E (subMul P Q c d)

def Determines (E : Test K → Prop) (T : Finset (Pair K)) :=
  ∀ P, E P → NullOn P T → ∀ z, atPair P z = 0

def Isolates (P : Test K) (z : Pair K) (S : Finset (Pair K)) :=
  atPair P z ≠ 0 ∧ ∀ w ∈ S, w ≠ z → atPair P w = 0

def FreeAt (E : Test K → Prop) (S : Finset (Pair K)) :=
  ∀ z ∈ S, ∃ P, E P ∧ Isolates P z S

variable {E : Test K → Prop} {S T : Finset (Pair K)}

lemma compare_cards (hs : Stable E) (hdet : Determines E T) (hf : FreeAt E S) :
    S.card ≤ T.card := by
  induction T using Finset.induction_on generalizing E S with
  | empty =>
    by_cases h : S.Nonempty
    · obtain ⟨z,hz⟩ := h
      obtain ⟨P,hP,h₁,_⟩ := hf z hz
      exact (h₁ (hdet P hP (by simp [NullOn]) z)).elim
    rw [not_nonempty_iff_eq_empty.mp h]
  | @insert t T ht ih =>
    let E' : Test K → Prop := fun P => E P ∧ atPair P t = 0
    have stab : Stable E' := by
      intro P Q hP hQ c d
      exact ⟨hs P Q hP.1 hQ.1 c d,show c * atPair P t - d * atPair Q t = 0 by
        rw [hP.2,hQ.2]; simp⟩
    have det : Determines E' T := by
      intro P hP h0
      apply hdet P hP.1
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hP.2
      exact h0 z hz
    rw [card_insert_of_notMem ht]
    by_cases e : ∃ z ∈ S, ∃ P, E P ∧ Isolates P z S ∧ atPair P t ≠ 0
    · obtain ⟨z,hz,P,hP,hiso,htP⟩ := e
      have ff : FreeAt E' (S.erase z) := by
        intro w hw
        obtain ⟨wz,ws⟩ := mem_erase.mp hw
        obtain ⟨Q,hQ,hq⟩ := hf w ws
        refine ⟨subMul Q P (atPair P t) (atPair Q t),⟨hs Q P hQ hP _ _,?_⟩,?_,?_⟩
        · change atPair P t * atPair Q t - atPair Q t * atPair P t = 0
          ring
        · change atPair P t * atPair Q w - atPair Q t * atPair P w ≠ 0
          rw [hiso.2 w ws wz,mul_zero,sub_zero]
          exact mul_ne_zero htP hq.1
        intro j hj ne
        obtain ⟨jz,js⟩ := mem_erase.mp hj
        change atPair P t * atPair Q j - atPair Q t * atPair P j = 0
        rw [hiso.2 j js jz,hq.2 j js ne]
        simp
      have lt := ih stab det ff
      rw [card_erase_of_mem hz] at lt
      omega
    · have ff : FreeAt E' S := by
        intro z hz
        obtain ⟨P,hP,hiso⟩ := hf z hz
        exact ⟨P,⟨hP,by by_contra he; exact e ⟨z,hz,P,hP,hiso,he⟩⟩,hiso⟩
      exact Nat.le_succ_of_le (ih stab det ff)

lemma extract_basis (h : Determines E T) :
    ∃ U ⊆ T, Determines E U ∧ FreeAt E U := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : ∃ t ∈ T, Determines E (T.erase t)
    · obtain ⟨t,ht,hd⟩ := e
      obtain ⟨U,hU,he⟩ := ih _ (erase_ssubset ht) hd
      exact ⟨U,Subset.trans hU (erase_subset _ _),he⟩
    refine ⟨T,Subset.rfl,h,?_⟩
    intro t ht
    have hnot : ¬ Determines E (T.erase t) := fun H => e ⟨t,ht,H⟩
    unfold Determines at hnot
    simp only [not_forall] at hnot
    obtain ⟨P,hP,h0,z,hz⟩ := hnot
    refine ⟨P,hP,?_,fun w hw ne => h0 w (mem_erase.mpr ⟨ne,hw⟩)⟩
    intro ht0
    apply hz
    apply h P hP _ z
    intro w hw
    by_cases ee : w = t
    · exact ee.symm ▸ ht0
    exact h0 w (mem_erase.mpr ⟨ee,hw⟩)

theorem two_families {E' : Test K → Prop} {S' : Finset (Pair K)}
    (st : Stable E) (st' : Stable E') (det : Determines E T) (det' : Determines E' T)
    (hf : FreeAt E S) (hf' : FreeAt E' S')
    (w : Pair K → K) (nz : ∀ z ∈ T, w z ≠ 0)
    (orth : ∀ P Q, E P → E' Q → ∑ z ∈ T, w z * atPair P z * atPair Q z = 0) :
    S.card + S'.card ≤ T.card := by
  obtain ⟨U,hU,du,fu⟩ := extract_basis det
  have dc : Determines E' (T \ U) := by
    intro Q hQ h0
    apply det' Q hQ
    intro z hz
    by_cases hu : z ∈ U
    · obtain ⟨P,hP,hzP,other⟩ := fu z hu
      have ee := orth P Q hP hQ
      rw [sum_eq_single_of_mem z hz] at ee
      · exact (mul_eq_zero.mp ee).resolve_left (mul_ne_zero (nz z hz) hzP)
      intro a ha ne
      by_cases h : a ∈ U
      · rw [other a h ne,mul_zero,zero_mul]
      rw [h0 a (mem_sdiff.mpr ⟨ha,h⟩),mul_zero]
    exact h0 z (mem_sdiff.mpr ⟨hz,hu⟩)
  have le₁ := compare_cards st du hf
  have le₂ := compare_cards st' dc hf'
  have := card_sdiff_add_card_eq_card hU
  omega
end Counting

/-! ## Disjoint row sets assigned to the two positions -/
structure W (r s : ℕ) (f g : Finset K) (c : K → K) (P : Test K) : Prop extends Box r s P where
  first : ∀ i ∈ f, ∀ y v, P i (c i) y v = 0
  second : ∀ i ∈ g, ∀ x u, P x u i (c i) = 0

def support (A B f g : Finset K) (c : K → K) (R : Test K) : Finset (Pair K) :=
  ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun z =>
    (z.1.1 ∈ f ∪ g → z.1.2 ≠ c z.1.1) ∧ (z.2.1 ∈ f ∪ g → z.2.2 ≠ c z.2.1) ∧
    z.1.1 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2 ∧ atPair R z ≠ 0

structure DataOK (r s : ℕ) (A B f g : Finset K) (c : K → K) (R : Test K) : Prop where
  hr : 0 < r
  hs : 0 < s
  rows : A.card = 2*r+1
  cols : B.card = 2*s+1
  fs : f ⊆ A
  gs : g ⊆ A
  fl : f.card ≤ r
  gl : g.card ≤ r
  sep : Disjoint f g
  cs : ∀ i ∈ f ∪ g, c i ∈ B
  cycle : Cycle r s A B (bary A) (bary B) R
  tour : ∀ i ∈ A, Tournament B (fun u v => R i u i v)

variable {f g : Finset K} {c : K → K} (D : DataOK r s A B f g c R)
omit [DecidableEq K] in
lemma W.mono {k : ℕ} (h : W k s f g c P) (e : k ≤ r) : W r s f g c P :=
  ⟨⟨fun u y v => (h.x u y v).mono e, h.u, fun x u v => (h.y x u v).mono e, h.v⟩,
    h.first,h.second⟩

lemma W.divided {k : ℕ} (h : W (k+1) s f g c P) (hQ : Box k s Q)
    (eq : ∀ x u y v, P x u y v = (x-y)*Q x u y v) (large : k+1 ≤ A.card) :
    W k s f g c Q := by
  refine ⟨hQ,?_,?_⟩
  · intro i hi y v
    refine (hQ.y i (c i) v).roots (A.erase i) ?_ ?_ y
    · have := show A.card - 1 ≤ (A.erase i).card from pred_card_le_card_erase
      omega
    intro z hz
    have e := h.first i hi z v
    rw [eq] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hz).1))
  · intro i hi x u
    refine (hQ.x u i (c i)).roots (A.erase i) ?_ ?_ x
    · have := show A.card - 1 ≤ (A.erase i).card from pred_card_le_card_erase
      omega
    intro z hz
    have e := h.second i hi z u
    rw [eq] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (mem_erase.mp hz).1)

section Localization

def loc (P : Test K) (U V : K → K) (F : K → K → K) : Test K :=
  fun x u y v => (U x * V y) * ((u-v) * (P x u y v * F u v))

omit [DecidableEq K] in
lemma loc_box {U V : K → K} {F : K → K → K} (h : Box r s P)
    (hU : Low (r+1) U) (hV : Low (r+1) V) (hF : Two s F) (hs : 0 < s) :
    Box (2*r) (2*s) (loc P U V F) := by
  constructor
  · intro u y v
    exact (hU.rscale (V y)).mul (((h.x u y v).rscale (F u v)).scale (u-v)) (by omega)
  · intro x y v
    have l := ((h.u x y v).mul (d:=2*s-1) (hF.left v) (by omega)).linear v
    exact (l.mono (show 2*s-1+1 ≤ 2*s by omega)).scale _
  · intro x u v
    exact (hV.scale (U x)).mul (((h.y x u v).rscale (F u v)).scale (u-v)) (by omega)
  · intro x u y
    have l := ((h.v x u y).mul (d:=2*s-1) (hF.right u) (by omega)).linear' u
    exact (l.mono (show 2*s-1+1 ≤ 2*s by omega)).scale _


include D in
lemma cut {j : K} (hj : j ∈ A) :
    ∃ U V : K → K, Low (r+1) U ∧ Low (r+1) V ∧
      (∀ i ∈ g, i ≠ j → U i = 0) ∧ (∀ i ∈ f, i ≠ j → V i = 0) ∧
      U j ≠ 0 ∧ V j ≠ 0 ∧ ∀ t ∈ A, t ≠ j → U t * V t = 0 := by
  have ha : (A.erase j).card = 2*r := by rw [card_erase_of_mem hj,D.rows]; omega
  have sub : g.erase j ⊆ A.erase j \ f := by
    intro i hi
    obtain ⟨ne,gi⟩ := mem_erase.mp hi
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,D.gs gi⟩,fun h => disjoint_left.mp D.sep h gi⟩
  have lo := (card_le_card (erase_subset j g)).trans D.gl
  have hi : r ≤ (A.erase j \ f).card := by
    have ca := le_card_sdiff f (A.erase j)
    have := D.fl
    omega
  obtain ⟨X,hgX,hsub,hX⟩ := exists_subsuperset_card_eq sub lo hi
  let Y := A.erase j \ X
  have hXA := Subset.trans hsub sdiff_subset
  have hY : Y.card = r := by
    dsimp [Y]
    rw [card_sdiff_of_subset hXA,ha,hX]
    omega
  refine ⟨vanish X,vanish Y,by rw [← hX]; exact vanish_low _,
    by rw [← hY]; exact vanish_low _,fun _ h ne => vanish_zero.mpr (hgX (mem_erase.mpr ⟨ne,h⟩)),
    fun i h ne => vanish_zero.mpr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,D.fs h⟩,
      fun h' => (mem_sdiff.mp (hsub h')).2 h⟩),
    fun e => (mem_erase.mp (hXA (vanish_zero.mp e))).1 rfl,
    fun e => (mem_erase.mp (mem_sdiff.mp (vanish_zero.mp e)).1).1 rfl,?_⟩
  intro t ht hne
  by_cases hx : t ∈ X
  · rw [vanish_zero.mpr hx,zero_mul]
  rw [vanish_zero.mpr (show t ∈ Y from mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,ht⟩,hx⟩),mul_zero]

include D in
lemma local_test (h : W r s f g c P) (hT : NullOn P (support A B f g c R))
    {j : K} (hj : j ∈ A) (F : K → K → K) (hF : Two s F)
    (hf' : j ∈ f → ∀ u, F u (c j) = 0) (hg' : j ∈ g → ∀ v, F (c j) v = 0) :
    ∑ u ∈ B, ∑ v ∈ B, bary B u * bary B v * R j u j v * (u-v) * P j u j v * F u v = 0 := by
  obtain ⟨U,V,hU,hV,hg,hf,hjU,hjV,hUV⟩ := cut D hj
  let a := bary A
  let b := bary B
  let Z := fun x y u v => wt a b R x u y v * loc P U V F x u y v
  have vanishTerm (x : K) (hx : x ∈ A) (y : K) (hy : y ∈ A) (he : x ≠ j ∨ y ≠ j)
      (u : K) (hu : u ∈ B) (v : K) (hv : v ∈ B) : Z x y u v = 0 := by
    dsimp [Z,loc,wt]
    by_cases hxy : x = y
    · subst y
      rw [hUV x hx (he.elim id id),zero_mul,mul_zero]
    by_cases huv : u = v
    · simp [huv]

    by_cases z : R x u y v = 0
    · simp [z]
    by_cases l : x ∈ f ∪ g ∧ u = c x
    · obtain ⟨l,rfl⟩ := l
      rcases mem_union.mp l with l|l
      · simp [h.first x l]
      by_cases e : x = j
      · subst x; simp [hg' l]
      simp [hg x l e]
    by_cases t : y ∈ f ∪ g ∧ v = c y
    · obtain ⟨t,rfl⟩ := t
      rcases mem_union.mp t with t|t
      · by_cases e : y = j
        · subst y; simp [hf' t]
        simp [hf y t e]
      simp [h.second y t]
    have m : ((x,u),(y,v)) ∈ support A B f g c R :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hu⟩,mem_product.mpr ⟨hy,hv⟩⟩,
        fun h e => l ⟨h,e⟩,fun h e => t ⟨h,e⟩,hxy,huv,z⟩
    rw [show P x u y v = 0 from hT _ m]
    simp
  have hsum : ∑ x ∈ A, ∑ y ∈ A, ∑ u ∈ B, ∑ v ∈ B, Z x y u v = 0 :=
    D.cycle _ (loc_box h.toBox hU hV hF D.hs)
  rw [sum_eq_single_of_mem j hj (fun x hx hxj =>
    sum_eq_zero fun y hy => sum_eq_zero fun u hu => sum_eq_zero fun v hv =>
      vanishTerm x hx y hy (.inl hxj) u hu v hv),
    sum_eq_single_of_mem j hj (fun y hy hyj =>
      sum_eq_zero fun u hu => sum_eq_zero fun v hv =>
        vanishTerm j hj y hy (.inr hyj) u hu v hv)] at hsum
  have hn := mul_ne_zero (mul_ne_zero (bary_ne A j) (bary_ne A j)) (mul_ne_zero hjU hjV)
  apply (mul_eq_zero.mp (show a j * a j * (U j * V j) *
    (∑ u ∈ B, ∑ v ∈ B, b u * b v * R j u j v * (u-v) * P j u j v * F u v) = 0 from ?_)).resolve_left hn
  rw [← hsum]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  dsimp [Z,wt,loc]
  ring

include D in
theorem all_rows [Binary K] (J : Frame B) (h : W r s f g c P)
    (hT : NullOn P (support A B f g c R)) {j : K} (hj : j ∈ A) :
    ∀ u v, P j u j v = 0 := by
  let L := fun u v => R j u j v
  let Z := fun u v => P j u j v
  have box : Two s Z := ⟨fun v => h.u j j v,fun u => h.v j u j⟩
  have t : Tournament B L := D.tour j hj
  have e := local_test D h hT hj
  by_cases hf : j ∈ f
  · have ng : j ∉ g := disjoint_left.mp D.sep hf
    have cs : c j ∈ B := D.cs j (mem_union_left _ hf)
    refine detector J t D.cols (singleton_subset_iff.mpr cs) (by simp) le_rfl box ?_ ?_
    · intro x hx v
      rw [mem_singleton.mp hx]
      exact h.first j hf j v
    intro F hF hh
    exact e F hF (fun _ => hh _ (mem_singleton_self _)) (fun y => (ng y).elim)
  by_cases hg : j ∈ g
  · have cs : c j ∈ B := D.cs j (mem_union_right _ hg)
    have tt : Tournament B (fun u v => L v u) :=
      ⟨fun u hu v hv => t.bit v hv u hu,fun u hu v hv ne => t.flip v hv u hu (Ne.symm ne)⟩
    have zz : Two s (fun u v => Z v u) := ⟨box.right,box.left⟩
    suffices ∀ u v, Z v u = 0 from fun u v => this v u
    refine detector J tt D.cols (singleton_subset_iff.mpr cs) (by simp) le_rfl zz ?_ ?_
    · intro x hx v
      rw [mem_singleton.mp hx]
      exact h.second j hg j v
    intro F hF hh
    refine Eq.trans ?_ (e (fun u v => F v u) ⟨hF.right,hF.left⟩
      (fun y => (hf y).elim) (fun _ => hh _ (mem_singleton_self _)))
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    dsimp [Z,L]
    rw [plus,plus]
    ring
  refine detector J t D.cols (empty_subset B) (by simp) le_rfl box (by simp) ?_
  intro F hF _
  exact e F hF (fun y => (hf y).elim) (fun y => (hg y).elim)

include D in
theorem recover [Binary K] (J : Frame B) {k : ℕ} (le : k ≤ r) (h : W k s f g c P)
    (ht : NullOn P (support A B f g c R)) : ∀ x u y v, P x u y v = 0 := by
  induction k generalizing P with
  | zero => exact fun x u y v => h.x u y v x
  | succ k ih =>
    have ha := D.rows
    obtain ⟨S,_,hS⟩ := exists_subset_card_eq (show k+1 ≤ A.card by omega)
    have ee : ∀ x u v, P x u x v = 0 := by
      intro x u v
      exact (h.toBox.diagonal S hS u v).roots A (by omega)
        (fun _ hj => all_rows D J (h.mono le) ht hj u v) x
    obtain ⟨Q,hQ,e⟩ := divide h.toBox (A:=A) (by omega) ee
    have hw := h.divided hQ e (A:=A) (by omega)
    have hq : NullOn Q (support A B f g c R) := by
      rintro ⟨⟨x,u⟩,y,v⟩ hm
      have hz : P x u y v = 0 := ht _ hm
      rw [e] at hz
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (mem_filter.mp hm).2.2.2.1)
    intro x u y v
    rw [e,ih (by omega) hw hq,mul_zero]

end Localization
#print axioms M3.recover
section Orthogonal
/-- Use the opposite assignment for the second factor. -/
def pairTest (P Q : Test K) : Test K :=
  fun x u y v => ((x-y) * (P x u y v * Q x u y v)) * (u-v)

omit [DecidableEq K] in
lemma pair_box (h : Box r s P) (k : Box r s Q) (hr : 0 < r) (hs : 0 < s) :
    Box (2*r) (2*s) (pairTest P Q) := by
  constructor
  · intro u y v
    have t := ((h.x u y v).mul (d:=2*r-1) (k.x u y v) (by omega)).linear y
    exact (t.mono (show 2*r-1+1 ≤ 2*r by omega)).rscale _
  · intro x y v
    have t := ((h.u x y v).mul (d:=2*s-1) (k.u x y v) (by omega)).scale (x-y)
    unfold pairTest
    simp only [mul_comm _ (_ - v)]
    exact (t.linear v).mono (by omega)
  · intro x u v
    have t := ((h.y x u v).mul (d:=2*r-1) (k.y x u v) (by omega)).linear' x
    exact (t.mono (show 2*r-1+1 ≤ 2*r by omega)).rscale _
  · intro x u y
    have t := ((h.v x u y).mul (d:=2*s-1) (k.v x u y) (by omega)).scale (x-y)
    unfold pairTest
    simp only [mul_comm _ (u - _)]
    exact (t.linear' u).mono (by omega)

def weight (a b : K → K) (R : Test K) (z : Pair K) : K :=
  atPair (wt a b R) z * (z.1.1-z.2.1) * (z.1.2-z.2.2)


lemma weight_nonzero {z : Pair K} (hz : z ∈ support A B f g c R) :
    weight (bary A) (bary B) R z ≠ 0 := by
  rcases mem_filter.mp hz with ⟨_,_,_,hx,hu,hR⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (bary_ne _ _) (bary_ne _ _)) (bary_ne _ _)) (bary_ne _ _)) hR)
      (sub_ne_zero.mpr hx)) (sub_ne_zero.mpr hu)

include D in
theorem orthogonal (h : W r s f g c P) (k : W r s g f c Q) :
    ∑ z ∈ support A B f g c R, weight (bary A) (bary B) R z * atPair P z * atPair Q z = 0 := by
  have aux := D.cycle _ (pair_box h.toBox k.toBox D.hr D.hs)
  unfold support
  refine Eq.trans ?_ aux
  rw [sum_filter,sum_product]
  simp only [sum_product]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s:=B) (t:=A)]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  split
  · dsimp [weight,atPair,wt,pairTest]
    ring
  · rename_i hn
    dsimp [atPair] at hn
    dsimp [wt,pairTest]

    by_cases e : x ∈ f ∪ g ∧ u = c x
    · obtain ⟨e,rfl⟩ := e
      rcases mem_union.mp e with e|e
      · simp [h.first _ e]
      simp [k.first _ e]
    by_cases d : y ∈ f ∪ g ∧ v = c y
    · obtain ⟨d,rfl⟩ := d
      rcases mem_union.mp d with d|d
      · simp [k.second _ d]
      simp [h.second _ d]
    by_cases hx : x = y
    · simp [hx]
    by_cases hu : u = v
    · simp [hu]
    have hR : R x u y v = 0 := by
      by_contra ne
      exact hn ⟨fun m z => e ⟨m,z⟩,fun m z => d ⟨m,z⟩,hx,hu,ne⟩
    simp [hR]
end Orthogonal

omit [DecidableEq K] in
lemma stable_W : Stable (W (K:=K) r s f g c) := by
  intro P Q h k c d
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun u y v => ((h.x u y v).scale c).sub ((k.x u y v).scale d)
  · exact fun x y v => ((h.u x y v).scale c).sub ((k.u x y v).scale d)
  · exact fun x u v => ((h.y x u v).scale c).sub ((k.y x u v).scale d)
  · exact fun x u y => ((h.v x u y).scale c).sub ((k.v x u y).scale d)
  · intro i hi y v; simp [subMul,h.first i hi,k.first i hi]
  · intro i hi x u; simp [subMul,h.second i hi,k.second i hi]

section Grid
/-- Different rows may use different column nodes. -/
def grid (X : Finset K) (U : K → Finset K) : Finset (Edge K) :=
  X.biUnion (fun x => ({x} : Finset K) ×ˢ U x)

omit [Field K] in
lemma grid_mem {X : Finset K} {U : K → Finset K} {z : Edge K} :
    z ∈ grid X U ↔ z.1 ∈ X ∧ z.2 ∈ U z.1 := by cases z; simp [grid]

def bump (X : Finset K) (U : K → Finset K) (e : Edge K) (x u : K) :=
  lag X e.1 x * lag (U e.1) e.2 u

lemma bump_eval {X : Finset K} {U : K → Finset K} {z : Edge K}
    (hz : z ∈ grid X U) (e : Edge K) :
    bump X U e z.1 z.2 = if e = z then 1 else 0 := by
  obtain ⟨hx,hy⟩ := grid_mem.mp hz
  unfold bump
  rw [lag_eval hx]
  by_cases h : e.1 = z.1
  · rw [if_pos h,h,one_mul,lag_eval hy]
    simp [Prod.ext_iff,h]
  rw [if_neg h,zero_mul,if_neg (fun e => h (congrArg Prod.fst e))]

omit [Field K] in
lemma build_grid (hs : 0 < s) (ha : r ≤ A.card) (hb : s ≤ B.card)
    (sub : f ⊆ A) (small : f.card ≤ r) (c : K → K) :
    ∃ (X : Finset K) (U : K → Finset K) (S : Finset (Edge K)),
      X.card = r ∧ (∀ x, (U x).card = s) ∧ S.card = r*s-f.card ∧
      S ⊆ grid X U ∧ ∀ i ∈ f, (i,c i) ∈ grid X U ∧ (i,c i) ∉ S := by
  obtain ⟨X,hf,_,cx⟩ := exists_subsuperset_card_eq sub small ha
  have one (x : K) : ∃ Y : Finset K, c x ∈ Y ∧ Y.card = s := by
    obtain ⟨Y,e,_,y⟩ := exists_subsuperset_card_eq
      (singleton_subset_iff.mpr (mem_insert_self (c x) B))
      (show ({c x} : Finset K).card ≤ s by simp; omega)
      (hb.trans (card_le_card (subset_insert _ _)))
    exact ⟨Y,singleton_subset_iff.mp e,y⟩
  let U := fun x => (one x).choose
  have cu (x : K) : (U x).card = s := (one x).choose_spec.2
  let F := f.image (fun i => (i,c i))
  have incl : F ⊆ grid X U := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact grid_mem.mpr ⟨hf hi,(one i).choose_spec.1⟩
  refine ⟨X,U,grid X U \ F,cx,cu,?_,sdiff_subset,?_⟩
  · have cf : F.card = f.card := card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
    rw [card_sdiff_of_subset incl,cf,grid,card_biUnion]
    · simp [cu,cx]
    intro i _ j _ ne
    refine disjoint_left.mpr fun z hz hw => ?_
    exact ne ((mem_singleton.mp (mem_product.mp hz).1).symm.trans
      (mem_singleton.mp (mem_product.mp hw).1))
  intro i hi
  have e : (i,c i) ∈ F := mem_image_of_mem _ hi
  exact ⟨incl e,fun w => (mem_sdiff.mp w).2 e⟩

include D in
lemma free_grid :
    ∃ S : Finset (Pair K), S.card = (r*s-f.card)*(r*s-g.card) ∧ FreeAt (W r s f g c) S := by
  have ha : r ≤ A.card := by rw [D.rows]; omega
  have hb : s ≤ B.card := by rw [D.cols]; omega
  obtain ⟨X,U,S,cx,cu,cs,ms,hf⟩ := build_grid D.hs ha hb D.fs D.fl c
  obtain ⟨Y,V,T,cy,cv,ct,mt,hg⟩ := build_grid D.hs ha hb D.gs D.gl c
  refine ⟨S ×ˢ T,by rw [card_product,cs,ct],?_⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  obtain ⟨hx,hu⟩ := grid_mem.mp (ms h₁)
  obtain ⟨hy,hv⟩ := grid_mem.mp (mt h₂)
  refine ⟨fun x u y v => bump X U z.1 x u * bump Y V z.2 y v,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_⟩
  · intro u y v; exact (((lag_low hx).rscale _).rscale _).mono cx.le
  · intro x y v; exact (((lag_low hu).scale _).rscale _).mono (cu _).le
  · intro x u v; exact (((lag_low hy).rscale _).scale _).mono cy.le
  · intro x u y; exact (((lag_low hv).scale _).scale _).mono (cv _).le
  · intro i hi y v
    have e : z.1 ≠ (i,c i) := fun h => (hf i hi).2 (h ▸ h₁)
    have hz := bump_eval (hf i hi).1 z.1
    rw [if_neg e] at hz
    exact mul_eq_zero_of_left hz _
  · intro i hi x u
    have e : z.2 ≠ (i,c i) := fun h => (hg i hi).2 (h ▸ h₂)
    have hz := bump_eval (hg i hi).1 z.2
    rw [if_neg e] at hz
    exact mul_eq_zero_of_right _ hz
  · simp [atPair,bump_eval (ms h₁),bump_eval (mt h₂)]
  intro w hw ne
  obtain ⟨hw₁,hw₂⟩ := mem_product.mp hw
  dsimp only [atPair]
  rw [bump_eval (ms hw₁),bump_eval (mt hw₂)]
  by_cases h : z.1 = w.1
  · rw [if_neg (show z.2 ≠ w.2 from fun e => ne (Prod.ext h e).symm),mul_zero]
  rw [if_neg h,zero_mul]
end Grid

include D in
lemma swap_data : DataOK r s A B g f c R :=
  ⟨D.hr,D.hs,D.rows,D.cols,D.gs,D.fs,D.gl,D.fl,D.sep.symm,
    fun i hi => D.cs i (by rwa [union_comm]),D.cycle,D.tour⟩

include D in
lemma determining [Binary K] (J : Frame B) :
    Determines (W r s f g c) (support A B f g c R) :=
  fun _ h ht z => recover D J le_rfl h ht z.1.1 z.1.2 z.2.1 z.2.2

include D in
theorem field_bound [Binary K] (J : Frame B) :
    2 * ((r*s-f.card)*(r*s-g.card)) ≤ (support A B f g c R).card := by
  have Ds := swap_data D
  obtain ⟨S,hs,hf⟩ := free_grid D
  obtain ⟨S',hs',hf'⟩ := free_grid Ds
  have det := determining Ds J
  have same : support A B g f c R = support A B f g c R := by
    simp only [support,union_comm g f]
  rw [same] at det
  have bound := two_families stable_W stable_W (determining D J) det hf hf'
    (weight (bary A) (bary B) R) (fun _ hz => weight_nonzero hz) (fun _ _ h k => orthogonal D h k)
  rw [hs,hs',mul_comm (r*s-g.card),← two_mul] at bound
  exact bound

#print axioms M3.field_bound

namespace Plane
lemma sum_nat_le {ι : Type} (S : Finset ι) {p q : ι → ℕ} (h : ∀ i ∈ S, p i ≤ q i) :
    ∑ i ∈ S, p i ≤ ∑ i ∈ S, q i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Nat.add_le_add (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable [Binary K]

omit [DecidableEq K] in
lemma cast_parity (n : ℕ) : ((n % 2 : ℕ) : K) = n := by
  have e : n % 2 + 2*(n/2) = n := Nat.mod_add_div n 2
  have ee := congrArg (fun m : ℕ => (m : K)) e
  have h : (2 : K) = 0 := by rw [← one_add_one_eq_two,Binary.twice]
  simpa [h] using ee

end Plane
namespace Coordinates
abbrev Poly := MvPolynomial ℕ (ZMod 2)
abbrev RatF := FractionRing Poly
abbrev em := algebraMap Poly RatF
def dp (i : ℕ) (a : Poly) := em (MvPolynomial.pderiv i a)

lemma dadd (i : ℕ) (a b : Poly) : dp i (a+b) = dp i a + dp i b := by
  simp [dp]

lemma dmul (i : ℕ) (a b : Poly) :
    dp i (a*b) = dp i a * em b + em a * dp i b := by
  simp only [dp, MvPolynomial.pderiv_mul, map_add, map_mul]

def Rel (i : ℕ) (x u : RatF) : Prop :=
  ∃ a b : Poly, em b ≠ 0 ∧ em a = x * em b ∧ dp i a = u * em b + x * dp i b

variable {i : ℕ} {x y u v : RatF}

lemma has (i : ℕ) (x : RatF) : ∃ u, Rel i x u := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective Poly x
  have ne : em b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  exact ⟨(dp i a - x * dp i b) / em b,a,b,ne,(div_eq_iff ne).mp h,by
    rw [div_mul_cancel₀ _ ne,sub_add_cancel]⟩

lemma Rel.unique (h : Rel i x u) (g : Rel i x v) : u = v := by
  obtain ⟨a,b,hb,ha,hu⟩ := h
  obtain ⟨c,d,hd,hc,hv⟩ := g
  have e : a*d = c*b := by
    apply IsFractionRing.injective Poly RatF
    change em _ = em _
    rw [map_mul,map_mul,ha,hc]
    ring
  have f := congrArg (dp i) e
  rw [dmul,dmul,ha,hc,hu,hv] at f
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  suffices eq : u * (em b * em d) + x * (dp i b * em d + em b * dp i d) =
      v * (em b * em d) + x * (dp i b * em d + em b * dp i d) from add_right_cancel eq
  calc
    _ = (u * em b + x * dp i b) * em d + x * em b * dp i d := by ring
    _ = _ := f
    _ = _ := by ring

lemma Rel.plus (h : Rel i x u) (g : Rel i y v) : Rel i (x+y) (u+v) := by
  obtain ⟨a,b,hb,ha,hu⟩ := h
  obtain ⟨c,d,hd,hc,hv⟩ := g
  refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ha,hc]
    ring
  · rw [dadd,dmul,dmul,dmul,map_mul,ha,hc,hu,hv]
    ring

lemma Rel.prod (h : Rel i x u) (g : Rel i y v) : Rel i (x*y) (u*y + x*v) := by
  obtain ⟨a,b,hb,ha,hu⟩ := h
  obtain ⟨c,d,hd,hc,hv⟩ := g
  refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_mul,ha,hc]
    ring
  · rw [dmul,dmul,map_mul,ha,hc,hu,hv]
    ring

def derive (i : ℕ) : Diff RatF where
  d x := (has i x).choose
  add x y := (has i (x+y)).choose_spec.unique ((has i x).choose_spec.plus (has i y).choose_spec)
  mul x y := (has i (x*y)).choose_spec.unique ((has i x).choose_spec.prod (has i y).choose_spec)

def lab (j : ℕ) : RatF := em (MvPolynomial.X j)

lemma lab_inj : Function.Injective lab := by
  intro a b h
  exact MvPolynomial.X_injective (IsFractionRing.injective Poly RatF h)

lemma at_lab (i j : ℕ) : (derive i).d (lab j) = if i = j then 1 else 0 := by
  apply (has i (lab j)).choose_spec.unique
  refine ⟨MvPolynomial.X j,1,by simp,by simp [lab],?_⟩
  by_cases e : i = j
  · subst j
    simp [dp]
  · simp [dp,e,MvPolynomial.pderiv_X_of_ne (Ne.symm e)]

instance : Binary RatF where
  twice x := by
    have h : (1+1 : ZMod 2) = 0 := by decide
    have f := congrArg (MvPolynomial.C (σ := ℕ)) h
    rw [map_add,map_one,map_zero] at f
    have g := congrArg em f
    rw [map_add,map_one,map_zero] at g
    simpa only [add_mul,one_mul,zero_mul] using congrArg (· * x) g

local instance : DecidableEq RatF := Classical.typeDecidableEq _

def make (s : ℕ) : Frame ((Plane.labels s).image lab) where
  delta x := derive (Function.invFun lab x)
  coord := by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [Function.leftInverse_invFun lab_inj i,at_lab]
    simp [lab_inj.eq_iff]

end Coordinates

namespace Plane
variable {E : Finset (Edge ℕ)}

/-! ### Reading the four orientation signs in a vertical sweep -/

lemma mixed {i j k A B C : ℤ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (e : i*A + j*B + k*C = 0) (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) :
    (0 < A ∨ 0 < B ∨ 0 < C) ∧ (A < 0 ∨ B < 0 ∨ C < 0) := by
  have p (n m : ℤ) (hn : 0 < n) : (0 < m → 0 < n*m) ∧ (m < 0 → n*m < 0) :=
    ⟨fun h => mul_pos hn h,fun h => mul_neg_of_pos_of_neg hn h⟩
  obtain ⟨p₁,n₁⟩ := p i A hi
  obtain ⟨p₂,n₂⟩ := p j B hj
  obtain ⟨p₃,n₃⟩ := p k C hk
  constructor
  · by_contra h
    have := n₁ (by omega)
    have := n₂ (by omega)
    have := n₃ (by omega)
    omega
  · by_contra h
    have := p₁ (by omega)
    have := p₂ (by omega)
    have := p₃ (by omega)
    omega

lemma slope (c d : Seg) : det d c.b - det d c.a = det c d.a - det c d.b := by
  unfold det
  ring

lemma outside {c d : Seg} (h : Generic c d)
    (p : c.a.x < c.b.x) (q : d.a.x < d.b.x) (l : c.b.x < d.a.x) : ¬crosses c d := by
  obtain ⟨_,hc,_,ha,hb⟩ := h
  have m := mixed (sub_pos.mpr l) (sub_pos.mpr (lt_trans p l)) (sub_pos.mpr q)
    (A := -det d c.a) (B := det d c.b) (C := det c d.a)
    (by unfold det; ring) (neg_ne_zero.mpr ha) hb hc
  have := slope c d
  unfold crosses straddle
  omega

lemma nested {c d : Seg} (h : Generic c d)
    (l : c.a.x < d.a.x) (q : d.a.x < d.b.x) (u : d.b.x < c.b.x) :
    crosses c d ↔ straddle (det c d.a) (det c d.b) := by
  obtain ⟨_,hc,hd,ha,hb⟩ := h
  have m := mixed (sub_pos.mpr (lt_trans q u)) (sub_pos.mpr l) (sub_pos.mpr q)
    (A := det d c.a) (B := det d c.b) (C := det c d.a) (by unfold det;ring) ha hb hc
  have n := mixed (sub_pos.mpr u) (sub_pos.mpr (lt_trans l q)) (sub_pos.mpr q)
    (A := det d c.a) (B := det d c.b) (C := det c d.b) (by unfold det;ring) ha hb hd
  have := slope c d
  unfold crosses straddle
  omega

lemma overlapCase {c d : Seg} (h : Generic c d)
    (l : c.a.x < d.a.x) (q : d.a.x < c.b.x) (u : c.b.x < d.b.x) :
    crosses c d ↔ (0 < det c d.a ↔ 0 < det d c.b) := by
  obtain ⟨_,hc,hd,ha,hb⟩ := h
  have m := mixed (sub_pos.mpr q) (sub_pos.mpr l) (sub_pos.mpr (lt_trans q u))
    (A := det d c.a) (B := det d c.b) (C := det c d.a) (by unfold det;ring) ha hb hc
  have n := mixed (sub_pos.mpr u) (sub_pos.mpr q) (sub_pos.mpr (lt_trans l q))
    (A := det c d.a) (B := det c d.b) (C := det d c.b) (by unfold det;ring) hc hd hb
  have := slope c d
  unfold crosses straddle
  omega

def ltI (x y : Point) : ℕ := if x.x < y.x then 1 else 0

def over (c : Seg) (p : Point) : ℕ :=
  if (c.a.x < p.x ∧ p.x < c.b.x ∧ 0 < det c p) ∨
     (c.b.x < p.x ∧ p.x < c.a.x ∧ det c p < 0) then 1 else 0

def weight (c d : Seg) : ℕ :=
  ltI c.a d.a + ltI c.a d.b + ltI c.b d.a + ltI c.b d.b +
  over c d.a + over c d.b + over d c.a + over d c.b

lemma rising {c d : Seg} (h : Generic c d) (p : c.a.x < c.b.x) (q : d.a.x < d.b.x)
    (l : c.a.x < d.a.x) : count c d = weight c d % 2 := by
  have ⟨⟨_,_,da,db⟩,hc,hd,_,_⟩ := h
  by_cases b : c.b.x < d.a.x
  · have k := outside h p q b
    simp only [count,if_neg k,weight,ltI,over]
    simp [l,b,lt_trans l q,lt_trans b q,not_lt.mpr l.le,not_lt.mpr b.le,
      not_lt.mpr (lt_trans l q).le,not_lt.mpr (lt_trans b q).le]
  have f : d.a.x < c.b.x := by omega
  by_cases e : d.b.x < c.b.x
  · simp only [count,nested h l q e,weight,ltI,over]
    simp [l,e,f,lt_trans l q,not_lt.mpr l.le,not_lt.mpr e.le,not_lt.mpr f.le,
      not_lt.mpr (lt_trans l q).le]
    rcases lt_or_gt_of_ne hc with h₁|h₁ <;> rcases lt_or_gt_of_ne hd with h₂|h₂ <;>
      simp [straddle,h₁,h₂,not_lt.mpr h₁.le,not_lt.mpr h₂.le]
  have g : c.b.x < d.b.x := by omega
  simp only [count,overlapCase h l f g,weight,ltI,over]
  simp [l,g,f,lt_trans l q,not_lt.mpr l.le,not_lt.mpr g.le,not_lt.mpr f.le,
    not_lt.mpr (lt_trans l q).le]
  split_ifs <;> omega

lemma Generic.swap {c d : Seg} (h : Generic c d) : Generic d c := by
  obtain ⟨⟨a,b,e,f⟩,u,v,w,z⟩ := h
  exact ⟨⟨a.symm,e.symm,b.symm,f.symm⟩,w,z,u,v⟩

lemma swap_weight {c d : Seg} (h : Generic c d) : weight c d % 2 = weight d c % 2 := by
  have flip {x y : Point} (e : x.x ≠ y.x) : ltI x y + ltI y x = 1 := by
    unfold ltI
    split_ifs <;> omega
  obtain ⟨⟨a,b,e,f⟩,_⟩ := h
  have := flip a
  have := flip b
  have := flip e
  have := flip f
  unfold weight
  omega

lemma swap_count (c d : Seg) : count c d = count d c := by
  simp only [count,crosses,and_comm]

def rev (c : Seg) : Seg := ⟨c.b,c.a⟩
lemma rev_det (c : Seg) (p : Point) : det (rev c) p = -det c p := by
  unfold det rev
  dsimp
  ring

lemma Generic.turn {c d : Seg} (h : Generic c d) : Generic (rev c) d := by
  obtain ⟨⟨a,b,e,f⟩,u,v,w,z⟩ := h
  exact ⟨⟨e,f,a,b⟩,by rw [rev_det]; exact neg_ne_zero.mpr u,
    by rw [rev_det]; exact neg_ne_zero.mpr v,z,w⟩

lemma rev_count (c d : Seg) : count (rev c) d = count c d := by
  have k : crosses (rev c) d ↔ crosses c d := by
    unfold crosses straddle
    rw [rev_det,rev_det]
    dsimp [rev]
    omega
  simp only [count,k]

lemma rev_weight (c d : Seg) : weight (rev c) d = weight c d := by
  have flip (x : Point) : over (rev c) x = over c x := by
    unfold over
    rw [rev_det]
    simp [rev,or_comm]
  unfold weight
  rw [flip,flip]
  dsimp [rev]
  omega

lemma sweep_up {c d : Seg} (h : Generic c d) (p : c.a.x < c.b.x) (q : d.a.x < d.b.x) :
    count c d = weight c d % 2 := by
  rcases lt_or_gt_of_ne h.1.1 with e|e
  · exact rising h p q e
  rw [swap_count,swap_weight h]
  exact rising h.swap q p e

lemma sweep_one {c d : Seg} (h : Generic c d) (p : c.a.x ≠ c.b.x) (q : d.a.x < d.b.x) :
    count c d = weight c d % 2 := by
  rcases lt_or_gt_of_ne p with e|e
  · exact sweep_up h e q
  rw [← rev_count c,← rev_weight c]
  exact sweep_up h.turn e q

theorem segment_formula {c d : Seg} (h : Generic c d)
    (p : c.a.x ≠ c.b.x) (q : d.a.x ≠ d.b.x) : count c d = weight c d % 2 := by
  rcases lt_or_gt_of_ne q with e|e
  · exact sweep_one h p e
  rw [swap_count,swap_weight h,← rev_count d,← rev_weight d,swap_count,swap_weight h.swap.turn]
  exact sweep_one h.swap.turn.swap p e

variable [Binary K]

def before (K : Type) [Field K] (x y : Point) : K := ltI x y
def height (K : Type) [Field K] (C : List Seg) (p : Point) : K :=
  (C.map fun c => (over c p : K)).sum

omit [Binary K] [DecidableEq K] [Field K] in
lemma nonvert {C : List Seg} {x y : Point} (h : Path x y C) :
    ∀ c ∈ C, c.a.x ≠ c.b.x := by
  induction h with
  | nil => simp
  | step ne _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|e
    · exact ne
    exact ih _ e

omit [DecidableEq K] in
lemma telescope {C : List Seg} {x y : Point} (h : Path x y C) (f : Point → K) :
    (C.map fun c => f c.a + f c.b).sum = f x + f y := by
  induction h with
  | nil => simp [Binary.twice]
  | @step x y z D ne h ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [add_assoc,← add_assoc (f y),Binary.twice,zero_add]

omit [DecidableEq K] in
lemma against {D : List Seg} {z t : Point} (k : Path z t D) (c : Seg) (p : c.a.x ≠ c.b.x)
    (s : ∀ d ∈ D, Generic c d) :
    ((D.map fun d => count c d).sum : K) =
      ((before K c.a z + before K c.a t) + (before K c.b z + before K c.b t)) +
      ((over c z : K) + over c t) + (height K D c.a + height K D c.b) := by
  rw [← telescope k (before K c.a),← telescope k (before K c.b),
    ← telescope k (fun a => (over c a : K))]
  unfold height
  simp only [← List.sum_map_add,Nat.cast_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro d hd
  simp only [Function.comp_apply,segment_formula (s d hd) p (nonvert k _ hd),
    cast_parity,weight,Nat.cast_add,before]
  ring

def endTerm (K : Type) [Field K] (C : List Seg) (x y i : Point) : K :=
  before K x i + before K y i + height K C i

omit [DecidableEq K] in
theorem crossing_formula {C D : List Seg} {x y z t : Point} (h : Path x y C) (k : Path z t D)
    (s : ∀ c ∈ C, ∀ d ∈ D, Generic c d) :
    (hitsList C D : K) = endTerm K C x y z + endTerm K C x y t +
      (height K D x + height K D y) := by
  let f := fun i => before K i z + before K i t
  have e : (hitsList C D : K) =
      f x + f y + (height K C z + height K C t) + (height K D x + height K D y) := by
    rw [← telescope h f,← telescope h (height K D)]
    unfold hitsList height
    simp only [← List.sum_map_add,Nat.cast_list_sum,List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    rw [List.sum_map_add]
    exact against (K:=K) k c (nonvert h _ hc) (s c hc)
  rw [e]
  unfold endTerm
  dsimp [f]
  ring


def hits (D : On r s E) (z : Pair ℕ) : ℕ :=
  hitsList (D.pieces z.1) (D.pieces z.2)

def oddSet (D : On r s E) :=
  (E ×ˢ E).filter fun z => apart z ∧ hits D z % 2 = 1
def array (K : Type) [Field K] (D : On r s E) (i p k q : ℕ) : K :=
  endTerm K (D.pieces (i,p)) (D.left i) (D.right p) (D.left k) +
  endTerm K (D.pieces (i,p)) (D.left i) (D.right p) (D.right q) +
  (height K (D.pieces (k,q)) (D.left i) + height K (D.pieces (k,q)) (D.right p))

omit [DecidableEq K] in
lemma actual (D : On r s E) {i p k q : ℕ}
    (he : (i,p) ∈ E) (hg : (k,q) ∈ E) (hi : i ≠ k) (hp : p ≠ q) :
    array K D i p k q = (hits D ((i,p),(k,q)) : K) :=
  (crossing_formula (D.path _ he) (D.path _ hg) (D.general _ he _ hg ⟨hi,hp⟩)).symm

omit [DecidableEq K] [Binary K] in
lemma before_swap {x y : Point} (h : x.x ≠ y.x) : before K x y + before K y x = 1 := by
  rcases lt_or_gt_of_ne h with ht|ht
  · simp [before,ltI,ht,not_lt_of_ge ht.le]
  simp [before,ltI,ht,not_lt_of_ge ht.le]

omit [DecidableEq K] in
lemma array_bit (D : On r s E) (i p k q : ℕ) :
    array K D i p k q = 0 ∨ array K D i p k q = 1 := by
  let bit := fun x : K => x = 0 ∨ x = 1
  have add : ∀ x y, bit x → bit y → bit (x+y) := by
    intro x y a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp [bit,Binary.twice]
  have nat (n : ℕ) : bit (n : K) := by
    rw [← cast_parity]
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h,bit]
  have walk (C : List Seg) (z : Point) : bit (height K C z) := by
    induction C with
    | nil => simp [bit,height]
    | cons c C ih => exact add _ _ (nat (over c z)) ih
  have E (C : List Seg) (x y z : Point) : bit (endTerm K C x y z) :=
    add _ _ (add _ _ (nat _) (nat _)) (walk _ _)
  exact add _ _ (add _ _ (E _ _ _ _) (E _ _ _ _)) (add _ _ (walk _ _) (walk _ _))

omit [DecidableEq K] in
lemma array_flip (D : On r s E) (i p k q : ℕ) :
    array K D i p k q + array K D k q i p =
      (before K (D.left i) (D.left k) + before K (D.left k) (D.left i)) +
      (before K (D.left i) (D.right q) + before K (D.right q) (D.left i)) +
      (before K (D.right p) (D.left k) + before K (D.left k) (D.right p)) +
      (before K (D.right p) (D.right q) + before K (D.right q) (D.right p)) := by
  -- The four height corrections occur in pairs.
  have cancel (x y z t : K) : x + y + z + t + (x + y + z + t) = 0 := Binary.twice _
  unfold array endTerm
  have ee := cancel
    (height K (D.pieces (i,p)) (D.left k))
    (height K (D.pieces (i,p)) (D.right q))
    (height K (D.pieces (k,q)) (D.left i))
    (height K (D.pieces (k,q)) (D.right p))
  refine Eq.trans ?_ (add_zero _)
  rw [← ee]
  ring

omit [DecidableEq K] in
lemma flip_at (D : On r s E) {i p k q : ℕ}
    (hi : i ∈ labels r) (hp : p ∈ labels s) (hk : k ∈ labels r) (hq : q ∈ labels s)
    (ne : p ≠ q) :
    array K D i p k q + array K D k q i p = if i = k then 1 else 0 := by
  rw [array_flip,before_swap (D.disj _ hi _ hq),before_swap (Ne.symm (D.disj _ hk _ hp)),
    before_swap (D.injR _ hp _ hq ne)]
  by_cases e : i = k
  · subst k; rw [Binary.twice,zero_add,Binary.twice,zero_add,if_pos rfl]
  rw [if_neg e,before_swap (D.injL _ hi _ hk e),Binary.twice,zero_add,Binary.twice]


def transfer (D : On r s E) (lab : ℕ → K) : Test K :=
  fun x u y v => array K D (Function.invFun lab x) (Function.invFun lab u)
    (Function.invFun lab y) (Function.invFun lab v)

omit [DecidableEq K] [Binary K] in
lemma has_terms (D : On r s E) (lab : ℕ → K) (A B : Finset K) :
    VertexTerms A B (transfer D lab) := by
  let I := Function.invFun lab
  refine ⟨fun u y v => height K (D.pieces (I y,I v)) (D.right (I u)),
    fun x y v => height K (D.pieces (I y,I v)) (D.left (I x)),
    fun x u v => endTerm K (D.pieces (I x,I u)) (D.left (I x)) (D.right (I u)) (D.right (I v)),
    fun x u y => endTerm K (D.pieces (I x,I u)) (D.left (I x)) (D.right (I u)) (D.left (I y)),?_⟩
  intro x _ u _ y _ v _
  dsimp [transfer,array,I]
  ring

omit [DecidableEq K] [Binary K] in
lemma transfer_at (D : On r s E) {lab : ℕ → K} (inj : Function.Injective lab)
    (i p k q : ℕ) : transfer D lab (lab i) (lab p) (lab k) (lab q) = array K D i p k q := by
  unfold transfer
  simp only [Function.leftInverse_invFun inj _]

lemma twice_once (E : Finset (Edge ℕ)) (w : Pair ℕ → ℕ)
    (sym : ∀ z, w z = w z.swap) (zero : ∀ e, w (e,e) = 0) :
    ∑ z ∈ E ×ˢ E, w z = 2 * once E w := by
  let f : Pair ℕ → ℕ := fun z => if first z then w z else 0
  have revSum : (∑ z ∈ E ×ˢ E, f z.swap) = ∑ z ∈ E ×ˢ E, f z :=
    sum_bij' (fun z _ => z.swap) (fun z _ => z.swap)
      (fun _ h => mem_product.mpr (mem_product.mp h).symm)
      (fun _ h => mem_product.mpr (mem_product.mp h).symm)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have splitSum : ∑ z ∈ E ×ˢ E, w z = ∑ z ∈ E ×ˢ E, (f z + f z.swap) := by
    refine sum_congr rfl ?_
    rintro ⟨⟨i,p⟩,k,q⟩ _
    let z : Pair ℕ := ((i,p),(k,q))
    change w z = f z + f z.swap
    by_cases eq : (i,p) = (k,q)
    · have h : w z = 0 := by dsimp [z];rw [eq,zero]
      simp [f,← sym z,h]
    simp only [Prod.mk.injEq] at eq
    have e : first z.swap ↔ ¬first z := by dsimp [z,first]; omega
    by_cases h : first z
    · simp [f,h,e]
    simp [f,h,e,sym z]
  rw [splitSum,sum_add_distrib,revSum,two_mul]
  rfl

lemma symmetric_list (C D : List Seg) : hitsList C D = hitsList D C := by
  unfold hitsList
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [List.map_cons,List.sum_cons,List.sum_map_add,ih]
    congr 2
    exact List.map_congr_left (fun d _ => swap_count c d)

lemma double_total (E : Finset (Edge ℕ)) (A : Edge ℕ → List Seg) :
    ∑ z ∈ E ×ˢ E, cost A z = 2 * once E (cost A) := by
  apply twice_once
  · intro z
    simp only [cost,Prod.fst_swap,Prod.snd_swap]
    rw [symmetric_list (A z.1)]
    by_cases h : z.1 = z.2
    · simp [h]
    simp [h,Ne.symm h]
  exact fun e => if_pos rfl

lemma double_odd (E : Finset (Edge ℕ)) (A : Edge ℕ → List Seg) :
    ∑ z ∈ E ×ˢ E, bitCost A z = 2 * once E (bitCost A) := by
  apply twice_once
  · intro z
    have e : apart z.swap ↔ apart z := by
      dsimp [apart]
      omega
    simp only [bitCost,e,Prod.fst_swap,Prod.snd_swap,symmetric_list (A z.1) (A z.2)]
  intro e
  simp [bitCost,apart]


lemma odd_le (D : On r s E) : once E (bitCost D.pieces) ≤ once E (cost D.pieces) := by
  unfold once
  apply sum_nat_le
  intro z _
  split
  · unfold bitCost cost
    split
    · rename_i h
      have ne : z.1 ≠ z.2 := fun e => h.1.1 (congrArg Prod.fst e)
      rw [if_neg ne]
      omega
    exact Nat.zero_le _
  exact le_rfl

theorem lower_from_route {H : Finset (Edge ℕ)} (D : On r s (full r s \ H))
    (hr : 0 < r) (hs : 0 < s) (sub : H ⊆ full r s)
    (distinct : Set.InjOn Prod.fst (↑H : Set (Edge ℕ))) (le : H.card ≤ 2*r)
    (lab : ℕ → K) (inj : Function.Injective lab) (J : Frame ((labels s).image lab)) :
    (r*s-H.card/2)*(r*s-(H.card+1)/2) ≤ once (full r s \ H) (bitCost D.pieces) := by
  let A := (labels r).image lab
  let B := (labels s).image lab
  let R := transfer D lab
  have rows : ∀ x ∈ A, Tournament B (fun u v => R x u x v) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    constructor
    · intro u _ v _
      exact array_bit _ _ _ _ _
    intro u hu v hv ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    unfold R
    rw [transfer_at D inj,transfer_at D inj,
      flip_at D hi hp hi hq (fun h => ne (congrArg lab h)),if_pos rfl]
  have card (n : ℕ) : ((labels n).image lab).card = 2*n+1 := by
    rw [card_image_of_injective _ inj,labels,card_range]

  let row := fun e : Edge ℕ => lab e.1
  let M := H.image row
  have cm : M.card = H.card :=
    card_image_of_injOn (fun _ he _ hd q => distinct he hd (inj q))
  have subm : M ⊆ A := by
    intro i z
    obtain ⟨e,he,rfl⟩ := mem_image.mp z
    exact mem_image_of_mem _ (mem_product.mp (sub he)).1
  have ch : ∀ i, ∃ z : K, ∀ e ∈ H, row e = i → lab e.2 = z := by
    intro i
    by_cases m : i ∈ M
    · obtain ⟨e,he,rfl⟩ := mem_image.mp m
      refine ⟨lab e.2,fun a ha eq => ?_⟩
      have same : a = e := distinct ha he (inj eq)
      rw [same]
    exact ⟨0,fun e he eq => (m (mem_image.mpr ⟨e,he,eq⟩)).elim⟩
  let c := fun i => (ch i).choose
  have val (e : Edge ℕ) (he : e ∈ H) : lab e.2 = c (row e) :=
    (ch _).choose_spec e he rfl
  have cs (i : K) (mi : i ∈ M) : c i ∈ B := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp mi
    rw [← val e he]
    exact mem_image_of_mem _ (mem_product.mp (sub he)).2
  obtain ⟨f,fm,cf⟩ := exists_subset_card_eq (show H.card/2 ≤ M.card by omega)
  let g := M \ f
  have cg : g.card = (H.card+1)/2 := by
    dsimp [g]; rw [card_sdiff_of_subset fm,cf,cm]; omega
  have un : f ∪ g = M := by
    ext i
    simp only [g,mem_union,mem_sdiff]
    exact ⟨fun e => e.elim (@fm i) And.left,fun m => or_iff_not_imp_left.mpr (fun h => ⟨m,h⟩)⟩
  have ok : DataOK r s A B f g c R := by
    refine ⟨hr,hs,card r,card s,Subset.trans fm subm,Subset.trans sdiff_subset subm,
      by omega,by omega,?_,by rw [un]; exact cs,vertex_cycle (card r) (card s)
        (has_terms D lab A B),rows⟩
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have main := field_bound ok J
  rw [cf,cg] at main
  let mapPair := fun z : Pair ℕ => ((lab z.1.1,lab z.1.2),(lab z.2.1,lab z.2.2))
  have c' : (support A B f g c R).card ≤ (oddSet D).card := by
    apply card_le_card_of_surjOn mapPair
    rintro ⟨⟨x,u⟩,y,v⟩ hz
    obtain ⟨hZ,hf,hg,ne,nq,nz⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hZ
    obtain ⟨hx,hu⟩ := mem_product.mp h₁
    obtain ⟨hy,hv⟩ := mem_product.mp h₂
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    have here (x : Edge ℕ) (a : x ∈ full r s) (b : lab x.1 ∈ f ∪ g → lab x.2 ≠ c (lab x.1)) :
        x ∈ full r s \ H := by
      rw [un] at b
      exact mem_sdiff.mpr ⟨a,fun h => b (mem_image_of_mem row h) (val x h)⟩
    have e := here (i,p) (mem_product.mpr ⟨hi,hp⟩) hf
    have l := here (k,q) (mem_product.mpr ⟨hk,hq⟩) hg
    have n : i ≠ k := fun h => ne (congrArg lab h)
    have t : p ≠ q := fun h => nq (congrArg lab h)
    refine ⟨((i,p),(k,q)),mem_filter.mpr ⟨mem_product.mpr ⟨e,l⟩,⟨n,t⟩,?_⟩,rfl⟩
    change transfer D lab (lab i) (lab p) (lab k) (lab q) ≠ 0 at nz
    rw [transfer_at D inj,actual D e l n t,← cast_parity] at nz
    rcases Nat.mod_two_eq_zero_or_one (hits D ((i,p),(k,q))) with z|z
    · rw [z,Nat.cast_zero] at nz
      contradiction
    exact z

  have d : (oddSet D).card = 2 * once (full r s \ H) (bitCost D.pieces) := by
    unfold oddSet
    rw [card_filter]
    exact double_odd _ _
  rw [d] at c'
  omega

open Coordinates
local instance : DecidableEq RatF := Classical.typeDecidableEq RatF

theorem deletion : DeletionClaim := by
  intro r s hr hs H sub distinct le E D
  exact ⟨lower_from_route D (by omega) (by omega) sub distinct le lab lab_inj (make s),odd_le D⟩

#print axioms M3.Plane.deletion
end Plane

/-! ## Upper bound. Label the three holes 0, 1, 2, and split the intact vertices. -/
namespace Plane
abbrev Tag := Fin 5

def mult (r : ℕ) (a : Tag) := if a.val < 3 then 1 else r-1
def live (a b : Tag) : Bool := !(decide (a = b) && decide (a.val < 3))

structure Groups (r : ℕ) (U : ℕ → Tag) : Prop where
  sizes : ∀ a, ((labels r).filter (fun i => U i = a)).card = mult r a
  single : ∀ i ∈ labels r, ∀ k ∈ labels r, i ≠ k → U i = U k → 3 ≤ (U i).val

lemma group_three (hr : 2 ≤ r) {x y z : ℕ} (hx : x ∈ labels r) (hy : y ∈ labels r)
    (hz : z ∈ labels r) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ U, Groups r U ∧ ∀ i ∈ labels r,
        (U i = 0 ↔ i = x) ∧ (U i = 1 ↔ i = y) ∧ (U i = 2 ↔ i = z) := by
  let A := ((labels r).erase x |>.erase y).erase z
  have hA (i : ℕ) : i ∈ A ↔ i ≠ z ∧ i ≠ y ∧ i ≠ x ∧ i ∈ labels r := by
    simp only [A,mem_erase]
  have ca : A.card = 2*(r-1) := by
    have hy' := mem_erase.mpr ⟨Ne.symm xy,hy⟩
    have hz' := mem_erase.mpr ⟨Ne.symm yz,mem_erase.mpr ⟨Ne.symm xz,hz⟩⟩
    dsimp [A]
    rw [card_erase_of_mem hz',card_erase_of_mem hy',card_erase_of_mem hx,labels,card_range]
    omega
  obtain ⟨S,hS,cs⟩ := exists_subset_card_eq (show r-1 ≤ A.card by omega)
  let U := fun i => (if i = x then 0 else if i = y then 1 else if i = z then 2
    else if i ∈ S then 3 else 4 : Tag)
  have zero (i : ℕ) : U i = 0 ↔ i = x := by
    dsimp only [U]; split_ifs <;> simp [*] <;> omega
  have one (i : ℕ) : U i = 1 ↔ i = y := by
    dsimp only [U]; split_ifs <;> simp [*]; omega
  have two (i : ℕ) : U i = 2 ↔ i = z := by
    dsimp only [U]; split_ifs <;> simp [*]
  have d3 : (labels r).filter (fun i => U i = 3) = S := by
    ext i
    rw [mem_filter]
    constructor
    · rintro ⟨hi,e⟩
      by_contra m
      dsimp [U] at e
      split_ifs at e <;> first | omega | contradiction
    intro h
    obtain ⟨u,v,w,t⟩ := (hA i).mp (hS h)
    exact ⟨t,by simp [U,u,v,w,h]⟩
  have d4 : (labels r).filter (fun i => U i = 4) = A \ S := by
    ext i
    rw [mem_filter,mem_sdiff,hA]
    dsimp [U]
    split_ifs <;> simp [*]
  refine ⟨U,⟨?_,?_⟩,fun i _ => ⟨zero i,one i,two i⟩⟩
  · intro a
    have z0 : (labels r).filter (fun i => U i = 0) = {x} := by
      ext i; rw [mem_filter,zero,mem_singleton]; exact ⟨And.right,fun e => ⟨e.symm ▸ hx,e⟩⟩
    have z1 : (labels r).filter (fun i => U i = 1) = {y} := by
      ext i; rw [mem_filter,one,mem_singleton]; exact ⟨And.right,fun e => ⟨e.symm ▸ hy,e⟩⟩
    have z2 : (labels r).filter (fun i => U i = 2) = {z} := by
      ext i; rw [mem_filter,two,mem_singleton]; exact ⟨And.right,fun e => ⟨e.symm ▸ hz,e⟩⟩
    have c4 : (A \ S).card = r-1 := by rw [card_sdiff_of_subset hS,ca]; omega
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by revert a; decide
    rcases this with rfl|rfl|rfl|rfl|rfl
    · rw [z0,card_singleton]; rfl
    · rw [z1,card_singleton]; rfl
    · rw [z2,card_singleton]; rfl
    · rw [d3,cs]; rfl
    rw [d4,c4]; rfl
  intro i _ k _ ne h
  by_contra lt
  have : U i = 0 ∨ U i = 1 ∨ U i = 2 :=
    (by decide : ∀ a : Tag, ¬3 ≤ a.val → a = 0 ∨ a = 1 ∨ a = 2) (U i) lt
  rcases this with e|e|e
  · exact ne (((zero i).mp e).trans ((zero k).mp (h.symm.trans e)).symm)
  · exact ne (((one i).mp e).trans ((one k).mp (h.symm.trans e)).symm)
  exact ne (((two i).mp e).trans ((two k).mp (h.symm.trans e)).symm)

def Fit (r s : ℕ) (U V : ℕ → Tag) (E : Finset (Edge ℕ)) : Prop :=
  E = (full r s).filter fun e => live (U e.1) (V e.2)

lemma fit_three {H : Finset (Edge ℕ)} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (sub : H ⊆ full r s) (ch : H.card = 3)
    (hl : Set.InjOn Prod.fst (↑H : Set (Edge ℕ)))
    (ht : Set.InjOn Prod.snd (↑H : Set (Edge ℕ))) :
    ∃ U V, Groups r U ∧ Groups s V ∧ Fit r s U V (full r s \ H) := by
  obtain ⟨e,f,g,ef,eg,fg,eq⟩ := card_eq_three.mp ch
  have he : e ∈ H := by rw [eq]; simp
  have hf : f ∈ H := by rw [eq]; simp
  have hg : g ∈ H := by rw [eq]; simp
  obtain ⟨a,b⟩ := mem_product.mp (sub he)
  obtain ⟨c,d⟩ := mem_product.mp (sub hf)
  obtain ⟨u,v⟩ := mem_product.mp (sub hg)
  obtain ⟨U,GU,lu⟩ := group_three hr a c u (fun t => ef (hl he hf t))
    (fun t => eg (hl he hg t)) (fun t => fg (hl hf hg t))
  obtain ⟨V,GV,lv⟩ := group_three hs b d v (fun t => ef (ht he hf t))
    (fun t => eg (ht he hg t)) (fun t => fg (ht hf hg t))
  refine ⟨U,V,GU,GV,?_⟩
  unfold Fit
  ext w
  rw [mem_sdiff,mem_filter]
  by_cases hw : w ∈ full r s
  · obtain ⟨i,j⟩ := mem_product.mp hw
    have test (x y : Tag) : live x y = true ↔
        ¬((x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 2)) := by
      revert x y; decide
    simp only [test,(lu _ i).1,(lu _ i).2.1,(lu _ i).2.2,(lv _ j).1,
      (lv _ j).2.1,(lv _ j).2.2,eq,mem_insert,mem_singleton,Prod.ext_iff]
  simp [hw]

/-! ## Mixed orientations survive integer perturbation -/
abbrev Sites := ℕ → Point

def addP (a b : Point) : Point := ⟨a.x+b.x,a.y+b.y⟩
def scaleP (t : ℤ) (a : Point) : Point := ⟨t*a.x,t*a.y⟩
def mix (t : ℤ) (a b : Point) := addP (scaleP t a) b
def turn (a b c : Point) : ℤ := det ⟨a,b⟩ c

lemma cyclic (a b c : Point) : turn a b c = turn b c a := by unfold turn det; ring
lemma neg_turn (a b c : Point) : turn a b c = -turn b a c := by unfold turn det; ring

/-- An elementary eventuality predicate with a single integer scale. -/
def Late (P : ℤ → Prop) := ∃ N : ℤ, ∀ t : ℤ, N < t → P t

theorem Late.fixed {P : ℤ → Prop} (h : ∀ t, P t) : Late P := ⟨0,fun t _ => h t⟩
theorem Late.mono {P Q : ℤ → Prop} (h : Late P) (f : ∀ t, P t → Q t) : Late Q := by
  obtain ⟨N,b⟩ := h
  exact ⟨N,fun t lt => f t (b t lt)⟩
theorem Late.both {P Q : ℤ → Prop} (h : Late P) (k : Late Q) :
    Late (fun t => P t ∧ Q t) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨max a b,fun t lt => ⟨ha t (lt_of_le_of_lt (le_max_left _ _) lt),
    hb t (lt_of_le_of_lt (le_max_right _ _) lt)⟩⟩
theorem Late.get {P : ℤ → Prop} (h : Late P) : ∃ t, P t := by
  obtain ⟨N,b⟩ := h
  exact ⟨N+1,b _ (by omega)⟩
theorem all_late {ι : Type} (X : Finset ι) {P : ℤ → ι → Prop}
    (h : ∀ i ∈ X, Late (fun t => P t i)) : Late (fun t => ∀ i ∈ X, P t i) := by
  classical
  induction X using Finset.induction_on with
  | empty => exact Late.fixed (by simp)
  | @insert a X ha ih =>
    apply ((h a (mem_insert_self ..)).both (ih (fun _ hi => h _ (mem_insert_of_mem hi)))).mono
    intro t d i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact d.1
    exact d.2 i hi

def pos (z : ℤ) : Bool := decide (0 < z)
def Keeps (x y : ℤ) : Prop := x ≠ 0 ∧ pos x = pos y

lemma Keeps.trans {x y z : ℤ} (h : Keeps x y) (k : Keeps y z) : Keeps x z :=
  ⟨h.1,h.2.trans k.2⟩

lemma dominant (a b c : ℤ) (ha : a ≠ 0) :
    Late (fun t => Keeps (t*(t*a+b)+c) a) := by
  refine ⟨max (max 0 (max b (-b))) (max c (-c)),fun t ht => ?_⟩
  have ht0 : 0 < t := by omega
  have ht₃ : c < t := by omega
  have ht₄ : -c < t := by omega
  have ht₁ : b < t := by omega
  have ht₂ : -b < t := by omega
  rcases lt_or_gt_of_ne ha with hn|hp
  · have k : t*a ≤ t*(-1) := mul_le_mul_of_nonneg_left (by omega) ht0.le
    have m : t*(t*a+b) ≤ t*(-1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
    have j : t*(t*a+b)+c < 0 := by linarith
    exact ⟨j.ne,by simp [pos,not_lt_of_ge j.le,not_lt_of_ge hn.le]⟩
  have k : t*1 ≤ t*a := mul_le_mul_of_nonneg_left (by omega) ht0.le
  have m : t*1 ≤ t*(t*a+b) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have j : 0 < t*(t*a+b)+c := by linarith
  exact ⟨j.ne',by simp [pos,j,hp]⟩

lemma affine (a b : ℤ) (ha : a ≠ 0) :
    Late (fun t => Keeps (t*a+b) a) := by
  refine ⟨max 0 (max b (-b)),fun t ht => ?_⟩
  have ht0 : 0 < t := by omega
  have ht₁ : b < t := by omega
  have ht₂ : -b < t := by omega
  rcases lt_or_gt_of_ne ha with hn|hp
  · have k : t*a ≤ t*(-1) := mul_le_mul_of_nonneg_left (by omega) ht0.le
    have j : t*a+b < 0 := by linarith
    exact ⟨j.ne,by simp [pos,not_lt_of_ge j.le,not_lt_of_ge hn.le]⟩
  have k : t*1 ≤ t*a := mul_le_mul_of_nonneg_left (by omega) ht0.le
  have j : 0 < t*a+b := by linarith
  exact ⟨j.ne',by simp [pos,j,hp]⟩

lemma mix_sep (a b d e : Point) (h : a.x ≠ b.x) :
    Late (fun t => (mix t a d).x ≠ (mix t b e).x) := by
  apply (affine (a.x-b.x) (d.x-e.x) (sub_ne_zero.mpr h)).mono
  intro t ht eq
  apply ht.1
  calc
    _ = (mix t a d).x - (mix t b e).x := by simp only [mix,addP,scaleP]; ring
    _ = 0 := sub_eq_zero.mpr eq

lemma mix_turn (a b c d e f : Point) (h : turn a b c ≠ 0) :
    Late (fun t => Keeps (turn (mix t a d) (mix t b e) (mix t c f)) (turn a b c)) := by
  let w := turn (addP a d) (addP b e) (addP c f) - turn a b c - turn d e f
  apply (dominant _ w (turn d e f) h).mono
  intro t ht
  rw [show turn (mix t a d) (mix t b e) (mix t c f) = t*(t*turn a b c+w)+turn d e f by
    simp only [w,turn,det,addP,mix,scaleP]; ring]
  exact ht

/-- Sheared by (x,y) ↦ (x+2y,y). -/
def L0 (a : Tag) : Point :=
  match a.val with
  | 0 => ⟨-82,-42⟩
  | 1 => ⟨42,25⟩
  | 2 => ⟨38,14⟩
  | 3 => ⟨39,18⟩
  | _ => ⟨-29,-17⟩
def R0 (a : Tag) : Point :=
  match a.val with
  | 0 => ⟨35,15⟩
  | 1 => ⟨47,14⟩
  | 2 => ⟨46,29⟩
  | 3 => ⟨24,6⟩
  | _ => ⟨54,36⟩
def LD (a : Tag) : Point :=
  if a = 3 then ⟨-1,0⟩ else if a = 4 then ⟨5,3⟩ else ⟨3,1⟩
def RD (a : Tag) : Point :=
  if a = 3 then ⟨-1,0⟩ else if a = 4 then ⟨1,1⟩ else ⟨3,1⟩

abbrev Roots := Tag → Point
def source (A D B : Roots) (a b j : Tag) : ℤ :=
  turn (A a) (if a = b then addP (A a) (D a) else A b) (B j)
def separated (A D B : Roots) :=
  (∀ a b : Tag, a ≠ b → (A a).x ≠ (A b).x) ∧ (∀ a, (D a).x ≠ 0) ∧
  (∀ a b, (A a).x ≠ (B b).x) ∧ (∀ a b j, source A D B a b j ≠ 0)

set_option maxHeartbeats 1000000 in
lemma seedL : separated L0 LD R0 := by unfold separated; decide
set_option maxHeartbeats 1000000 in
lemma seedR : separated R0 RD L0 := by unfold separated; decide

def clone (A D : Roots) (U : ℕ → Tag) (t : ℤ) (i : ℕ) :=
  mix t (A (U i)) (scaleP i (D (U i)))
def reverseIf (e b : Bool) := if e then !b else b
def reversed (U : ℕ → Tag) (i k : ℕ) := decide (U i = U k ∧ k < i)
def Shape (r s : ℕ) (A D B : Roots) (U V : ℕ → Tag) (l m : Sites) :=
  (∀ i ∈ labels r, ∀ k ∈ labels r, i ≠ k → (l i).x ≠ (l k).x) ∧
  (∀ i ∈ labels r, ∀ p ∈ labels s, (l i).x ≠ (m p).x) ∧
  (∀ i ∈ labels r, ∀ k ∈ labels r, ∀ p ∈ labels s, i ≠ k →
    turn (l i) (l k) (m p) ≠ 0 ∧
    pos (turn (l i) (l k) (m p)) =
      reverseIf (reversed U i k) (pos (source A D B (U i) (U k) (V p))))

variable {U V : ℕ → Tag} {A D B F : Roots}
lemma clone_turn (ok : separated A D B) (i k p : ℕ) (ne : i ≠ k) :
    Late (fun t => turn (clone A D U t i) (clone A D U t k) (clone B F V t p) ≠ 0 ∧
    pos (turn (clone A D U t i) (clone A D U t k) (clone B F V t p)) =
      reverseIf (reversed U i k) (pos (source A D B (U i) (U k) (V p)))) := by
  have hn := ok.2.2.2 (U i) (U k) (V p)
  by_cases e : U i = U k
  · let d := source A D B (U i) (U k) (V p)
    let w := turn (scaleP i (D (U i))) (scaleP k (D (U i))) (scaleP p (F (V p)))
    have ne' : (k:ℤ)-i ≠ 0 := by omega
    have leading : ((k:ℤ)-i)*d ≠ 0 := mul_ne_zero ne' hn
    apply (affine _ w leading).mono
    intro t h
    have expand : turn (clone A D U t i) (clone A D U t k) (clone B F V t p) =
        t*(((k:ℤ)-i)*d)+w := by
      simp only [clone,w,d,source,← e,if_true,turn,det,mix,scaleP,addP]
      ring
    rw [expand]
    refine ⟨h.1,h.2.trans ?_⟩
    change pos _ = reverseIf (reversed U i k) (pos d)
    have nz : d ≠ 0 := hn
    rcases lt_or_gt_of_ne ne with lo|hi
    · have gt : 0 < (k:ℤ)-i := by omega
      rcases lt_or_gt_of_ne nz with l|r
      · have m := mul_neg_of_pos_of_neg gt l
        simp [pos,reverseIf,reversed,e,not_lt_of_ge lo.le,not_lt_of_ge m.le,not_lt_of_ge l.le]
      simp [pos,reverseIf,reversed,e,not_lt_of_ge lo.le,mul_pos gt r,r]
    have lt : (k:ℤ)-i < 0 := by omega
    rcases lt_or_gt_of_ne nz with l|r
    · simp [pos,reverseIf,reversed,e,hi,mul_pos_of_neg_of_neg lt l,not_lt_of_ge l.le]
    have m := mul_neg_of_neg_of_pos lt r
    simp [pos,reverseIf,reversed,e,hi,not_lt_of_ge m.le,r]
  unfold source at hn
  rw [if_neg e] at hn
  simpa only [clone,source,if_neg e,reversed,e,false_and,decide_false,reverseIf,Bool.false_eq_true,
    if_false,Keeps] using mix_turn _ _ _ (scaleP i (D (U i))) (scaleP k (D (U k)))
      (scaleP p (F (V p))) hn

lemma clone_shape (r s : ℕ) (U V : ℕ → Tag) (ok : separated A D B) (F : Roots) :
    Late (fun t => Shape r s A D B U V (clone A D U t) (clone B F V t)) := by
  unfold Shape
  apply Late.both
  · apply all_late; intro i _
    apply all_late; intro k _
    by_cases ne : i = k
    · exact Late.fixed fun _ h => (h ne).elim
    by_cases e : U i = U k
    · apply Late.fixed
      intro t _ he
      simp only [clone,← e,mix,addP,scaleP,add_right_inj] at he
      have h : (i:ℤ) = k := mul_right_cancel₀ (ok.2.1 (U i)) he
      omega
    exact (mix_sep _ _ (scaleP i (D (U i))) (scaleP k (D (U k))) (ok.1 _ _ e)).mono
      (fun _ h _ => h)
  apply Late.both
  · apply all_late; intro i _
    apply all_late; intro p _
    exact mix_sep _ _ _ _ (ok.2.2.1 (U i) (V p))
  apply all_late; intro i _
  apply all_late; intro k _
  apply all_late; intro p _
  by_cases ne : i = k
  · exact Late.fixed fun _ h => (h ne).elim
  exact (clone_turn (U:=U) (V:=V) (F:=F) ok i k p ne).mono fun _ h _ => h

def perturb (l l' : Sites) (t : ℤ) (i : ℕ) := mix t (l i) (l' i)

lemma shape_shift {l m : Sites} (ok : Shape r s A D B U V l m) (l' m' : Sites) :
    Late (fun t => Shape r s A D B U V (perturb l l' t) (perturb m m' t)) := by
  unfold Shape
  apply Late.both
  · apply all_late; intro i hi
    apply all_late; intro k hk
    by_cases ne : i = k
    · exact Late.fixed fun _ h => (h ne).elim
    exact (mix_sep _ _ (l' i) (l' k) (ok.1 i hi k hk ne)).mono (fun _ h _ => h)
  apply Late.both
  · apply all_late; intro i hi
    apply all_late; intro p hp
    exact mix_sep _ _ _ _ (ok.2.1 _ hi _ hp)
  apply all_late; intro i hi
  apply all_late; intro k hk
  apply all_late; intro p hp
  by_cases ne : i = k
  · exact Late.fixed fun _ h => (h ne).elim
  obtain ⟨hn,he⟩ := ok.2.2 i hi k hk p hp ne
  exact (mix_turn _ _ _ (l' i) (l' k) (m' p) hn).mono fun _ h _ => ⟨h.1,h.2.trans he⟩

/-! ## Avoiding concurrent lines by an independent lower-order perturbation -/
structure Line where
  a : ℤ
  b : ℤ
  c : ℤ
def line (x y : Point) : Line :=
  ⟨x.y-y.y,y.x-x.x,x.x*y.y-y.x*x.y⟩
def det3 (l m n : Line) :=
  l.a*(m.b*n.c-m.c*n.b) + l.b*(m.c*n.a-m.a*n.c) + l.c*(m.a*n.b-m.b*n.a)

lemma line_eval {x y : Point} {u v w : ℤ} (h : onLine x y u v w) :
    (line x y).a*u + (line x y).b*v + (line x y).c*w = 0 := by
  unfold onLine at h
  dsimp [line]
  linarith only [h]

lemma no_triple {l m n : Line} {x y z : ℤ} (nz : det3 l m n ≠ 0) (hz : z ≠ 0)
    (hl : l.a*x+l.b*y+l.c*z = 0) (hm : m.a*x+m.b*y+m.c*z = 0)
    (hn : n.a*x+n.b*y+n.c*z = 0) : False := by
  apply mul_ne_zero nz hz
  calc
    _ = (m.a*n.b-m.b*n.a)*(l.a*x+l.b*y+l.c*z) +
        (n.a*l.b-n.b*l.a)*(m.a*x+m.b*y+m.c*z) +
        (l.a*m.b-l.b*m.a)*(n.a*x+n.b*y+n.c*z) := by unfold det3; ring
    _ = 0 := by rw [hl,hm,hn]; ring

def sameLine (t : ℤ) (l m : Line) :=
  l.a ≡ m.a [ZMOD t] ∧ l.b ≡ m.b [ZMOD t] ∧ l.c ≡ m.c [ZMOD t]

lemma mod_shift (t : ℤ) (a b : Point) :
    (mix t a b).x ≡ b.x [ZMOD t] ∧ (mix t a b).y ≡ b.y [ZMOD t] := by
  dsimp [mix,scaleP,addP]
  constructor
  · exact Int.modEq_iff_dvd.mpr ⟨-a.x,by ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-a.y,by ring⟩

lemma mod_line (t : ℤ) (a b d e : Point) :
    sameLine t (line (mix t a d) (mix t b e)) (line d e) := by
  obtain ⟨ax,ay⟩ := mod_shift t a d
  obtain ⟨bx,by'⟩ := mod_shift t b e
  exact ⟨ay.sub by',bx.sub ax,(ax.mul by').sub (bx.mul ay)⟩

lemma mod_det {t : ℤ} {a b c d e f : Line}
    (h : sameLine t a d) (k : sameLine t b e) (j : sameLine t c f) :
    det3 a b c ≡ det3 d e f [ZMOD t] := by
  obtain ⟨a₁,a₂,a₃⟩ := h
  obtain ⟨b₁,b₂,b₃⟩ := k
  obtain ⟨c₁,c₂,c₃⟩ := j
  exact ((a₁.mul ((b₂.mul c₃).sub (b₃.mul c₂))).add
    (a₂.mul ((b₃.mul c₁).sub (b₁.mul c₃)))).add (a₃.mul ((b₁.mul c₂).sub (b₂.mul c₁)))

def auxL (i : ℕ) : Point := ⟨0,i⟩
def base (r : ℕ) : ℤ := 2*(r:ℤ)+1
def auxR (r p : ℕ) : Point := ⟨1,base r ^ p⟩

lemma no_carry {p q z : ℕ} (pq : p < q) (pz : p < z) {i j : ℕ}
    (hi : i ∈ labels r) (hj : j ∈ labels r) (ij : i ≠ j) (b c : ℤ) :
    base r ^ p * ((i:ℤ)-j) + base r ^ q * b + base r ^ z * c ≠ 0 := by
  intro eq
  have bp : base r ≠ 0 := by unfold base; omega
  have div : base r ^ (p+1) ∣ base r ^ p * ((i:ℤ)-j) := by
    have e : base r ^ p * ((i:ℤ)-j) = -(base r ^ q * b + base r ^ z * c) := by
      linarith only [eq]
    rw [e]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ pq) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ pz) _))
  rw [pow_succ] at div
  obtain ⟨w,hw⟩ := div
  rw [mul_assoc] at hw
  have dw : base r ∣ ((i:ℤ)-j) := ⟨w,mul_left_cancel₀ (pow_ne_zero _ bp) hw⟩
  simp only [labels,mem_range] at hi hj
  have nz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dw (by unfold base; omega)
  omega

lemma aux_independent {i j k p q z : ℕ}
    (hi : i ∈ labels r) (hj : j ∈ labels r) (hk : k ∈ labels r) (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) (pq : p ≠ q) (pz : p ≠ z) (qz : q ≠ z) :
    det3 (line (auxL i) (auxR r p)) (line (auxL j) (auxR r q))
      (line (auxL k) (auxR r z)) ≠ 0 := by
  have formula : det3 (line (auxL i) (auxR r p)) (line (auxL j) (auxR r q))
      (line (auxL k) (auxR r z)) =
      base r ^ p * ((k:ℤ)-j) + base r ^ q * ((i:ℤ)-k) + base r ^ z * ((j:ℤ)-i) := by
    simp only [line,det3,auxL,auxR]; ring
  rw [formula]
  rcases (show p < q ∧ p < z ∨ q < p ∧ q < z ∨ z < p ∧ z < q by omega)
    with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact no_carry a b hk hj jk.symm _ _
  · rw [add_comm (base r ^ p * _) (base r ^ q * _)]
    exact no_carry a b hi hk ik _ _
  rw [add_comm _ (base r ^ z * _),← add_assoc]
  exact no_carry a b hj hi ij.symm _ _

def Independent (r s : ℕ) (l m : Sites) :=
  ∀ i ∈ labels r, ∀ j ∈ labels r, ∀ k ∈ labels r, ∀ p ∈ labels s, ∀ q ∈ labels s,
    ∀ z ∈ labels s, i ≠ j → i ≠ k → j ≠ k → p ≠ q → p ≠ z → q ≠ z →
      det3 (line (l i) (m p)) (line (l j) (m q)) (line (l k) (m z)) ≠ 0

theorem clean_shift (r s : ℕ) (l m : Sites) :
    Late (fun t => Independent r s (perturb l auxL t) (perturb m (auxR r) t)) := by
  unfold Independent
  apply all_late; intro i hi
  apply all_late; intro j hj
  apply all_late; intro k hk
  apply all_late; intro p _
  apply all_late; intro q _
  apply all_late; intro z _
  let d := det3 (line (auxL i) (auxR r p)) (line (auxL j) (auxR r q))
      (line (auxL k) (auxR r z))
  refine ⟨(d.natAbs:ℤ),fun t ht ij ik jk pq pz qz h => ?_⟩
  have e := mod_det (mod_line t (l i) (m p) (auxL i) (auxR r p))
    (mod_line t (l j) (m q) (auxL j) (auxR r q)) (mod_line t (l k) (m z) (auxL k) (auxR r z))
  unfold perturb at h
  rw [h] at e
  have dvd : t ∣ d := by simpa only [sub_zero] using e.dvd
  exact aux_independent hi hj hk ij ik jk pq pz qz
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega : d.natAbs < t.natAbs))

theorem placement (r s : ℕ) (U V : ℕ → Tag) : ∃ l m,
    Shape r s L0 LD R0 U V l m ∧ Shape s r R0 RD L0 V U m l ∧ Independent r s l m := by
  obtain ⟨n,L,R⟩ := ((clone_shape r s U V seedL RD).both (clone_shape s r V U seedR LD)).get
  obtain ⟨t,lt,mt,ct⟩ := ((shape_shift L auxL (auxR r)).both
    ((shape_shift R (auxR r) auxL).both (clean_shift r s (clone L0 LD U n) (clone R0 RD V n)))).get
  exact ⟨_,_,lt,mt,ct⟩

variable {l m : Sites} {E : Finset (Edge ℕ)}
def direct (l m : Sites) (e : Edge ℕ) : List Seg := [⟨l e.1,m e.2⟩]

lemma neg_left (x y z : Point) : det ⟨x,y⟩ z = -turn x z y := by unfold turn det; ring

lemma incidence (L : Shape r s L0 LD R0 U V l m) (R : Shape s r R0 RD L0 V U m l)
    (i : ℕ) (hi : i ∈ labels r) (p : ℕ) (hp : p ∈ labels s) :
    (∀ k ∈ labels r, i ≠ k → det ⟨l i,m p⟩ (l k) ≠ 0) ∧
    (∀ q ∈ labels s, p ≠ q → det ⟨l i,m p⟩ (m q) ≠ 0) := by
  constructor
  · intro k hk ne
    rw [neg_left]
    exact neg_ne_zero.mpr (L.2.2 i hi k hk p hp ne).1
  intro q hq ne
  change turn _ _ _ ≠ _
  rw [cyclic]
  exact (R.2.2 p hp q hq i hi ne).1

theorem clean_drawing (L : Shape r s L0 LD R0 U V l m) (R : Shape s r R0 RD L0 V U m l)
    (ct : Independent r s l m) (sub : E ⊆ full r s) :
    ∃ W : On r s E, Clean W ∧ W.pieces = direct l m := by
  have route (e : Edge ℕ) (he : e ∈ E) : Path (l e.1) (m e.2) (direct l m e) :=
    .step (L.2.1 _ (mem_product.mp (sub he)).1 _ (mem_product.mp (sub he)).2) (.nil _)
  have gen : ∀ e ∈ E, ∀ g ∈ E, apart (e,g) →
      ∀ c ∈ direct l m e, ∀ d ∈ direct l m g, Generic c d := by
    intro e he g hg ne c hc d hd
    obtain ⟨hi,hp⟩ := mem_product.mp (sub he)
    obtain ⟨hk,hq⟩ := mem_product.mp (sub hg)
    simp only [direct,List.mem_singleton] at hc hd
    subst c d
    have a := incidence L R _ hi _ hp
    have b := incidence L R _ hk _ hq
    exact ⟨⟨L.1 _ hi _ hk ne.1,L.2.1 _ hi _ hq,Ne.symm (L.2.1 _ hk _ hp),R.1 _ hp _ hq ne.2⟩,
      a.1 _ hk ne.1,a.2 _ hq ne.2,b.1 _ hi ne.1.symm,b.2 _ hp ne.2.symm⟩
  refine ⟨⟨l,m,direct l m,L.1,R.1,L.2.1,route,gen⟩,
    ⟨fun _ _ => rfl,incidence L R,?_⟩,rfl⟩
  intro i hi j hj k hk ij ik jk p hp q hq z hz pq pz qz X Y Z nZ a b c
  exact no_triple (ct _ hi _ hj _ hk _ hp _ hq _ hz ij ik jk pq pz qz) nZ
    (line_eval a) (line_eval b) (line_eval c)

#print axioms M3.Plane.placement
#print axioms M3.Plane.clean_drawing

/-! ## Count both matchings of a four-vertex set together -/
def good (e f a b c d : Bool) : ℕ :=
  if e && f && (a == c) && (b == d) then 1 else 0

def tally (x y z w a b c d : Bool) :=
  good x w a b c d + good y z b a (!c) (!d)

lemma rev_left (e x y a b c : Bool) :
    tally x y x y (reverseIf e a) (reverseIf e b) c c = tally x y x y a b c c := by
  revert e x y a b c
  decide

lemma rev_right (e x y a c d : Bool) :
    tally x x y y a a (reverseIf e c) (reverseIf e d) = tally x x y y a a c d := by
  revert e x y a c d
  decide

def pattern (i k p q : Tag) :=
  tally (live i p) (live i q) (live k p) (live k q)
    (pos (source L0 LD R0 i k p)) (pos (source L0 LD R0 i k q))
    (pos (source R0 RD L0 p q i)) (pos (source R0 RD L0 p q k))

def meet (U V : ℕ → Tag) (l m : Sites) (i k p q : ℕ) :=
  if live (U i) (V p) && live (U k) (V q) then count ⟨l i,m p⟩ ⟨l k,m q⟩ else 0

lemma sign_straddle (a b : ℤ) (na : a ≠ 0) (nb : b ≠ 0) :
    straddle (-a) b ↔ pos a = pos b := by
  simp only [straddle,pos,decide_eq_decide]
  omega

lemma pos_neg {a : ℤ} (ha : a ≠ 0) : pos (-a) = !(pos a) := by
  rcases lt_or_gt_of_ne ha with h|h
  · simp [pos,not_lt_of_ge h.le,h]
  simp [pos,h,not_lt_of_ge h.le]

lemma raw_count {i k p q : Point}
    (a : turn i k p ≠ 0) (b : turn i k q ≠ 0)
    (c : turn p q i ≠ 0) (d : turn p q k ≠ 0) (x y : Bool) :
    (if x && y then count ⟨i,p⟩ ⟨k,q⟩ else 0) =
      good x y (pos (turn i k p)) (pos (turn i k q)) (pos (turn p q i)) (pos (turn p q k)) := by
  have h : crosses ⟨i,p⟩ ⟨k,q⟩ ↔
      pos (turn i k p) = pos (turn p q i) ∧ pos (turn i k q) = pos (turn p q k) := by
    unfold crosses
    dsimp only
    rw [neg_left i p k,show det ⟨i,p⟩ q = turn p q i from cyclic i p q,
      show det ⟨k,q⟩ i = turn i k q from (cyclic i k q).symm,
      show det ⟨k,q⟩ p = -turn p q k by unfold turn det; ring,
      sign_straddle _ _ a c]
    have swap : ∀ u v, straddle u v ↔ straddle v u := by intros; unfold straddle; omega
    rw [swap (turn i k q) _,sign_straddle _ _ d b,eq_comm (a:=pos (turn p q k))]
  cases x <;> cases y <;> simp [count,h,good,Bool.and_eq_true]

lemma two_count (L : Shape r s L0 LD R0 U V l m) (R : Shape s r R0 RD L0 V U m l)
    {i k p q : ℕ} (hi : i ∈ labels r) (hk : k ∈ labels r)
    (hp : p ∈ labels s) (hq : q ∈ labels s) (ik : i ≠ k) (pq : p ≠ q) :
    meet U V l m i k p q + meet U V l m i k q p = pattern (U i) (U k) (V p) (V q) := by
  obtain ⟨a,ea⟩ := L.2.2 i hi k hk p hp ik
  obtain ⟨b,eb⟩ := L.2.2 i hi k hk q hq ik
  obtain ⟨c,ec⟩ := R.2.2 p hp q hq i hi pq
  obtain ⟨d,ed⟩ := R.2.2 p hp q hq k hk pq
  have ni := neg_turn (m q) (m p) (l i)
  have nk := neg_turn (m q) (m p) (l k)
  unfold meet pattern
  rw [raw_count a b c d,raw_count b a (ni.symm ▸ neg_ne_zero.mpr c : turn (m q) (m p) (l i) ≠ 0)
    (nk.symm ▸ neg_ne_zero.mpr d : turn (m q) (m p) (l k) ≠ 0),ni,nk,pos_neg c,pos_neg d,
    ea,eb,ec,ed]
  unfold tally
  by_cases li : U i = U k
  · by_cases rp : V p = V q
    · rw [li,rp]
      exact (rev_left _ _ _ _ _ _).trans (rev_right _ _ _ _ _ _)
    simp only [li,reversed,rp,false_and,decide_false,reverseIf,if_false,Bool.false_eq_true]
    exact rev_left _ _ _ _ _ _
  by_cases rp : V p = V q
  · simp only [rp,reversed,li,false_and,decide_false,reverseIf,if_false,Bool.false_eq_true]
    exact rev_right _ _ _ _ _ _
  simp [reversed,li,rp,reverseIf]

def pairSum (r : ℕ) (h : ℕ → ℕ → ℕ) :=
  ∑ i ∈ labels r, ∑ k ∈ labels r, if i = k then 0 else h i k

def mass (r : ℕ) (a b : Tag) := mult r a * (mult r b - if a = b then 1 else 0)
def weighted (r : ℕ) (h : Tag → Tag → ℕ) :=
  ∑ a : Tag, ∑ b : Tag, mass r a b * h a b

lemma group_sum (g : Groups r U) (h : Tag → Tag → ℕ) :
    pairSum r (fun i k => h (U i) (U k)) = weighted r h := by
  have inner (i : ℕ) (hi : i ∈ labels r) :
      (∑ k ∈ labels r, if i = k then 0 else h (U i) (U k)) =
      ∑ b : Tag, (mult r b - if U i = b then 1 else 0) * h (U i) b := by
    rw [← sum_fiberwise (labels r) U]
    refine sum_congr rfl fun b _ => ?_
    let C := (labels r).filter (fun k => U k = b)
    have hc : (C.erase i).card = mult r b - if U i = b then 1 else 0 := by
      by_cases e : U i = b
      · rw [card_erase_of_mem (show i ∈ C from mem_filter.mpr ⟨hi,e⟩),if_pos e,g.sizes]
      rw [erase_eq_of_notMem (show i ∉ C from fun z => e (mem_filter.mp z).2),g.sizes,
        if_neg e,Nat.sub_zero]
    rw [← hc,← smul_eq_mul,← sum_const]
    refine Eq.trans (sum_subset (erase_subset i C) (f:=fun k => if i = k then 0 else h (U i) (U k))
      (fun k hk ne => if_pos (by by_contra t; exact ne (mem_erase.mpr ⟨Ne.symm t,hk⟩)))).symm ?_
    refine sum_congr rfl fun k hk => ?_
    rw [if_neg (Ne.symm (mem_erase.mp hk).1),(mem_filter.mp (mem_erase.mp hk).2).2]
  unfold pairSum weighted
  rw [← sum_fiberwise (labels r) U]
  refine sum_congr rfl fun a _ => ?_
  let C := (labels r).filter (fun i => U i = a)
  calc
    _ = ∑ _i ∈ C, ∑ b : Tag, (mult r b - if a = b then 1 else 0) * h a b := by
      refine sum_congr rfl fun i hi => ?_
      rw [inner i (mem_filter.mp hi).1,(mem_filter.mp hi).2]
    _ = _ := by
      rw [sum_const,smul_eq_mul,show C.card = mult r a from g.sizes a,mul_sum]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

lemma line_cost (l m : Sites) (i k p q : ℕ) :
    cost (direct l m) ((i,p),(k,q)) = count ⟨l i,m p⟩ ⟨l k,m q⟩ := by
  have self (x y : Point) : count ⟨x,y⟩ ⟨x,y⟩ = 0 := by
    simp [count,crosses,straddle,det]
  by_cases e : (i,p) = (k,q)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [cost,self]
  rw [cost,if_neg e]
  simp [direct,hitsList]

theorem meet_sum (fit : Fit r s U V E) (l m : Sites) :
    (∑ i ∈ labels r, ∑ k ∈ labels r, ∑ p ∈ labels s, ∑ q ∈ labels s,
      meet U V l m i k p q) = 2 * once E (cost (direct l m)) := by
  rw [← double_total,fit,sum_product,sum_filter]
  simp only [sum_filter,full,sum_product,labels]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases e : live (U i) (V p) = true
  · simp only [if_pos e]
    refine sum_congr rfl fun k _ => sum_congr rfl fun q _ => ?_
    simp [meet,e,line_cost]
  simp [meet,Bool.eq_false_iff.mpr e]

lemma meet_same (i k p q : ℕ) (h : i = k ∨ p = q) :
    meet U V l m i k p q = 0 := by
  rcases h with rfl|rfl <;> simp [meet,count,crosses,straddle,det,mul_comm]

lemma product_sum (fit : Fit r s U V E) (L : Shape r s L0 LD R0 U V l m)
    (R : Shape s r R0 RD L0 V U m l) (GU : Groups r U) (GV : Groups s V) :
    weighted r (fun a b => weighted s (pattern a b)) = 4 * once E (cost (direct l m)) := by
  let h := meet U V l m
  let A := labels r
  let B := labels s
  rw [← group_sum GU]
  have eq : pairSum r (fun i k => weighted s (pattern (U i) (U k))) =
      ∑ i ∈ A, ∑ k ∈ A, ∑ p ∈ B, ∑ q ∈ B, (h i k p q + h i k q p) := by
    unfold pairSum
    refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
    by_cases ik : i = k
    · rw [if_pos ik]
      symm
      exact sum_eq_zero fun p _ => sum_eq_zero fun q _ => by
        dsimp [h]; rw [meet_same i k p q (.inl ik),meet_same i k q p (.inl ik),add_zero]
    simp only [if_neg ik]
    rw [← group_sum GV,pairSum]
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    by_cases pq : p = q
    · dsimp [h]
      rw [if_pos pq,meet_same i k p q (.inr pq),meet_same i k q p (.inr pq.symm),add_zero]
    rw [if_neg pq]
    exact (two_count L R hi hk hp hq ik pq).symm
  have e (i k : ℕ) : (∑ p ∈ B, ∑ q ∈ B, (h i k p q + h i k q p)) =
      (∑ p ∈ B, ∑ q ∈ B, h i k p q) + ∑ p ∈ B, ∑ q ∈ B, h i k p q := by
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun p q => h i k q p)]
  rw [eq]
  simp only [e]
  simp only [sum_add_distrib]
  have s₀ : (∑ i ∈ A, ∑ k ∈ A, ∑ p ∈ B, ∑ q ∈ B, h i k p q) =
      2 * once E (cost (direct l m)) := meet_sum fit l m
  rw [s₀]
  omega

/-! Group the two endpoints on one side as two distinct singletons,
a mixed pair, two different intact groups, or the same intact group. -/
def b0 (f : Tag → Tag → ℕ) :=
  f 0 1 + f 0 2 + f 1 0 + f 1 2 + f 2 0 + f 2 1

def b1 (f : Tag → Tag → ℕ) :=
  f 0 3 + f 0 4 + f 1 3 + f 1 4 + f 2 3 + f 2 4 + f 3 0 + f 3 1 +
  f 3 2 + f 4 0 + f 4 1 + f 4 2

def b2 (f : Tag → Tag → ℕ) :=
  f 3 4 + f 4 3

def b3 (f : Tag → Tag → ℕ) :=
  f 3 3 + f 4 4

lemma sum5 (g : Tag → ℕ) : (∑ a, g a) = g 0 + g 1 + g 2 + g 3 + g 4 := by
  simp [Tag,Fin.sum_univ_succ,add_assoc]

lemma expand_mass (r : ℕ) (f : Tag → Tag → ℕ) :
    weighted r f = b0 f + (r-1) * b1 f + ((r-1)*(r-1)) * b2 f +
      ((r-1)*(r-1-1))*b3 f := by
  unfold weighted
  simp only [sum5]
  simp [mass,mult,b0,b1,b2,b3]
  ring

lemma weight_add (r : ℕ) (f g : Tag → Tag → ℕ) :
    weighted r (fun a b => f a b + g a b) = weighted r f + weighted r g := by
  simp only [weighted,mul_add,sum_add_distrib]

lemma weight_mul (r k : ℕ) (f : Tag → Tag → ℕ) :
    weighted r (fun a b => k * f a b) = k * weighted r f := by
  simp only [weighted,mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_left_comm _ _ _

/-- The ordered four-by-four table. The closed reductions here run in the
kernel, without a call to external code. -/
def scores (f : Tag → Tag → ℕ) := (b0 f, b1 f, b2 f, b3 f)

set_option maxHeartbeats 3000000 in
lemma scores0 : scores (fun a b => b0 (pattern a b)) = (0,0,0,4) := by decide

set_option maxHeartbeats 3000000 in
lemma scores1 : scores (fun a b => b1 (pattern a b)) = (0,24,0,12) := by decide

set_option maxHeartbeats 3000000 in
lemma scores2 : scores (fun a b => b2 (pattern a b)) = (0,0,0,0) := by decide

set_option maxHeartbeats 3000000 in
lemma scores3 : scores (fun a b => b3 (pattern a b)) = (4,12,0,4) := by decide

lemma weighted_scores (r : ℕ) (f : Tag → Tag → ℕ) :
    weighted r f = (scores f).1 + (r-1) * (scores f).2.1 +
      ((r-1)*(r-1)) * (scores f).2.2.1 + ((r-1)*(r-1-1))*(scores f).2.2.2 := expand_mass r f

theorem table_total (r s : ℕ) :
    weighted r (fun a b => weighted s (pattern a b)) =
      4 * (6*(r-1)*(s-1) + (r-1)*(r-1-1)*(1+3*(s-1)) +
        (s-1)*(s-1-1)*(1+3*(r-1)) + (r-1)*(r-1-1)*(s-1)*(s-1-1)) := by
  simp_rw [expand_mass s]
  rw [weight_add,weight_add,weight_add,weight_mul,weight_mul,weight_mul]
  simp only [weighted_scores,scores0,scores1,scores2,scores3]
  ring

lemma count_formula (hr : 2 ≤ r) (hs : 2 ≤ s) :
    weighted r (fun a b => weighted s (pattern a b)) = 4 * ((r*s-1)*(r*s-2)) := by
  rw [table_total]
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [show 2+p-1 = p+1 by omega,show 2+q-1 = q+1 by omega,
      show (2+p)*(2+q) = (p*q+2*p+2*q)+4 by ring]
  simp only [Nat.add_sub_cancel,show ∀ n : ℕ, n+4-1 = n+3 by intro n; omega,
    show ∀ n : ℕ, n+4-2 = n+2 by intro n; omega]
  ring

theorem exact_main : ExactClaim := by
  intro r s hr hs H sub ch hl ht E
  have lo (D : On r s E) : (r*s-1)*(r*s-2) ≤ once E (bitCost D.pieces) ∧
      once E (bitCost D.pieces) ≤ once E (cost D.pieces) := by
    have c := deletion r s hr hs H sub hl (by omega) D
    rw [ch] at c
    exact c
  refine ⟨lo,?_⟩
  obtain ⟨U,V,GU,GV,fit⟩ := fit_three hr hs sub ch hl ht
  obtain ⟨l,m,L,R,ct⟩ := placement r s U V
  obtain ⟨D,C,d⟩ := clean_drawing L R ct (show E ⊆ full r s from sdiff_subset)
  have upper : weighted r (fun a b => weighted s (pattern a b)) =
      4 * once E (cost D.pieces) := by rw [d]; exact product_sum fit L R GU GV
  rw [count_formula hr hs] at upper
  have h := lo D
  exact ⟨D,C,by omega,by omega⟩

theorem minima {H : Finset (Edge ℕ)} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (sub : H ⊆ full r s) (ch : H.card = 3)
    (hl : Set.InjOn Prod.fst (↑H : Set (Edge ℕ)))
    (ht : Set.InjOn Prod.snd (↑H : Set (Edge ℕ))) :
    let A := full r s \ H
    let N := (r*s-1)*(r*s-2)
    IsLeast (Set.range fun D : On r s A => once A (bitCost D.pieces)) N ∧
    IsLeast (Set.range fun D : On r s A => once A (cost D.pieces)) N ∧
    IsLeast (Set.range fun D : {W : On r s A // Clean W} => once A (cost D.val.pieces)) N := by
  intro A N
  obtain ⟨h,D,c,b,w⟩ := exact_main r s hr hs H sub ch hl ht
  refine ⟨⟨⟨D,b⟩,?_⟩,⟨⟨D,w⟩,?_⟩,⟨⟨⟨D,c⟩,w⟩,?_⟩⟩
  · rintro _ ⟨B,rfl⟩
    exact (h B).1
  · rintro _ ⟨B,rfl⟩
    exact (h B).1.trans (h B).2
  · rintro _ ⟨B,rfl⟩
    exact (h B.val).1.trans (h B.val).2

#print axioms M3.Plane.product_sum
#print axioms M3.Plane.count_formula
#print axioms M3.Plane.exact_main
#print axioms M3.Plane.minima
#print M3.Plane.DeletionClaim
#print M3.Plane.ExactClaim
#check M3.Plane.minima

/-! ## Interpreting the integer predicates in an arbitrary ordered field -/
section Affine
variable {F : Type} [Field F] [LinearOrder F]

def interior (c : Seg) (x y : F) : Prop :=
  ∃ t : F, 0 < t ∧ t < 1 ∧ x = (1-t)*c.a.x + t*c.b.x ∧ y = (1-t)*c.a.y + t*c.b.y

def vanishes (c : Seg) (x y : F) : Prop :=
  ((c.b.x : F)-c.a.x)*(y-c.a.y) - ((c.b.y : F)-c.a.y)*(x-c.a.x) = 0

lemma on_support {x y : F} {c : Seg} (h : interior c x y) : vanishes c x y := by
  obtain ⟨t,_,_,rfl,rfl⟩ := h
  unfold vanishes
  ring

lemma linear_cut {x y : F} {c d : Seg} (h : interior c x y) (k : vanishes d x y) :
    ∃ t : F, 0 < t ∧ t < 1 ∧ x = (1-t)*c.a.x + t*c.b.x ∧ y = (1-t)*c.a.y + t*c.b.y ∧
      (1-t)*(det d c.a : F) + t*det d c.b = 0 := by
  obtain ⟨t,p,q,rfl,rfl⟩ := h
  refine ⟨t,p,q,rfl,rfl,?_⟩
  unfold vanishes at k
  simp only [det,Int.cast_sub,Int.cast_mul]
  rw [← k]
  ring

variable [IsStrictOrderedRing F]

lemma must_split {x y : F} {c d : Seg} (h : interior c x y)
    (k : vanishes d x y) (ha : det d c.a ≠ 0) (hb : det d c.b ≠ 0) :
    straddle (det d c.a) (det d c.b) := by
  obtain ⟨t,p,q,_,_,e⟩ := linear_cut h k
  have qp := sub_pos.mpr q
  rcases lt_or_gt_of_ne ha with a|a <;> rcases lt_or_gt_of_ne hb with b|b
  · exact False.elim ((add_neg (mul_neg_of_pos_of_neg qp (Int.cast_lt_zero.mpr a))
      (mul_neg_of_pos_of_neg p (Int.cast_lt_zero.mpr b))).ne e)
  · exact Or.inr ⟨a,b⟩
  · exact Or.inl ⟨a,b⟩
  exact False.elim ((add_pos (mul_pos qp (Int.cast_pos.mpr a))
    (mul_pos p (Int.cast_pos.mpr b))).ne' e)

lemma fraction (a b : F) (h : 0 < a) (k : b < 0) :
    0 < a/(a-b) ∧ a/(a-b) < 1 := by
  have p := sub_pos.mpr (lt_trans k h)
  refine ⟨div_pos h p,sub_pos.mp ?_⟩
  rw [show 1-a/(a-b) = (-b)/(a-b) by
    apply mul_right_cancel₀ p.ne'
    rw [sub_mul,div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ p.ne']
    ring]
  exact div_pos (neg_pos.mpr k) p

lemma inside_ratio (a b : ℤ) (h : straddle a b) :
    0 < (a : F)/(a-b : F) ∧ (a : F)/(a-b : F) < 1 := by
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · exact fraction _ _ (Int.cast_pos.mpr u) (Int.cast_lt_zero.mpr v)
  · have g := fraction (-(a : F)) (-b) (neg_pos.mpr (Int.cast_lt_zero.mpr u))
      (neg_neg_of_pos (Int.cast_pos.mpr v))
    rwa [show -(a : F) - -b = -((a : F)-b) by ring,neg_div_neg_eq] at g

def den (c d : Seg) : ℤ := det d c.a - det d c.b
def num (g : Point → ℤ) (c d : Seg) : ℤ := det d c.a * g c.b - det d c.b * g c.a

lemma nonzero_den {c d : Seg} (h : straddle (det d c.a) (det d c.b)) :
    den c d ≠ 0 := by unfold den; unfold straddle at h; omega

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma scale_coordinate {t : F} {a b : ℤ} (x y : ℤ) (h : (1-t)*a + t*b = (0 : F)) :
    ((1-t)*x+t*y)*((a-b : ℤ) : F) = ((a*y-b*x : ℤ) : F) := by
  simp only [Int.cast_sub,Int.cast_mul]
  calc
    _ = ((a : F)*y-b*x) + ((1-t)*a+t*b)*((x : F)-y) := by ring
    _ = _ := by rw [h,zero_mul,add_zero]

omit [IsStrictOrderedRing F] in
lemma hit_coordinates {x y : F} {c d : Seg} (h : interior c x y) (k : vanishes d x y) :
    x*den c d = (num Point.x c d : F) ∧ y*den c d = (num Point.y c d : F) := by
  obtain ⟨t,_,_,rfl,rfl,e⟩ := linear_cut h k
  exact ⟨scale_coordinate _ _ e,scale_coordinate _ _ e⟩

lemma coordinates_hit {x y : F} {c d : Seg} (h : straddle (det d c.a) (det d c.b))
    (u : x*den c d = (num Point.x c d : F)) (v : y*den c d = (num Point.y c d : F)) :
    interior c x y := by
  let a := det d c.a
  let b := det d c.b
  let t := (a : F)/(a-b : F)
  have hn : (den c d : F) ≠ 0 := Int.cast_ne_zero.mpr (nonzero_den h)
  have ne : (a : F)-b ≠ 0 := by rw [← Int.cast_sub]; exact hn
  obtain ⟨p,q⟩ := inside_ratio (F:=F) a b h
  have eq : (1-t)*a+t*b = (0 : F) := by
    rw [show (1-t)*a+t*b = (a : F)-t*(a-b) by ring,show t*((a : F)-b) = a from
      div_mul_cancel₀ _ ne,sub_self]
  exact ⟨t,p,q,mul_right_cancel₀ hn (u.trans (scale_coordinate _ _ eq).symm),
    mul_right_cancel₀ hn (v.trans (scale_coordinate _ _ eq).symm)⟩

lemma num_swap (c d : Seg) :
    den d c = -den c d ∧ num Point.x d c = -num Point.x c d ∧
      num Point.y d c = -num Point.y c d := by
  unfold num den det
  constructor
  · ring
  constructor <;> ring

theorem crosses_iff (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {c d : Seg} (h : Generic c d) :
    crosses c d ↔ ∃ x y : F, interior c x y ∧ interior d x y := by
  constructor
  · intro g
    have h₁ : (den c d : F) ≠ 0 := Int.cast_ne_zero.mpr (nonzero_den g.2)
    refine ⟨(num Point.x c d : F)/den c d,(num Point.y c d : F)/den c d,
      coordinates_hit g.2 (div_mul_cancel₀ _ h₁) (div_mul_cancel₀ _ h₁),?_⟩
    obtain ⟨u,v,w⟩ := num_swap c d
    apply coordinates_hit g.1 <;> simp only [u,v,w,Int.cast_neg,mul_neg,div_mul_cancel₀ _ h₁]
  · rintro ⟨x,y,u,v⟩
    exact ⟨must_split v (on_support u) h.2.1 h.2.2.1,
      must_split u (on_support v) h.2.2.2.1 h.2.2.2.2⟩

theorem unique_hit {c d : Seg} (h : Generic c d) {x y u v : F}
    (p : interior c x y) (q : interior d x y) (p' : interior c u v) (q' : interior d u v) :
    x = u ∧ y = v := by
  have g := (crosses_iff F h).mpr ⟨x,y,p,q⟩
  have z : (den c d : F) ≠ 0 := Int.cast_ne_zero.mpr (nonzero_den g.2)
  obtain ⟨a,b⟩ := hit_coordinates p (on_support q)
  obtain ⟨e,f⟩ := hit_coordinates p' (on_support q')
  exact ⟨mul_right_cancel₀ z (a.trans e.symm),mul_right_cancel₀ z (b.trans f.symm)⟩

lemma homogeneous {c : Seg} {x y : F} {X Y Z : ℤ}
    (p : interior c x y) (a : x*Z = (X : F)) (b : y*Z = (Y : F)) :
    onLine c.a c.b X Y Z := by
  have g := on_support p
  unfold vanishes at g
  unfold onLine
  apply (Int.cast_eq_zero (α:=F)).mp
  simp only [Int.cast_sub,Int.cast_mul,← a,← b]
  calc
    _ = (((c.b.x : F)-c.a.x)*(y-c.a.y)-((c.b.y : F)-c.a.y)*(x-c.a.x))*Z := by ring
    _ = _ := by rw [g,zero_mul]

lemma mixed_generic {D : On r s E} (h : Clean D) {i k p q : ℕ} (hi : i ∈ labels r)
    (hk : k ∈ labels r) (hp : p ∈ labels s) (hq : q ∈ labels s) (e : i ≠ k) (f : p ≠ q) :
    Generic ⟨D.left i,D.right p⟩ ⟨D.left k,D.right q⟩ := by
  exact ⟨⟨D.injL i hi k hk e,D.disj i hi q hq,(D.disj k hk p hp).symm,D.injR p hp q hq f⟩,
    (h.2.1 i hi p hp).1 k hk e,(h.2.1 i hi p hp).2 q hq f,
    (h.2.1 k hk q hq).1 i hi e.symm,(h.2.1 k hk q hq).2 p hp f.symm⟩

theorem no_common_interior {D : On r s E} (h : Clean D) {i j k p q z : ℕ}
    (hi : i ∈ labels r) (hj : j ∈ labels r) (hk : k ∈ labels r)
    (hp : p ∈ labels s) (hq : q ∈ labels s) (hz : z ∈ labels s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (pq : p ≠ q) (pz : p ≠ z) (qz : q ≠ z)
    (x y : F) (a : interior ⟨D.left i,D.right p⟩ x y)
    (b : interior ⟨D.left j,D.right q⟩ x y) : ¬interior ⟨D.left k,D.right z⟩ x y := by
  obtain ⟨u,v⟩ := hit_coordinates a (on_support b)
  have g := (crosses_iff F (mixed_generic h hi hj hp hq ij pq)).mpr ⟨x,y,a,b⟩
  exact fun f => h.2.2 i hi j hj k hk ij ik jk p hp q hq z hz pq pz qz _ _ _
    (nonzero_den g.2) (homogeneous a u v) (homogeneous b u v) (homogeneous f u v)

lemma adjacent_left {A B C : Point} {x y : F} (h : det ⟨A,B⟩ C ≠ 0)
    (a : interior ⟨A,B⟩ x y) (b : interior ⟨A,C⟩ x y) : False := by
  obtain ⟨t,p,_,_,_,g⟩ := linear_cut b (on_support a)
  have e : det ⟨A,B⟩ A = 0 := by simp [det]
  simp only [e,Int.cast_zero,mul_zero,zero_add] at g
  exact mul_ne_zero p.ne' (Int.cast_ne_zero.mpr h) g

lemma adjacent_right {A B C : Point} {x y : F} (h : det ⟨A,B⟩ C ≠ 0)
    (a : interior ⟨A,B⟩ x y) (b : interior ⟨C,B⟩ x y) : False := by
  obtain ⟨t,_,p,_,_,g⟩ := linear_cut b (on_support a)
  have e : det ⟨A,B⟩ B = 0 := by simp [det,mul_comm]
  simp only [e,Int.cast_zero,mul_zero,add_zero] at g
  exact mul_ne_zero (sub_pos.mpr p).ne' (Int.cast_ne_zero.mpr h) g
end Affine

/-! A geometric count. Only isolated, unique open-segment intersections
contribute, measured in the specified ordered field. -/
section Actual
variable (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
open Classical in
def hit (c d : Seg) : ℕ :=
  if ∃ x y : F, interior c x y ∧ interior d x y ∧
    ∀ u v : F, interior c u v → interior d u v → x = u ∧ y = v then 1 else 0

def edgeHits (A : Edge ℕ → List Seg) (z : Pair ℕ) : ℕ :=
  ((A z.1).map fun c => ((A z.2).map fun d => hit F c d).sum).sum

def oddHits (A : Edge ℕ → List Seg) (z : Pair ℕ) : ℕ :=
  if apart z ∧ edgeHits F A z % 2 = 1 then 1 else 0

lemma hit_eq {c d : Seg} (g : Generic c d) : hit F c d = count c d := by
  unfold hit count
  split
  · rename_i h
    obtain ⟨x,y,u,v,_⟩ := h
    rw [if_pos ((crosses_iff F g).mpr ⟨x,y,u,v⟩)]
  rename_i h
  rw [if_neg]
  intro k
  obtain ⟨x,y,u,v⟩ := (crosses_iff F g).mp k
  exact h ⟨x,y,u,v,fun _ _ i j => unique_hit g u v i j⟩

lemma affine_pair (D : On r s E) (z : Pair ℕ) (hz : z ∈ E ×ˢ E) (h : apart z) :
    edgeHits F D.pieces z = hitsList (D.pieces z.1) (D.pieces z.2) := by
  unfold edgeHits hitsList
  congr 1
  refine List.map_congr_left fun c hc => ?_
  congr 1
  exact List.map_congr_left fun d hd => hit_eq F
    (D.general _ (mem_product.mp hz).1 _ (mem_product.mp hz).2 h c hc d hd)

lemma affine_odd (D : On r s E) :
    once E (oddHits F D.pieces) = once E (bitCost D.pieces) := by
  refine sum_congr rfl fun z hz => ?_
  by_cases a : apart z
  · simp only [oddHits,bitCost,affine_pair F D z hz a]
  simp [oddHits,bitCost,a]

omit [IsStrictOrderedRing F] in
lemma affine_le (D : On r s E) :
    once E (oddHits F D.pieces) ≤ once E (edgeHits F D.pieces) := by
  unfold once
  apply sum_nat_le
  intro z _
  unfold oddHits
  split_ifs <;> omega

lemma clean_affine (D : On r s E) (h : Clean D) (sub : E ⊆ full r s) :
    once E (edgeHits F D.pieces) = once E (cost D.pieces) := by
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨a,b⟩ := mem_product.mp hz
  split
  · rename_i ord
    have ne : z.1 ≠ z.2 := by unfold first at ord; intro e; rw [e] at ord; simp at ord
    rw [cost,if_neg ne]
    by_cases e : apart z
    · exact affine_pair F D z hz e
    obtain ⟨⟨i,p⟩,k,q⟩ := z
    obtain ⟨hi,hp⟩ := mem_product.mp (sub a)
    obtain ⟨hk,hq⟩ := mem_product.mp (sub b)
    simp only [edgeHits,hitsList,h.1 _ a,h.1 _ b,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero]
    have no : hit F ⟨D.left i,D.right p⟩ ⟨D.left k,D.right q⟩ = 0 := by
      unfold hit
      rw [if_neg]
      rintro ⟨x,y,u,v,_⟩
      by_cases ik : i = k
      · subst k
        exact adjacent_left ((h.2.1 i hi p hp).2 q hq (fun t => ne (by rw [t]))) u v
      have pq : p = q := by by_contra pq; exact e ⟨ik,pq⟩
      subst q
      exact adjacent_right ((h.2.1 i hi p hp).1 k hk ik) u v
    rw [no]
    by_cases ik : i = k
    · subst k; simp [count,crosses,straddle,det]
    have pq : p = q := by by_contra pq; exact e ⟨ik,pq⟩
    subst q
    simp [count,crosses,straddle,det,mul_comm]
  rfl

theorem affine_deletion {H : Finset (Edge ℕ)} (hr : 2 ≤ r) (hs : 2 ≤ s) (sub : H ⊆ full r s)
    (hl : Set.InjOn Prod.fst (↑H : Set (Edge ℕ))) (size : H.card ≤ 2*r) :
    let A := full r s \ H
    ∀ D : On r s A,
      (r*s-H.card/2)*(r*s-(H.card+1)/2) ≤ once A (oddHits F D.pieces) ∧
      once A (oddHits F D.pieces) ≤ once A (edgeHits F D.pieces) := by
  intro A D
  exact ⟨(affine_odd F D).symm ▸ (deletion r s hr hs H sub hl size D).1,affine_le F D⟩

theorem affine_exact {H : Finset (Edge ℕ)} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (sub : H ⊆ full r s) (ch : H.card = 3)
    (hl : Set.InjOn Prod.fst (↑H : Set (Edge ℕ)))
    (ht : Set.InjOn Prod.snd (↑H : Set (Edge ℕ))) :
    let A := full r s \ H
    let N := (r*s-1)*(r*s-2)
    (∀ D : On r s A, N ≤ once A (oddHits F D.pieces) ∧
      once A (oddHits F D.pieces) ≤ once A (edgeHits F D.pieces)) ∧
    (∃ D : On r s A, Clean D ∧ once A (oddHits F D.pieces) = N ∧
      once A (edgeHits F D.pieces) = N) := by
  intro A N
  obtain ⟨h,D,c,b,w⟩ := exact_main r s hr hs H sub ch hl ht
  refine ⟨fun W => ⟨?_,affine_le F W⟩,D,c,?_,?_⟩
  · rw [affine_odd]
    exact (h W).1
  · rw [affine_odd]; exact b
  rw [clean_affine F D c sdiff_subset]
  exact w
end Actual

#print axioms M3.Plane.crosses_iff
#print axioms M3.Plane.unique_hit
#print axioms M3.Plane.no_common_interior
#print axioms M3.Plane.affine_deletion
#print axioms M3.Plane.affine_exact
#check M3.Plane.affine_exact

#check M3.Plane.deletion
#check M3.Plane.exact_main
#check M3.Plane.affine_deletion
#print axioms M3.Plane.segment_formula
#print axioms M3.Plane.crossing_formula
#print axioms M3.Plane.lower_from_route
#print axioms M3.local_test
#print axioms M3.all_rows
#print axioms M3.orthogonal
#print axioms M3.free_grid
#print axioms M3.Plane.fit_three
#print axioms M3.Plane.two_count
end Plane
end M3
