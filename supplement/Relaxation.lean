/- Supplementary check, independent of M3.lean. SPDX-License-Identifier: MIT
   Kernel evaluation of the finite arithmetic table for the fractional
   subgraph relaxation. See README.md for the reduction to this table.
-/
import Init
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Relaxation

abbrev Edge := Nat × Nat
def good (i j : Nat) : Bool := i != j || 3 <= i
def pts (k : Nat) := (List.range k).map (fun i => i+3)
def cells (A B : List Nat) : List Edge :=
  A.flatMap fun i => (B.filter (good i)).map (fun j => (i,j))
def bit (i : Nat) : Nat := if i < 3 then 1 else 0
def entry (e f : Edge) : Nat :=
  if e.1 == f.1 || e.2 == f.2 then 0 else
    let a := bit e.1 + bit f.1
    let b := bit e.2 + bit f.2
    let h := (if good e.1 f.2 then 0 else 1) + (if good f.1 e.2 then 0 else 1)
    match a+b, a*b, h with
    | 0, _, _ => 7
    | 1, _, _ => 2
    | 2, 0, _ => 4
    | 2, _, _ => 2
    | 3, _, 0 => 3
    | 3, _, _ => 1
    | _, _, 2 => 2
    | _, _, _ => 1

def loads (A B : List Nat) : List Nat :=
  let E := cells A B
  E.map fun e => (E.map (entry e)).sum

def target (k l t : Nat) : Nat :=
  let two := if k%2 == 1 && l%2 == 1 && t == 2 then (k/2*(l/2)-1)^2 else 0
  (List.range k).foldl (fun p a =>
    (List.range l).foldl (fun q b => max q (a*b*((k-1-a)*(l-1-b)-t))) p) two

def check (A B : List Nat) : Bool :=
  let k := A.length
  let l := B.length
  if k < 3 || l < k then true else
    let ws := loads A B
    let n := ws.length
    let high := ws.foldl Nat.max 0
    let total := ws.sum
    (List.range (n+1)).all fun d =>
      let e := n-d
      let required := 76 * target k l (k*l-e)
      (required + 2*d*high <= total) || (required <= e*(e+1-k-l))

/-- h shared damaged labels, x and y damaged labels on just one side,
    i and j undamaged labels. -/
def casesFor (h : Nat) : Bool :=
  (List.range (4-h)).all fun x =>
  (List.range (4-h-x)).all fun y =>
  (List.range 5).all fun i =>
  (List.range 5).all fun j =>
    check (List.range (h+x) ++ pts i)
      (List.range h ++ (List.range y).map (fun a => a+h+x) ++ pts j)

theorem full : (loads (List.range 7) (List.range 7)).sum = 2*38*54 ∧
    target 7 7 3 = 54 := by decide +kernel

theorem overlap3 : casesFor 3 = true := by decide +kernel
theorem overlap2 : casesFor 2 = true := by decide +kernel
theorem overlap1 : casesFor 1 = true := by decide +kernel
theorem overlap0 : casesFor 0 = true := by decide +kernel
#print axioms full
#print axioms overlap3
#print axioms overlap2
#print axioms overlap1
#print axioms overlap0

end Relaxation
