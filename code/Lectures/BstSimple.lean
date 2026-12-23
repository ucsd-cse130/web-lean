import LiquidLean
/-! # Simple Binary Search Tree (`SearchTree`) verified with LiquidLean

A self-contained specification and verification of binary search trees,
extracted from VFA's `SearchTree` and `ADT` modules:

1. `SearchTree` datatype
2. `ForallT` and `BST` invariants (via `rdata`)
3. Implementation of `empty`, `bound`, `lookup`, `insert`, and `elements`
4. `rspec`/`rcheck` properties of `SearchTree` (BST preservation, lookup/bound laws)
5. Reference specification (`partial_map`), abstraction function `Abs`, and the
   `*_relate` proofs (`empty_relate`, `bound_relate`, `lookup_relate`,
   `insert_relate`, `elements_relate`)
-/
set_option Elab.async false

namespace BstSimple

/-! ## 1. The `SearchTree` type -/

abbrev key := Nat

inductive SearchTree (V : Type) where
  | E
  | T (l : SearchTree V) (k : key) (v : V) (r : SearchTree V)
open SearchTree

/-! ## 2. The BST invariant -/

-- All key-value pairs in the tree satisfy `P`
rdata SearchTree.ForallT {V : Type} (P : key → V → Prop) where
  | T (l : SearchTree V) (k : key) (v : {v : V // P k v}) (r : SearchTree V)

-- Binary Search Tree invariant: all keys in `l` are `< k`, all keys in `r` are `> k`
rdata SearchTree.BST {V : Type} where
  | T (l : SearchTree V) (k : {k : key // l.ForallT (fun y _ => y < k)}) (v : V)
      (r : {r : SearchTree V // r.ForallT (fun y _ => y > k)})

/-! ## 3. Operations on `SearchTree` -/

def empty {V : Type} : SearchTree V := E

@[grind] def bound {V : Type} (x : key) : SearchTree V → Bool
  | E => false
  | T l y _ r => if x < y then bound x l else if y < x then bound x r else true

@[grind] def lookup {V : Type} (d : V) (x : key) : SearchTree V → V
  | E => d
  | T l y v r => if x < y then lookup d x l else if y < x then lookup d x r else v

def insert {V : Type} (x : key) (v : V) : SearchTree V → SearchTree V
  | E => T E x v E
  | T l y v' r =>
    if x < y then T (insert x v l) y v' r
    else if y < x then T l y v' (insert x v r)
    else T l x v r

-- Pivot append, used to define in-order `elements` while preserving sortedness
def pivApp {V : Type} (k : key) (v : V) : List (key × V) → List (key × V) → List (key × V)
  | [], ys => (k, v) :: ys
  | x :: xs, ys => x :: pivApp k v xs ys

@[grind] def elements {V : Type} : SearchTree V → List (key × V)
  | E => []
  | T l k v r => pivApp k v (elements l) (elements r)

/-! ## 4. `rspec`/`rcheck` properties of `SearchTree` -/

/-! ### BST invariant preservation -/

rspec empty.bst : {V : Type} → {t : SearchTree V // t.BST}
/--
info: BstSimple.empty.bst : ∀ (V : Type), empty.BST
(0 VCs)
-/
#guard_msgs in
rcheck empty

rspec insert.forallT : {V : Type} → ∀ (P : key → V → Prop), (x : key) → (v : {v : V // P x v})
  → (t : {t : SearchTree V // t.ForallT P}) → {t' : SearchTree V // t'.ForallT P}
/--
info: BstSimple.insert.forallT : ∀ (V : Type) (P : key → V → Prop) (x : key) (v : V),
  P x v → ∀ (t : SearchTree V), ForallT P t → ForallT P (insert x v t)
(0 VCs)
-/
#guard_msgs in
rcheck insert

rspec insert.bst : {V : Type} → (x : key) → (v : V) → (t : {t : SearchTree V // t.BST})
  → {t' : SearchTree V // t'.BST}
/--
info: BstSimple.insert.bst : ∀ (V : Type) (x : key) (v : V) (t : SearchTree V), t.BST → (insert x v t).BST
(8 VCs)
-/
#guard_msgs in
rcheck insert

/-! ### Algebraic `empty`, `lookup`, `bound`, `insert` properties -/

rspec empty.lookup : {V : Type} → {t : SearchTree V // ∀ (d : V) (x : key), lookup d x t = d}
/--
info: BstSimple.empty.lookup : ∀ (V : Type) (d : V) (x : key), lookup d x empty = d
(1 VCs)
-/
#guard_msgs in
rcheck empty

rspec empty.bound : {V : Type} → {t : SearchTree V // ∀ (x : key), bound x t = false}
/--
info: BstSimple.empty.bound : ∀ (V : Type) (x : key), bound x empty = false
(1 VCs)
-/
#guard_msgs in
rcheck empty

rspec insert.lookup_eq : {V : Type} → (x : key) → (v : V) → (t : SearchTree V)
  → {t' : SearchTree V // ∀ d, lookup d x t' = v}
/--
info: BstSimple.insert.lookup_eq : ∀ (V : Type) (x : key) (v : V) (t : SearchTree V) (d : V), lookup d x (insert x v t) = v
(8 VCs)
-/
#guard_msgs in
rcheck insert

rspec insert.lookup_neq : {V : Type} → (x : key) → (v : V) → (t : SearchTree V)
  → {t' : SearchTree V // ∀ d x', x ≠ x' → lookup d x' t' = lookup d x' t}
/--
info: BstSimple.insert.lookup_neq : ∀ (V : Type) (x : key) (v : V) (t : SearchTree V) (d : V) (x' : key),
  x ≠ x' → lookup d x' (insert x v t) = lookup d x' t
(8 VCs)
-/
#guard_msgs in
rcheck insert

rspec insert.bound : {V : Type} → (x : key) → (v : V) → (t : SearchTree V)
  → {t' : SearchTree V // ∀ x', bound x' t' = (x == x' || bound x' t)}
/--
info: BstSimple.insert.bound : ∀ (V : Type) (x : key) (v : V) (t : SearchTree V) (x' : key),
  bound x' (insert x v t) = (x == x' || bound x' t)
(8 VCs)
-/
#guard_msgs in
rcheck insert

rspec lookup.default : {V : Type} → (d : V) → (x : key)
  → (t : {t : SearchTree V // bound x t = false}) → {v : V // v = d}
/--
info: BstSimple.lookup.default : ∀ (V : Type) (d : V) (x : key) (t : SearchTree V), bound x t = false → lookup d x t = d
(4 VCs)
-/
#guard_msgs in
rcheck lookup

rspec bound.value : {V : Type} → (k : key) → (t : SearchTree V)
  → {b : Bool // b = true → ∀ d d', lookup d k t = lookup d' k t}
/--
info: BstSimple.bound.value : ∀ (V : Type) (k : key) (t : SearchTree V),
  bound k t = true → ∀ (d d' : V), lookup d k t = lookup d' k t
(4 VCs)
-/
#guard_msgs in
rcheck bound

-- Proof function for `insert_shadow_equality`
def insert_shadow_pf {V : Type} (x : key) (v v' : V) : SearchTree V → Unit
  | E => ()
  | T l y _ r =>
    if x < y then insert_shadow_pf x v v' l
    else if y < x then insert_shadow_pf x v v' r
    else ()

rspec insert_shadow_pf.ok : {V : Type} → (x : key) → (v : V) → (v' : V) → (t : SearchTree V)
  → {_u : Unit // insert x v' (insert x v t) = insert x v' t}
attribute [local grind] insert in
/--
info: BstSimple.insert_shadow_pf.ok : ∀ (V : Type) (x : key) (v v' : V) (t : SearchTree V),
  insert x v' (insert x v t) = insert x v' t
(4 VCs)
-/
#guard_msgs in
rcheck insert_shadow_pf

/-! ## 5. Reference specification (`partial_map`), `Abs`, and `*_relate` proofs -/

abbrev partial_map (V : Type) := key → Option V

def map_empty {V : Type} : partial_map V := fun _ => none

def map_update {V : Type} (m : partial_map V) (x : key) (v : V) : partial_map V :=
  fun x' => if x = x' then some v else m x'

def map_bound {V : Type} (k : key) (m : partial_map V) : Bool :=
  (m k).isSome

def map_find {V : Type} (d : V) (k : key) (m : partial_map V) : V :=
  (m k).getD d

def map_union {V : Type} (m1 m2 : partial_map V) : partial_map V := fun k =>
  match m1 k, m2 k with
  | none, none => none
  | none, some v => some v
  | some v, none => some v
  | some _, some _ => none

rspec map_empty.apply : {V : Type} → (x : key) → {o : Option V // o = none}
/--
info: BstSimple.map_empty.apply : ∀ (V : Type) (x : key), map_empty x = none
(1 VCs)
-/
#guard_msgs in
rcheck map_empty

rspec map_update.eq_neq : {V : Type} → (m : partial_map V) → (x : key) → (v : V) → (x' : key)
  → {o : Option V // (x = x' → o = some v) ∧ (x ≠ x' → o = m x')}
/--
info: BstSimple.map_update.eq_neq : ∀ (V : Type) (m : partial_map V) (x : key) (v : V) (x' : key),
  (x = x' → map_update m x v x' = some v) ∧ (x ≠ x' → map_update m x v x' = m x')
(4 VCs)
-/
#guard_msgs in
rcheck map_update

rspec map_union.apply : {V : Type} → (m1 : partial_map V) → (m2 : partial_map V) → (k : key)
  → {o : Option V //
      (m2 k = none → o = m1 k) ∧
      (m1 k = none → o = m2 k) ∧
      (∀ v1 v2, m1 k = some v1 → m2 k = some v2 → o = none)}
/--
info: BstSimple.map_union.apply : ∀ (V : Type) (m1 m2 : partial_map V) (k : key),
  (m2 k = none → map_union m1 m2 k = m1 k) ∧
    (m1 k = none → map_union m1 m2 k = m2 k) ∧ ∀ (v1 v2 : V), m1 k = some v1 → m2 k = some v2 → map_union m1 m2 k = none
(8 VCs)
-/
#guard_msgs in
rcheck map_union

-- Abstraction function mapping a `SearchTree` directly to a `partial_map`
def Abs {V : Type} : SearchTree V → partial_map V
  | E => map_empty
  | T l k v r => map_update (map_union (Abs l) (Abs r)) k v

rspec Abs.prop : {V : Type} → ∀ (P : key → V → Prop), (t : {t : SearchTree V // t.ForallT P})
  → {m : partial_map V // ∀ k v, m k = some v → P k v}
/--
info: BstSimple.Abs.prop : ∀ (V : Type) (P : key → V → Prop) (t : SearchTree V),
  ForallT P t → ∀ (k : key) (v : V), Abs t k = some v → P k v
(2 VCs)
-/
#guard_msgs in
rcheck Abs

section Relate

@[local grind =] theorem map_empty_apply {V : Type} (x : key) :
    (map_empty : partial_map V) x = none := rfl
@[local grind =] theorem map_update_apply {V : Type} (m : partial_map V) (x : key) (v : V) (x' : key) :
    map_update m x v x' = if x = x' then some v else m x' := rfl
@[local grind =] theorem map_union_apply {V : Type} (m1 m2 : partial_map V) (k : key) :
    map_union m1 m2 k = match m1 k, m2 k with
      | none, none => none | none, some v => some v
      | some v, none => some v | some _, some _ => none := rfl

-- Proves both `bound_relate` (`(Abs t x).isSome = bound x t`) and
-- `lookup_relate` (`(Abs t x).getD d = lookup d x t`) directly by `rcheck Abs`
rspec Abs.eq : {V : Type} → (t : {t : SearchTree V // t.BST}) → (x : key) → {o : Option V //
  o.isSome = bound x t ∧ ∀ d, o.getD d = lookup d x t}
/--
info: BstSimple.Abs.eq : ∀ (V : Type) (t : SearchTree V),
  t.BST → ∀ (x : key), (Abs t x).isSome = bound x t ∧ ∀ (d : V), (Abs t x).getD d = lookup d x t
(8 VCs)
-/
#guard_msgs in
rcheck Abs

rspec empty.relate : {V : Type} → {t : SearchTree V // ∀ x, Abs t x = map_empty x}
/--
info: BstSimple.empty.relate : ∀ (V : Type) (x : key), Abs empty x = map_empty x
(1 VCs)
-/
#guard_msgs in
rcheck empty

rspec insert.relate : {V : Type} → (x : key) → (v : V) → (t : {t : SearchTree V // t.BST})
  → {t' : SearchTree V //
      ∀ x', (Abs t' x').isSome = (map_update (Abs t) x v x').isSome ∧
            (Abs t' x').getD v = (map_update (Abs t) x v x').getD v}
/--
info: BstSimple.insert.relate : ∀ (V : Type) (x : key) (v : V) (t : SearchTree V),
  t.BST →
    ∀ (x' : key),
      (Abs (insert x v t) x').isSome = (map_update (Abs t) x v x').isSome ∧
        (Abs (insert x v t) x').getD v = (map_update (Abs t) x v x').getD v
(22 VCs)
-/
#guard_msgs in
rcheck insert

end Relate

/-! ### Top-level `*_relate` theorems for `empty`, `bound`, `lookup`, `insert` -/

theorem empty_relate {V : Type} : Abs (@empty V) = map_empty :=
  funext (empty.relate _)

theorem bound_relate {V : Type} (t : SearchTree V) (k : key) (h : t.BST) :
    map_bound k (Abs t) = bound k t :=
  (Abs.eq _ t h k).1

theorem lookup_relate {V : Type} (t : SearchTree V) (d : V) (k : key) (h : t.BST) :
    map_find d k (Abs t) = lookup d k t :=
  (Abs.eq _ t h k).2 d

theorem insert_relate {V : Type} (t : SearchTree V) (k : key) (v : V) (h : t.BST) :
    Abs (insert k v t) = map_update (Abs t) k v := by
  funext x
  obtain ⟨h1, h2⟩ := insert.relate _ k v t h x
  cases h_lhs : Abs (insert k v t) x <;> cases h_rhs : map_update (Abs t) k v x <;> simp_all

/-! ## 6. `elements` properties and `elements_relate` -/

def map_of_list {V : Type} : List (key × V) → partial_map V
  | [] => map_empty
  | (k, v) :: el' => map_update (map_of_list el') k v

rspec pivApp.eq : {V : Type} → (k : key) → (v : V) → (xs : List (key × V)) → (ys : List (key × V))
  → {l : List (key × V) // l = xs ++ (k, v) :: ys}
/--
info: BstSimple.pivApp.eq : ∀ (V : Type) (k : key) (v : V) (xs ys : List (key × V)), pivApp k v xs ys = xs ++ (k, v) :: ys
(2 VCs)
-/
#guard_msgs in
rcheck pivApp

rspec pivApp.pres : {V : Type} → ∀ (P : key × V → Prop), (k : key) → (v : {v : V // P (k, v)})
  → (xs : List {p : key × V // P p}) → (ys : List {p : key × V // P p}) → List {p : key × V // P p}
/--
info: BstSimple.pivApp.pres : ∀ (V : Type) (P : key × V → Prop) (k : key) (v : V),
  P (k, v) →
    ∀ (xs : List (key × V)), List.All P xs → ∀ (ys : List (key × V)), List.All P ys → List.All P (pivApp k v xs ys)
(0 VCs)
-/
#guard_msgs in
rcheck pivApp

rspec pivApp.rel : {V : Type} → (k : key) → (v : V)
  → (xs : {xs : List {p : key × V // p.1 < k} // xs.Rel (fun p q => p.1 < q.1)})
  → (ys : {ys : List {p : key × V // p.1 > k} // ys.Rel (fun p q => p.1 < q.1)})
  → {l : List (key × V) // l.Rel (fun p q => p.1 < q.1)}
/--
info: BstSimple.pivApp.rel : ∀ (V : Type) (k : key) (v : V) (xs : List (key × V)),
  List.All (fun p => p.fst < k) xs ∧ List.Rel (fun p q => p.fst < q.fst) xs →
    ∀ (ys : List (key × V)),
      List.All (fun p => p.fst > k) ys ∧ List.Rel (fun p q => p.fst < q.fst) ys →
        List.Rel (fun p q => p.fst < q.fst) (pivApp k v xs ys)
(10 VCs)
-/
#guard_msgs in
rcheck pivApp

rspec elements.preserves_forall : {V : Type} → ∀ (P : key → V → Prop),
  (t : {t : SearchTree V // t.ForallT P}) → List {p : key × V // P p.1 p.2}
/--
info: BstSimple.elements.preserves_forall : ∀ (V : Type) (P : key → V → Prop) (t : SearchTree V),
  ForallT P t → List.All (fun p => P p.fst p.snd) (elements t)
(10 VCs)
-/
#guard_msgs in
rcheck elements

rspec elements.sorted : {V : Type} → (t : {t : SearchTree V // t.BST})
  → {l : List (key × V) // l.Rel (fun p q => p.1 < q.1)}
/--
info: BstSimple.elements.sorted : ∀ (V : Type) (t : SearchTree V), t.BST → List.Rel (fun p q => p.fst < q.fst) (elements t)
(4 VCs)
-/
#guard_msgs in
rcheck elements using pivApp.rel

rspec elements.complete : {V : Type} → (t : SearchTree V)
  → {l : List (key × V) // ∀ k d, bound k t = true → (k, lookup d k t) ∈ l}
/--
info: BstSimple.elements.complete : ∀ (V : Type) (t : SearchTree V) (k : key) (d : V),
  bound k t = true → (k, lookup d k t) ∈ elements t
(13 VCs)
-/
#guard_msgs in
rcheck elements

rspec elements.complete_inverse : {V : Type} → (t : {t : SearchTree V // t.BST})
  → List {p : key × V // bound p.1 t = true}
/--
info: BstSimple.elements.complete_inverse : ∀ (V : Type) (t : SearchTree V),
  t.BST → List.All (fun p => bound p.fst t = true) (elements t)
(12 VCs)
-/
#guard_msgs in
rcheck elements

rspec elements.correct : {V : Type} → (t : {t : SearchTree V // t.BST})
  → List {p : key × V // bound p.1 t = true ∧ ∀ d, lookup d p.1 t = p.2}
/--
info: BstSimple.elements.correct : ∀ (V : Type) (t : SearchTree V),
  t.BST → List.All (fun p => bound p.fst t = true ∧ ∀ (d : V), lookup d p.fst t = p.snd) (elements t)
(13 VCs)
-/
#guard_msgs in
rcheck elements

rspec bound.elements : {V : Type} → (x : key) → (t : SearchTree V)
  → {b : Bool // b = true → ∃ v, (x, v) ∈ elements t}
/--
info: BstSimple.bound.elements : ∀ (V : Type) (x : key) (t : SearchTree V), bound x t = true → ∃ v, (x, v) ∈ elements t
(4 VCs)
-/
#guard_msgs in
rcheck bound

rspec map_of_list.not_in : {V : Type} → (el : List (key × V)) → (k : key)
  → {o : Option V // k ∉ el.map Prod.fst → o = none}
/--
info: BstSimple.map_of_list.not_in : ∀ (V : Type) (el : List (key × V)) (k : key),
  ¬k ∈ List.map Prod.fst el → map_of_list el k = none
(1 VCs)
-/
#guard_msgs in
rcheck map_of_list

rspec map_of_list.in : {V : Type} → (el : {el : List (key × V) // (el.map Prod.fst).Nodup})
  → (k : key) → {o : Option V // ∀ v, (k, v) ∈ el → o = some v}
/--
info: BstSimple.map_of_list.in : ∀ (V : Type) (el : List (key × V)),
  (List.map Prod.fst el).Nodup → ∀ (k : key) (v : V), (k, v) ∈ el → map_of_list el k = some v
(3 VCs)
-/
#guard_msgs in
rcheck map_of_list

private theorem pairwise_of_rel {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Rel R → l.Pairwise R
  | [], _ => .nil
  | _ :: _, h => by
    simp only [List.Rel, LL.List.All_iff] at h
    exact List.pairwise_cons.2 ⟨h.2.1, pairwise_of_rel h.2.2⟩

theorem elements_nodup_keys {V : Type} (t : SearchTree V) (h : t.BST) :
    ((elements t).map Prod.fst).Nodup :=
  (List.pairwise_map.2 (pairwise_of_rel (elements.sorted _ t h))).imp Nat.ne_of_lt

theorem elements_relate {V : Type} (t : SearchTree V) (h : t.BST) :
    map_of_list (elements t) = Abs t := by
  funext x
  obtain ⟨hb_eq, hv_eq⟩ := Abs.eq _ t h x
  cases hb : bound x t
  · cases ha : Abs t x with
    | some _ => simp [ha, hb] at hb_eq
    | none =>
      refine map_of_list.not_in _ _ x fun hx => ?_
      obtain ⟨⟨k, v⟩, hm, rfl⟩ := List.mem_map.1 hx
      simpa [hb] using LL.List.All_iff.1 (elements.complete_inverse _ t h) (k, v) hm
  · cases t with
    | E => simp [bound] at hb
    | T l k d r =>
      cases ha : Abs (T l k d r) x with
      | none => simp [ha, hb] at hb_eq
      | some w =>
        have hw : w = lookup d x (T l k d r) := by simpa [ha] using hv_eq d
        subst hw
        exact map_of_list.in _ _ (elements_nodup_keys _ h) x _ (elements.complete _ _ x d hb)

end BstSimple
