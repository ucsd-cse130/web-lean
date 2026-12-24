import Lectures.Check   -- `#check_prop`: random testing with Plausible

/-
  Lecture: Binary Search Trees & How to Specify It! (Week 5)

  Inspired by John Hughes, "How to Specify It!: A Guide to Writing Properties
  of Pure Functions" (2020).

  Snippets shown on the slides are delimited by

      -- ANCHOR: name
      ...
      -- ANCHOR_END: name

  and included in `content/lectures/05-bst.typ` via `#snippet("BST", "name")`.
  Code answers are written as `/-?-/answer/-?-/`: Lean checks the real answer,
  and the slide shows `???` in its place.
-/

namespace BSTLecture

/-! ## Motivation: The Oracle Problem & Shrinking (`reverse`) -/

-- ANCHOR: reverse-test
#guard [1, 2, 3].reverse == [3, 2, 1]
-- ANCHOR_END: reverse-test

-- ANCHOR: reverse-prop
def propReverseInv : Prop :=
  ∀ xs : List Int, xs.reverse.reverse = xs

#check_prop propReverseInv
-- ANCHOR_END: reverse-prop

-- ANCHOR: reverse-wrong-prop
def propReverseWrong : Prop :=
  ∀ xs : List Int, xs.reverse = xs
-- ANCHOR_END: reverse-wrong-prop

/--
error:
===================
Found a counter-example!
xs := [0, 1]
issue: [1, 0] = [0, 1] does not hold
(6 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: reverse-wrong-check
#check_prop propReverseWrong {randomSeed := some 42}
-- ANCHOR_END: reverse-wrong-check

/-! ## Binary Search Trees as Finite Maps -/

-- ANCHOR: bst-type
abbrev Key := Int
abbrev Val := Int

inductive BST (α : Type) where
  | leaf
  | branch (left : BST α) (key : Key) (val : α) (right : BST α)
  deriving Repr, DecidableEq

abbrev Tree := BST Val
-- ANCHOR_END: bst-type

namespace BST

-- ANCHOR: nil
def nil : BST α := .leaf
-- ANCHOR_END: nil

-- ANCHOR: sample-tree
def t123 : BST String :=
  .branch
    (.branch .leaf 1 "one" .leaf)
    2 "two"
    (.branch .leaf 3 "three" .leaf)
-- ANCHOR_END: sample-tree

-- ANCHOR: find
def find (k : Key) (t : BST α) : Option α :=
  /-?-/
  match t with
  | .leaf => none
  | .branch l k' v' r =>
    if k < k' then find k l
    else if k > k' then find k r
    else some v'
  /-?-/
-- ANCHOR_END: find

-- ANCHOR: find-tests
#guard find 2 t123 == some "two"
#guard find 3 t123 == some "three"
#guard find 4 t123 == none
-- ANCHOR_END: find-tests

-- ANCHOR: insert
def insert (k : Key) (v : α) (t : BST α) : BST α :=
  /-?-/
  match t with
  | .leaf => .branch .leaf k v .leaf
  | .branch l k' v' r =>
    if k < k' then .branch (insert k v l) k' v' r
    else if k > k' then .branch l k' v' (insert k v r)
    else .branch l k v r
  /-?-/
-- ANCHOR_END: insert

-- ANCHOR: insert-tests
#guard find 4 (insert 4 "four" t123) == some "four"
#guard find 2 (insert 2 "TWO" t123)  == some "TWO"
#guard find 1 (insert 4 "four" t123) == some "one"
-- ANCHOR_END: insert-tests

-- ANCHOR: delete
def deleteMin (l : BST α) (k : Key) (v : α) (r : BST α) : Key × α × BST α :=
  match l with
  | .leaf => (k, v, r)
  | .branch ll lk lv lr =>
    let (mk, mv, l') := deleteMin ll lk lv lr
    (mk, mv, .branch l' k v r)

def delete (k : Key) (t : BST α) : BST α :=
  /-?-/
  match t with
  | .leaf => .leaf
  | .branch l k' v' r =>
    if k < k' then .branch (delete k l) k' v' r
    else if k > k' then .branch l k' v' (delete k r)
    else
      match r with
      | .leaf => l
      | .branch rl rk rv rr =>
        let (mk, mv, r') := deleteMin rl rk rv rr
        .branch l mk mv r'
  /-?-/
-- ANCHOR_END: delete

-- ANCHOR: delete-tests
#guard find 2 (delete 2 t123) == none
#guard find 1 (delete 2 t123) == some "one"
#guard find 3 (delete 2 t123) == some "three"
-- ANCHOR_END: delete-tests

-- ANCHOR: union
def union (t1 t2 : BST α) : BST α :=
  match t1, t2 with
  | .leaf, _ => t2
  | _, .leaf => t1
  | .branch l k v r, _ =>
    insert k v (union l (union r t2))
-- ANCHOR_END: union

-- ANCHOR: union-tests
def t24 : BST String :=
  .branch .leaf 2 "SECOND" (.branch .leaf 4 "four" .leaf)

#guard find 1 (union t123 t24) == some "one"
#guard find 2 (union t123 t24) == some "two"    -- left-biased!
#guard find 4 (union t123 t24) == some "four"
-- ANCHOR_END: union-tests

-- ANCHOR: toList
def toList (t : BST α) : List (Key × α) :=
  /-?-/
  match t with
  | .leaf => []
  | .branch l k v r => toList l ++ [(k, v)] ++ toList r
  /-?-/

def keys (t : BST α) : List Key :=
  (toList t).map Prod.fst
-- ANCHOR_END: toList

-- ANCHOR: toList-tests
#guard toList t123 == [(1, "one"), (2, "two"), (3, "three")]
#guard keys t123   == [1, 2, 3]
-- ANCHOR_END: toList-tests

/-! ## Approach 1: Validity Testing (Invariants) -/

-- ANCHOR: valid
def valid (t : BST α) : Bool :=
  match t with
  | .leaf => true
  | .branch l k _ r =>
    valid l && valid r &&
    (keys l).all (· < k) &&
    (keys r).all (· > k)
-- ANCHOR_END: valid

-- ANCHOR: valid-tests
#guard valid t123 == true
#guard valid (.branch (.branch .leaf 5 "x" .leaf) 2 "y" .leaf) == false
-- ANCHOR_END: valid-tests

/-! ## Generating & Shrinking Random BSTs -/

-- ANCHOR: fromList
def fromList (kvs : List (Key × α)) : BST α :=
  kvs.foldr (fun (k, v) acc => insert k v acc) nil
-- ANCHOR_END: fromList

-- ANCHOR: raw-shrink
def rawShrink (t : Tree) : List Tree :=
  match t with
  | .leaf => []
  | .branch l k v r =>
    [l, r]
    ++ (Plausible.Shrinkable.shrink k).map (fun k' => .branch l k' v r)
    ++ (Plausible.Shrinkable.shrink v).map (fun v' => .branch l k v' r)
    ++ (rawShrink l).map (fun l' => .branch l' k v r)
    ++ (rawShrink r).map (fun r' => .branch l k v r')
-- ANCHOR_END: raw-shrink

-- ANCHOR: arbitrary-tree
instance : Plausible.Arbitrary Tree where
  arbitrary := do
    let kvs : List (Key × Val) ← Plausible.Arbitrary.arbitrary
    return fromList kvs

instance : Plausible.Shrinkable Tree where
  shrink t := (rawShrink t).filter valid
-- ANCHOR_END: arbitrary-tree

-- ANCHOR: raw-shrink-prop
def propRawShrinkValid : Prop :=
  ∀ t : Tree, valid t = true → (rawShrink t).filter (fun s => !valid s) = []
-- ANCHOR_END: raw-shrink-prop

/--
error:
===================
Found a counter-example!
t := BSTLecture.BST.branch (BSTLecture.BST.leaf) 0 0 (BSTLecture.BST.branch (BSTLecture.BST.leaf) 1 0 (BSTLecture.BST.leaf))
guard: true
issue: [BSTLecture.BST.branch
   (BSTLecture.BST.leaf)
   0
   0
   (BSTLecture.BST.branch (BSTLecture.BST.leaf) 0 0 (BSTLecture.BST.leaf)),
 BSTLecture.BST.branch
   (BSTLecture.BST.leaf)
   0
   0
   (BSTLecture.BST.branch (BSTLecture.BST.leaf) 0 0 (BSTLecture.BST.leaf))] = [] does not hold
(6 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: raw-shrink-check
#check_prop propRawShrinkValid {randomSeed := some 42}
-- ANCHOR_END: raw-shrink-check

-- ANCHOR: test-your-tests
def propArbitraryValid : Prop :=
  ∀ t : Tree, valid t = true

def propShrinkValid : Prop :=
  ∀ t : Tree, valid t = true → (Plausible.Shrinkable.shrink t).all valid = true

#check_prop propArbitraryValid
#check_prop propShrinkValid
-- ANCHOR_END: test-your-tests

-- ANCHOR: validity-props
#guard valid (nil : Tree) == true

def propInsertValid : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree), valid (insert k v t) = true

def propDeleteValid : Prop :=
  ∀ (k : Key) (t : Tree), valid (delete k t) = true

def propUnionValid : Prop :=
  ∀ (t1 t2 : Tree), valid (union t1 t2) = true
-- ANCHOR_END: validity-props

-- ANCHOR: validity-check
#check_prop propInsertValid
#check_prop propDeleteValid
#check_prop propUnionValid
-- ANCHOR_END: validity-check

/-! ## Approach 2: Postconditions -/

-- ANCHOR: post-props
def propInsertPost : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree) (k' : Key),
    find k' (insert k v t) = if k == k' then some v else find k' t

def propInsertPostSameKey : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree),
    find k (insert k v t) = some v

def propDeletePost : Prop :=
  ∀ (k : Key) (t : Tree) (k' : Key),
    find k' (delete k t) = if k == k' then none else find k' t

def propUnionPost : Prop :=
  ∀ (t1 t2 : Tree) (k : Key),
    find k (union t1 t2) = (find k t1 <|> find k t2)
-- ANCHOR_END: post-props

-- ANCHOR: post-check
#check_prop propInsertPost
#check_prop propInsertPostSameKey
#check_prop propDeletePost
#check_prop propUnionPost
-- ANCHOR_END: post-check

-- ANCHOR: find-post-props
def propFindPostPresent : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree), find k (insert k v t) = some v

def propFindPostAbsent : Prop :=
  ∀ (k : Key) (t : Tree), find k (delete k t) = none

def propInsertDeleteComplete : Prop :=
  ∀ (k : Key) (t : Tree),
    (match find k t with
     | none   => t == delete k t
     | some v => t == insert k v t) = true
-- ANCHOR_END: find-post-props

-- ANCHOR: find-post-check
#check_prop propFindPostPresent
#check_prop propFindPostAbsent
#check_prop propInsertDeleteComplete
-- ANCHOR_END: find-post-check

/-! ## Approach 3: Metamorphic Properties & Equivalence -/

-- ANCHOR: meta-eq-prop
def propInsertInsertEq : Prop :=
  ∀ (k : Key) (v : Val) (k' : Key) (v' : Val) (t : Tree),
    insert k v (insert k' v' t) =
      if k == k' then insert k v t else insert k' v' (insert k v t)
-- ANCHOR_END: meta-eq-prop

/--
error:
===================
Found a counter-example!
k := 0
v := -1
k' := 1
v' := -1
t := BSTLecture.BST.branch (BSTLecture.BST.leaf) (-1) (-1) (BSTLecture.BST.leaf)
issue: BSTLecture.BST.branch
  (BSTLecture.BST.leaf)
  (-1)
  (-1)
  (BSTLecture.BST.branch
    (BSTLecture.BST.branch (BSTLecture.BST.leaf) 0 (-1) (BSTLecture.BST.leaf))
    1
    (-1)
    (BSTLecture.BST.leaf)) = BSTLecture.BST.branch
  (BSTLecture.BST.leaf)
  (-1)
  (-1)
  (BSTLecture.BST.branch
    (BSTLecture.BST.leaf)
    0
    (-1)
    (BSTLecture.BST.branch (BSTLecture.BST.leaf) 1 (-1) (BSTLecture.BST.leaf))) does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: meta-eq-check
#check_prop propInsertInsertEq {randomSeed := some 42}
-- ANCHOR_END: meta-eq-check

-- ANCHOR: equiv
abbrev equiv (t1 t2 : BST α) : Prop :=
  toList t1 = toList t2

infix:50 " ≃ " => equiv
-- ANCHOR_END: equiv

-- ANCHOR: meta-comm-prop
def propInsertInsertComm : Prop :=
  ∀ (k : Key) (v : Val) (k' : Key) (v' : Val) (t : Tree),
    insert k v (insert k' v' t) ≃ insert k' v' (insert k v t)
-- ANCHOR_END: meta-comm-prop

/--
error:
===================
Found a counter-example!
k := 0
v := 1
k' := 0
v' := -1
t := BSTLecture.BST.leaf
issue: [(0, 1)] = [(0, -1)] does not hold
(1 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: meta-comm-check
#check_prop propInsertInsertComm {randomSeed := some 42, maxSize := 4}
-- ANCHOR_END: meta-comm-check

-- ANCHOR: meta-props
def propInsertInsert : Prop :=
  ∀ (k : Key) (v : Val) (k' : Key) (v' : Val) (t : Tree),
    insert k v (insert k' v' t) ≃
      if k == k' then insert k v t else insert k' v' (insert k v t)

def propInsertDelete : Prop :=
  ∀ (k : Key) (v : Val) (k' : Key) (t : Tree),
    insert k v (delete k' t) ≃
      if k == k' then insert k v t else delete k' (insert k v t)

def propInsertUnion : Prop :=
  ∀ (k : Key) (v : Val) (t1 t2 : Tree),
    insert k v (union t1 t2) ≃ union (insert k v t1) t2

def propDeleteDelete : Prop :=
  ∀ (k k' : Key) (t : Tree),
    delete k (delete k' t) ≃ delete k' (delete k t)

def propDeleteUnion : Prop :=
  ∀ (k : Key) (t1 t2 : Tree),
    delete k (union t1 t2) ≃ union (delete k t1) (delete k t2)

def propUnionAssoc : Prop :=
  ∀ (t1 t2 t3 : Tree),
    union (union t1 t2) t3 ≃ union t1 (union t2 t3)
-- ANCHOR_END: meta-props

-- ANCHOR: meta-check
#check_prop propInsertInsert
#check_prop propInsertDelete
#check_prop propInsertUnion
#check_prop propDeleteDelete
#check_prop propDeleteUnion
#check_prop propUnionAssoc
-- ANCHOR_END: meta-check

-- ANCHOR: meta-weak
def propInsertInsertWeak : Prop :=
  ∀ (k : Key) (v : Val) (k' : Key) (v' : Val) (t : Tree),
    k ≠ k' →
      insert k v (insert k' v' t) ≃ insert k' v' (insert k v t)
-- ANCHOR_END: meta-weak

#check_prop propInsertInsertWeak

/-! ## Approach 4: Inductive Testing -/

-- ANCHOR: inductive-union
def propUnionNil : Prop :=
  ∀ t : Tree, union nil t = t

def propUnionInsert : Prop :=
  ∀ (k : Key) (v : Val) (t1 t2 : Tree),
    union (insert k v t1) t2 ≃ insert k v (union t1 t2)

#check_prop propUnionNil
#check_prop propUnionInsert
-- ANCHOR_END: inductive-union

-- ANCHOR: insertions
def insertions (t : BST α) : List (Key × α) :=
  match t with
  | .leaf => []
  | .branch l k v r => (k, v) :: insertions l ++ insertions r

def buildFromInsertions (kvs : List (Key × α)) : BST α :=
  kvs.foldl (fun acc (k, v) => insert k v acc) nil
-- ANCHOR_END: insertions

-- ANCHOR: insert-complete
def propInsertComplete : Prop :=
  ∀ t : Tree, t = buildFromInsertions (insertions t)

def propInsertCompleteDelete : Prop :=
  ∀ (k : Key) (t : Tree),
    delete k t = buildFromInsertions (insertions (delete k t))

def propInsertCompleteUnion : Prop :=
  ∀ (t1 t2 : Tree),
    union t1 t2 = buildFromInsertions (insertions (union t1 t2))

#check_prop propInsertComplete
#check_prop propInsertCompleteDelete
#check_prop propInsertCompleteUnion
-- ANCHOR_END: insert-complete

/-! ## Approach 5: Model-Based Properties -/

-- ANCHOR: model-ops
def deleteKey (k : Key) (kvs : List (Key × α)) : List (Key × α) :=
  kvs.filter (fun (k', _) => k' != k)

def sortedInsert (k : Key) (v : α) (kvs : List (Key × α)) : List (Key × α) :=
  match kvs with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k < k' then (k, v) :: (k', v') :: rest
    else (k', v') :: sortedInsert k v rest

def modelInsert (k : Key) (v : α) (kvs : List (Key × α)) : List (Key × α) :=
  sortedInsert k v (deleteKey k kvs)

def modelUnion (kvs1 kvs2 : List (Key × α)) : List (Key × α) :=
  kvs1.foldr (fun (k, v) acc => modelInsert k v acc) kvs2

def modelFind (k : Key) (kvs : List (Key × α)) : Option α :=
  match kvs with
  | [] => none
  | (k', v') :: rest => if k == k' then some v' else modelFind k rest
-- ANCHOR_END: model-ops

-- ANCHOR: model-bad-prop
def propInsertModelBad : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree),
    toList (insert k v t) = sortedInsert k v (toList t)
-- ANCHOR_END: model-bad-prop

/--
error:
===================
Found a counter-example!
k := -1
v := 0
t := BSTLecture.BST.branch (BSTLecture.BST.leaf) (-1) 0 (BSTLecture.BST.leaf)
issue: [(-1, 0)] = [(-1, 0), (-1, 0)] does not hold
(11 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: model-bad-check
#check_prop propInsertModelBad {randomSeed := some 42}
-- ANCHOR_END: model-bad-check

-- ANCHOR: model-props
#guard toList (nil : Tree) == []

def propInsertModel : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree),
    toList (insert k v t) = modelInsert k v (toList t)

def propDeleteModel : Prop :=
  ∀ (k : Key) (t : Tree),
    toList (delete k t) = deleteKey k (toList t)

def propUnionModel : Prop :=
  ∀ (t1 t2 : Tree),
    toList (union t1 t2) = modelUnion (toList t1) (toList t2)

def propFindModel : Prop :=
  ∀ (k : Key) (t : Tree),
    find k t = modelFind k (toList t)
-- ANCHOR_END: model-props

-- ANCHOR: model-check
#check_prop propInsertModel
#check_prop propDeleteModel
#check_prop propUnionModel
#check_prop propFindModel
-- ANCHOR_END: model-check

/-! ## Bug Hunting: Planted Bugs (Hughes §5) -/

namespace Buggy

-- Bug #3: insert fails to update an existing key, leaving the tree unchanged
-- ANCHOR: bug-no-update
def insertNoUpdate (k : Key) (v : α) (t : BST α) : BST α :=
  match t with
  | .leaf => .branch .leaf k v .leaf
  | .branch l k' v' r =>
    if k < k' then .branch (insertNoUpdate k v l) k' v' r
    else if k > k' then .branch l k' v' (insertNoUpdate k v r)
    else .branch l k' v' r     -- BUG! kept old value `v'` instead of `v`
-- ANCHOR_END: bug-no-update

-- Passes validity AND weak metamorphic property!
-- ANCHOR: bug-passes
def propBugValid : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree), valid (insertNoUpdate k v t) = true

def propBugWeak : Prop :=
  ∀ (k : Key) (v : Val) (k' : Key) (v' : Val) (t : Tree),
    k ≠ k' →
      insertNoUpdate k v (insertNoUpdate k' v' t) ≃
        insertNoUpdate k' v' (insertNoUpdate k v t)

#check_prop propBugValid    -- passes!
#check_prop propBugWeak     -- passes!
-- ANCHOR_END: bug-passes

-- Caught immediately by the model-based property!
-- ANCHOR: bug-model-prop
def propBugModel : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree),
    toList (insertNoUpdate k v t) = modelInsert k v (toList t)
-- ANCHOR_END: bug-model-prop

/--
error:
===================
Found a counter-example!
k := -1
v := 0
t := BSTLecture.BST.branch (BSTLecture.BST.leaf) (-1) 1 (BSTLecture.BST.leaf)
issue: [(-1, 1)] = [(-1, 0)] does not hold
(10 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: bug-model-check
#check_prop propBugModel {randomSeed := some 42}
-- ANCHOR_END: bug-model-check

end Buggy

/-! ## Step 5: From Testing to Formal Proofs! -/

-- ANCHOR: bst-proofs
theorem FindNil (k : Key) : find k (nil : BST α) = none := by
  rfl

theorem UnionNil (t : BST α) : union nil t = t := by
  rfl

theorem FindInsertSame (k : Key) (v : α) (t : BST α) :
    find k (insert k v t) = some v := by
  induction t with
  | leaf => simp [insert, find]
  | branch l k' v' r ihl ihr =>
    unfold insert
    split
    · simp [find, *]
    · split
      · simp [find, *]
      · simp [find, *]
-- ANCHOR_END: bst-proofs

-- ANCHOR: bst-proof-valid
theorem MemKeysInsert (k : Key) (v : α) (t : BST α) (x : Key) :
    x ∈ keys (insert k v t) → x = k ∨ x ∈ keys t := by
  induction t with
  | leaf =>
    simp [insert, keys, toList]
  | branch l k' v' r ihl ihr =>
    unfold insert
    split
    · simp [keys, toList] at ihl ⊢
      grind
    · split
      · simp [keys, toList] at ihr ⊢
        grind
      · simp [keys, toList]
        grind

theorem InsertValid (k : Key) (v : α) (t : BST α) :
    valid t = true → valid (insert k v t) = true := by
  induction t with
  | leaf =>
    intro _
    simp [insert, valid, keys, toList]
  | branch l k' v' r ihl ihr =>
    intro h
    simp [valid] at h
    rcases h with ⟨⟨⟨hvl, hvr⟩, hkl⟩, hkr⟩
    unfold insert
    split
    · rename_i hlt
      simp [valid, ihl hvl, hvr]
      refine ⟨?_, hkr⟩
      intro x hx
      rcases MemKeysInsert k v l x hx with rfl | hx'
      · exact hlt
      · exact hkl x hx'
    · split
      · rename_i _ hgt
        simp [valid, hvl, ihr hvr]
        refine ⟨hkl, ?_⟩
        intro x hx
        rcases MemKeysInsert k v r x hx with rfl | hx'
        · exact hgt
        · exact hkr x hx'
      · rename_i h1 h2
        have heq : k = k' := Int.le_antisymm (Int.not_lt.mp h2) (Int.not_lt.mp h1)
        subst heq
        simp [valid, hvl, hvr]
        exact ⟨hkl, hkr⟩
-- ANCHOR_END: bst-proof-valid

/-! ## All Eight Buggy Variants (Hughes §5, Fig. 7)

Each variant below implements one of the eight planted bugs from John Hughes,
"How to Specify It!" (Fig. 7). The comment on each definition lists the exact
Plausible properties in this file that it violates (and the relevant ones that
still pass), verified by testing each variant against the properties above.
-/

namespace BuggyVariants

/--
Bug #1 (`insert`): discards the existing tree, returning a single-node tree
containing only the newly inserted entry.

- **Violates:** `propInsertPost`, `propInsertDeleteComplete`,
  `propInsertInsert`, `propInsertInsertWeak`, `propInsertUnion`,
  `propUnionInsert`, `propInsertComplete`, `propInsertCompleteDelete`,
  `propInsertCompleteUnion`, `propInsertModel`.
- **Passes:** `propArbitraryValid`, `propInsertValid`,
  `propInsertPostSameKey`, `propFindPostPresent`, `propInsertDelete`
  (single-node trees are always valid, contain `k ↦ v`, and deleting `k' ≠ k`
  from a singleton `{k ↦ v}` leaves it unchanged).
-/
def insertDiscard (k : Key) (v : α) (_t : BST α) : BST α :=
  .branch .leaf k v .leaf

/--
Bug #2 (`insert`): fails to recognize an existing key, inserting a duplicate
entry into the right subtree instead.

- **Violates:** `propArbitraryValid` (when `fromList` uses `insertDuplicate`),
  `propInsertValid`, `propInsertPost`, `propInsertPostSameKey`,
  `propFindPostPresent`, `propInsertDeleteComplete`, `propInsertInsert`,
  `propInsertDelete`, `propInsertUnion`, `propUnionInsert`, `propInsertModel`.
- **Passes** (on valid input trees): `propInsertInsertWeak`,
  `propInsertComplete`, `propInsertCompleteDelete`, `propInsertCompleteUnion`.
- **Note (Hughes §5.1):** If `Arbitrary Tree` (`fromList`) uses this buggy
  `insert`, it generates invalid trees and triggers false positives in
  unrelated `delete` and `union` properties (`propDeleteValid`,
  `propUnionValid`, `propDeletePost`, `propDeleteModel`, `propUnionModel`, …).
-/
def insertDuplicate (k : Key) (v : α) (t : BST α) : BST α :=
  match t with
  | .leaf => .branch .leaf k v .leaf
  | .branch l k' v' r =>
    if k < k' then .branch (insertDuplicate k v l) k' v' r
    else .branch l k' v' (insertDuplicate k v r)  -- BUG! missing `k == k'` case

/--
Bug #3 (`insert`): fails to update an existing key, leaving the tree unchanged
instead. (Also demonstrated in `Buggy.insertNoUpdate` above.)

- **Violates:** `propInsertPost`, `propInsertPostSameKey`,
  `propFindPostPresent`, `propInsertInsert`, `propInsertDelete`,
  `propInsertUnion`, `propUnionInsert`, `propInsertModel`.
- **Passes:** `propArbitraryValid`, `propInsertValid`,
  `propInsertDeleteComplete`, `propInsertInsertWeak`, `propInsertComplete`,
  `propInsertCompleteDelete`, `propInsertCompleteUnion`.
-/
def insertNoUpdate (k : Key) (v : α) (t : BST α) : BST α :=
  match t with
  | .leaf => .branch .leaf k v .leaf
  | .branch l k' v' r =>
    if k < k' then .branch (insertNoUpdate k v l) k' v' r
    else if k > k' then .branch l k' v' (insertNoUpdate k v r)
    else .branch l k' v' r  -- BUG! keeps old value `v'` instead of `v`

/--
Bug #4 (`delete`): fails to rebuild the tree above the deleted key, returning
only the modified subtree from the recursive call.

- **Violates:** `propDeletePost`, `propInsertDeleteComplete`,
  `propInsertDelete`, `propDeleteDelete`, `propDeleteUnion`, `propDeleteModel`.
- **Passes:** `propDeleteValid`, `propFindPostAbsent`,
  `propInsertCompleteDelete` (every subtree of a valid BST is valid, and `k`
  really is absent from the returned subtree).
-/
def deleteDropAbove (k : Key) (t : BST α) : BST α :=
  match t with
  | .leaf => .leaf
  | .branch l k' _ r =>
    if k < k' then deleteDropAbove k l       -- BUG! drops `k'`, `v'`, and `r`
    else if k > k' then deleteDropAbove k r  -- BUG! drops `l`, `k'`, and `v'`
    else
      match r with
      | .leaf => l
      | .branch rl rk rv rr =>
        let (mk, mv, r') := deleteMin rl rk rv rr
        .branch l mk mv r'

/--
Bug #5 (`delete`): key comparisons are reversed (`<` and `>` swapped), so
deletion only works when `k` is at the root of the tree.

- **Violates:** `propDeletePost`, `propFindPostAbsent`, `propDeleteDelete`,
  `propDeleteUnion`, `propDeleteModel`.
- **Passes:** `propDeleteValid`, `propInsertDeleteComplete`,
  `propInsertDelete`, `propInsertCompleteDelete` (searching the wrong subtree
  never finds `k`, so non-root deletions are no-ops on valid BSTs).
-/
def deleteReversed (k : Key) (t : BST α) : BST α :=
  match t with
  | .leaf => .leaf
  | .branch l k' v' r =>
    if k > k' then .branch (deleteReversed k l) k' v' r       -- BUG! reversed `<` and `>`
    else if k < k' then .branch l k' v' (deleteReversed k r)  -- BUG! reversed `<` and `>`
    else
      match r with
      | .leaf => l
      | .branch rl rk rv rr =>
        let (mk, mv, r') := deleteMin rl rk rv rr
        .branch l mk mv r'

/--
Bug #6 (`union`): wrongly assumes that all keys in `t1` are strictly smaller
than all keys in `t2`, simply attaching `t2` onto the rightmost leaf of `t1`.

- **Violates:** `propUnionValid`, `propUnionPost`, `propInsertUnion`,
  `propDeleteUnion`, `propUnionInsert`, `propInsertCompleteUnion`,
  `propUnionModel`.
- **Passes:** `propUnionNil`, `propUnionAssoc` (`toList (unionAssumeOrdered t1 t2)`
  is `toList t1 ++ toList t2`, which is still associative under `≃`).
-/
def unionAssumeOrdered (t1 t2 : BST α) : BST α :=
  match t1, t2 with
  | .leaf, _ => t2
  | _, .leaf => t1
  | .branch l1 k1 v1 r1, _ =>
    .branch l1 k1 v1 (unionAssumeOrdered r1 t2)  -- BUG! assumes all keys of `t1` < all keys of `t2`

/--
Bug #7 (`union`): wrongly assumes that if the root key of `t1` is smaller than
the root key of `t2`, then *all* keys in `t1` are smaller than the root key of
`t2` (and symmetrically when `k1 > k2`).

- **Violates:** `propUnionValid`, `propUnionPost`, `propInsertUnion`,
  `propDeleteUnion`, `propUnionAssoc`, `propUnionInsert`,
  `propInsertCompleteUnion`, `propUnionModel`.
- **Passes:** `propUnionNil`.
-/
def unionCompareRoots (t1 t2 : BST α) : BST α :=
  match t1, t2 with
  | .leaf, _ => t2
  | _, .leaf => t1
  | .branch l1 k1 v1 r1, .branch l2 k2 v2 r2 =>
    if k1 < k2 then
      -- BUG! `r1` may contain keys ≥ `k2`, violating BST order under `k2`
      .branch (unionCompareRoots (.branch l1 k1 v1 r1) l2) k2 v2 r2
    else if k1 > k2 then
      -- BUG! `l1` may contain keys ≤ `k2`, violating BST order under `k2`
      .branch l2 k2 v2 (unionCompareRoots (.branch l1 k1 v1 r1) r2)
    else
      .branch (unionCompareRoots l1 l2) k1 v1 (unionCompareRoots r1 r2)

/--
Bug #8 (`union`): always produces a valid BST containing the union of the keys,
except that when both trees contain the same key, the left argument does not
always take priority (left wins when `k1 < k2`, right wins when `k1 ≥ k2`).

- **Violates:** `propUnionPost`, `propInsertUnion`, `propDeleteUnion`,
  `propUnionAssoc`, `propUnionInsert`, `propUnionModel`.
- **Passes:** `propUnionValid`, `propUnionNil`, `propInsertCompleteUnion`.
-/
def unionWrongPriority (t1 t2 : BST α) : BST α :=
  match t1, t2 with
  | .leaf, _ => t2
  | _, .leaf => t1
  | .branch l1 k1 v1 r1, .branch l2 k2 v2 r2 =>
    if k1 < k2 then
      insert k1 v1 (union l1 (union r1 (.branch l2 k2 v2 r2)))
    else
      -- BUG! right tree takes priority whenever `k1 ≥ k2`
      insert k2 v2 (union l2 (union r2 (.branch l1 k1 v1 r1)))

/--
Bonus Bug #9 (`find`): key comparisons are reversed (`<` and `>` swapped), so
`find` recurses on the wrong subtree and only finds keys at the root.

- **Violates:** `propInsertPost`, `propInsertPostSameKey`, `propDeletePost`
  (when deleting the root promotes `k'` to the root, though rarely hit by
  random keys), `propUnionPost`, `propFindPostPresent`,
  `propInsertDeleteComplete`, `propFindModel`.
- **Violated Categories:** POST, MBT.
- **Passes:** `propFindPostAbsent` (after `delete k t`, `k` is absent from the
  entire tree, so searching the wrong subtree still returns `none`), plus all
  INV, META, and INDUCTIVE properties (none of which call `find`).
-/
def findReversed (k : Key) (t : BST α) : Option α :=
  match t with
  | .leaf => none
  | .branch l k' v' r =>
    if k > k' then findReversed k l       -- BUG! reversed `<` and `>`
    else if k < k' then findReversed k r  -- BUG! reversed `<` and `>`
    else some v'

end BuggyVariants

end BST

end BSTLecture
