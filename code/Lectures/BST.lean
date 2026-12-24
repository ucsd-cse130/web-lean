import Lectures.Check   -- `#check_prop`: random testing with Plausible

/-
  Lecture: Binary Search Trees & Specifications (Week 5)

  Follows `BST-plan.md`:
    - Part 0: Key-Value ("association") lists (`Assoc`)
    - Part I: BST datatype, invariants (`inv`), generators
    - Part II: `BST.insert` (buggy variants `insert1`..`insert3` + exercise)
    - Part III: `BST.find` (buggy variant `find1` + exercise + `post` specs)
    - Part IV: `BST.union` (buggy variants `union1`..`union3` + exercise + `post` specs)
    - Part V: Model-Based Testing (`abs`, `=~=`, `mbt` specs)

  Snippets shown on the slides are delimited by `-- ANCHOR: name` / `-- ANCHOR_END: name`
  and included in `content/lectures/05-bst.typ` via `#snippet("BST", "name")`.
  Exercise answers are written between `/-?-/.../-?-/` markers, which render as `???`.
-/

-- ANCHOR: key-val-types
abbrev Key := Int
abbrev Val := Int
-- ANCHOR_END: key-val-types

/-! ## Part 0: Key-Value ("Association") Lists -/

-- ANCHOR: assoc-type
abbrev Assoc (α : Type) := List (Key × α)
-- ANCHOR_END: assoc-type

namespace Assoc

-- ANCHOR: assoc-ops
def empty : Assoc α := []

def insert (k : Key) (v : α) (kvs : Assoc α) : Assoc α :=
  (k, v) :: kvs

def find (k : Key) (kvs : Assoc α) : Option α :=
  match kvs with
  | []               => none
  | (k', v') :: rest => if k == k' then some v' else find k rest

def union (kvs1 kvs2 : Assoc α) : Assoc α :=
  kvs1 ++ kvs2
-- ANCHOR_END: assoc-ops

-- ANCHOR: assoc-tests
def m1 : Assoc String := insert 2 "two" (insert 1 "one" empty)
def m2 : Assoc String := insert 2 "TWO" (insert 3 "three" empty)

#guard find 1 (empty : Assoc String) == none
#guard find 1 m1 == some "one"
#guard find 2 m1 == some "two"
#guard find 3 m1 == none
#guard find 2 (insert 2 "new" m1) == some "new"     -- first match wins!
#guard find 2 (union m1 m2) == some "two"           -- left-biased!
#guard find 3 (union m1 m2) == some "three"
-- ANCHOR_END: assoc-tests

end Assoc

/-! ## Part I: BST Datatype & Invariant -/

-- ANCHOR: bst-type
inductive BST (α : Type) where
  | leaf
  | branch (left : BST α) (key : Key) (val : α) (right : BST α)
  deriving Repr, DecidableEq

abbrev Tree := BST Val
-- ANCHOR_END: bst-type

namespace BST

-- ANCHOR: candidate-trees
def t1 : BST String := .leaf

def t2 : BST String :=
  .branch
    (.branch .leaf 1 "a" .leaf)
    2 "b"
    (.branch .leaf 3 "c" .leaf)

def t3 : BST String :=
  .branch
    (.branch (.branch .leaf 1 "a" .leaf) 2 "b" .leaf)
    5 "e"
    (.branch .leaf 7 "g" .leaf)

def t4 : BST String :=
  .branch
    (.branch .leaf 4 "d" .leaf)
    2 "b"
    (.branch .leaf 3 "c" .leaf)

def t5 : BST String :=
  .branch
    (.branch .leaf 1 "a" (.branch .leaf 5 "e" .leaf))
    3 "c"
    (.branch .leaf 6 "f" .leaf)
-- ANCHOR_END: candidate-trees

-- ANCHOR: keys
def keys (t : BST α) : List Key :=
  match t with
  | .leaf            => []
  | .branch l k _ r  => keys l ++ [k] ++ keys r
-- ANCHOR_END: keys

-- ANCHOR: candidate-invs
-- Candidate A: only checks immediate children
def invA (t : BST α) : Bool :=
  match t with
  | .leaf => true
  | .branch l k _ r =>
    invA l && invA r &&
    (match l with | .leaf => true | .branch _ kl _ _ => kl < k) &&
    (match r with | .leaf => true | .branch _ kr _ _ => kr > k)

-- Candidate B: checks root bounds, forgets to recurse on subtrees
def invB (t : BST α) : Bool :=
  match t with
  | .leaf => true
  | .branch l k _ r =>
    (keys l).all (· < k) && (keys r).all (· > k)

-- Candidate C: uses non-strict inequalities (≤ / ≥)
def invC (t : BST α) : Bool :=
  match t with
  | .leaf => true
  | .branch l k _ r =>
    invC l && invC r &&
    (keys l).all (· ≤ k) && (keys r).all (· ≥ k)

-- Candidate D: recursive + strict bounds on ALL keys in each subtree
def inv (t : BST α) : Bool :=
  match t with
  | .leaf => true
  | .branch l k _ r =>
    inv l && inv r &&
    (keys l).all (· < k) && (keys r).all (· > k)
-- ANCHOR_END: candidate-invs

-- Check how candidate invariants behave on our examples
#guard invA t5 == true    -- BUG: misses deep violation in t5!
#guard invB (.branch (.branch (.branch .leaf 9 "z" .leaf) 2 "b" .leaf) 10 "x" .leaf) == true  -- BUG: misses inner violation!
#guard invC (.branch (.branch .leaf 2 "a" .leaf) 2 "b" .leaf) == true  -- BUG: allows duplicate key 2!

-- ANCHOR: valid-trees-check
#guard inv t1 == true
#guard inv t2 == true
#guard inv t3 == true
#guard inv t4 == false
#guard inv t5 == false
-- ANCHOR_END: valid-trees-check

-- ANCHOR: empty
def empty : BST α := .leaf
-- ANCHOR_END: empty

/-! ## Part II: BST Operations — `insert` -/

-- ANCHOR: insert1
def insert1 (k : Key) (v : α) (_t : BST α) : BST α :=
  .branch .leaf k v .leaf
-- ANCHOR_END: insert1

-- ANCHOR: insert2
def insert2 (k : Key) (v : α) (t : BST α) : BST α :=
  match t with
  | .leaf => .branch .leaf k v .leaf
  | .branch l k' v' r =>
    if k < k' then .branch (insert2 k v l) k' v' r
    else .branch l k' v' (insert2 k v r)
-- ANCHOR_END: insert2

-- ANCHOR: insert3
def insert3 (k : Key) (v : α) (t : BST α) : BST α :=
  match t with
  | .leaf => .branch .leaf k v .leaf
  | .branch l k' v' r =>
    if k < k' then .branch (insert3 k v l) k' v' r
    else if k > k' then .branch l k' v' (insert3 k v r)
    else .branch l k' v' r
-- ANCHOR_END: insert3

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

/-! ## Generators (Part I, Item 9–10) -/

-- Bad generator: structural derivation produces unsorted, invalid trees
-- ANCHOR: bad-gen
inductive RawTree where
  | leaf
  | branch (left : RawTree) (key : Key) (val : Val) (right : RawTree)
  deriving Repr, Plausible.Arbitrary, Plausible.Shrinkable

def RawTree.toBST (t : RawTree) : Tree :=
  match t with
  | .leaf            => .leaf
  | .branch l k v r  => .branch l.toBST k v r.toBST

def propBadGenInv : Prop :=
  ∀ t : RawTree, inv t.toBST = true
-- ANCHOR_END: bad-gen

/--
error:
===================
Found a counter-example!
t := BST.RawTree.branch (BST.RawTree.leaf) 0 0 (BST.RawTree.branch (BST.RawTree.leaf) 0 0 (BST.RawTree.leaf))
issue: false does not hold
(10 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: bad-gen-check
#check_prop propBadGenInv {randomSeed := some 42}
-- ANCHOR_END: bad-gen-check

-- Good generator: build valid BSTs by inserting a random list of (key, val) pairs
-- ANCHOR: good-gen
def fromList (kvs : Assoc α) : BST α :=
  kvs.foldr (fun (k, v) acc => insert k v acc) empty

def rawShrink (t : Tree) : List Tree :=
  match t with
  | .leaf => []
  | .branch l k v r =>
    [l, r]
    ++ (Plausible.Shrinkable.shrink k).map (fun k' => .branch l k' v r)
    ++ (Plausible.Shrinkable.shrink v).map (fun v' => .branch l k v' r)
    ++ (rawShrink l).map (fun l' => .branch l' k v r)
    ++ (rawShrink r).map (fun r' => .branch l k v r')

instance : Plausible.Arbitrary Tree where
  arbitrary := do
    let kvs : Assoc Val ← Plausible.Arbitrary.arbitrary
    return fromList kvs

instance : Plausible.Shrinkable Tree where
  shrink t := (rawShrink t).filter inv

def propGenInv : Prop :=
  ∀ t : Tree, inv t = true

#check_prop propGenInv
-- ANCHOR_END: good-gen

-- Item 10: `empty` satisfies `inv`
-- ANCHOR: empty-inv
def propEmptyInv : Prop :=
  ∀ t : Tree, t = empty → inv t = true

#check_prop propEmptyInv
-- ANCHOR_END: empty-inv

-- Checking `inv` on `insert1`, `insert2`, `insert3`, and `insert`
-- ANCHOR: insert-inv-props
def propInsert1Inv : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree), inv (insert1 k v t) = true

def propInsert2Inv : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree), inv (insert2 k v t) = true

def propInsert3Inv : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree), inv (insert3 k v t) = true

def propInsertInv : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree), inv (insert k v t) = true
-- ANCHOR_END: insert-inv-props

-- ANCHOR: insert1-inv-check
#check_prop propInsert1Inv          -- passes!
-- ANCHOR_END: insert1-inv-check

/--
error:
===================
Found a counter-example!
k := -1
v := 0
t := BST.branch (BST.leaf) (-1) 0 (BST.leaf)
issue: false does not hold
(11 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: insert2-inv-check
#check_prop propInsert2Inv {randomSeed := some 42}
-- ANCHOR_END: insert2-inv-check

-- ANCHOR: insert3-inv-check
#check_prop propInsert3Inv          -- passes!
-- ANCHOR_END: insert3-inv-check

-- ANCHOR: insert-inv-check
#check_prop propInsertInv           -- passes!
-- ANCHOR_END: insert-inv-check

/-! ## Part III: BST Operations — `find` -/

-- ANCHOR: find1
def find1 (k : Key) (t : BST α) : Option α :=
  match t with
  | .leaf => none
  | .branch l k' v' r =>
    if k > k' then find1 k l
    else if k < k' then find1 k r
    else some v'
-- ANCHOR_END: find1

-- ANCHOR: find1-test
#guard find1 2 t2 == some "b"       -- works at the root...
#guard find1 1 t2 == none           -- BUG! misses key 1 in left subtree
-- ANCHOR_END: find1-test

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
#guard find 2 t2 == some "b"
#guard find 1 t2 == some "a"
#guard find 3 t2 == some "c"
#guard find 4 t2 == none
-- ANCHOR_END: find-tests

-- Spec to catch `find1` (and `insert2`, `insert3`):
-- ANCHOR: find-insert-same
def propFindInsertSame : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree), find k (insert k v t) = some v

#check_prop propFindInsertSame
-- ANCHOR_END: find-insert-same

-- `find1` fails `propFindInsertSame`!
def propFind1InsertSame : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree), find1 k (insert k v t) = some v

/--
error:
===================
Found a counter-example!
k := 0
v := 1
t := BST.branch (BST.leaf) (-1) 1 (BST.leaf)
issue: none = some 1 does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: find1-spec-check
#check_prop propFind1InsertSame {randomSeed := some 42}
-- ANCHOR_END: find1-spec-check

-- Do we have enough specs to catch ALL buggy `insert` variants?
-- `insert1` STILL passes `propFindInsertSame`!
-- ANCHOR: insert1-still-passes
def propInsert1Same : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree), find k (insert1 k v t) = some v

#check_prop propInsert1Same         -- STILL passes!
-- ANCHOR_END: insert1-still-passes

-- Full postcondition for `insert`: checks BOTH the inserted key AND all other keys!
-- ANCHOR: insert-post
def propInsertPost : Prop :=
  /-?-/
  ∀ (k : Key) (v : Val) (t : Tree) (k' : Key),
    find k' (insert k v t) = if k == k' then some v else find k' t
  /-?-/

#check_prop propInsertPost
-- ANCHOR_END: insert-post

-- Verify ALL buggy `insert` variants fail `propInsertPost` (with small keys so collisions happen!)
def propInsert1Post : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree) (k' : Key),
    find k' (insert1 k v t) = if k == k' then some v else find k' t

def propInsert2Post : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree) (k' : Key),
    find k' (insert2 k v t) = if k == k' then some v else find k' t

def propInsert3Post : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree) (k' : Key),
    find k' (insert3 k v t) = if k == k' then some v else find k' t

/--
error:
===================
Found a counter-example!
k := 0
v := 1
t := BST.branch
  (BST.branch (BST.leaf) (-10) 0 (BST.branch (BST.branch (BST.leaf) (-9) 3 (BST.leaf)) (-5) (-1) (BST.leaf)))
  (-1)
  (-4)
  (BST.branch (BST.leaf) 4 7 (BST.leaf))
k' := -5
issue: none = some (-1) does not hold
(1 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: insert1-post-check
#check_prop propInsert1Post {randomSeed := some 42}
-- ANCHOR_END: insert1-post-check

/--
error:
===================
Found a counter-example!
k := 1
v := -1
t := BST.branch (BST.leaf) 1 1 (BST.leaf)
k' := 1
issue: some 1 = some (-1) does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: insert2-post-check
#check_prop propInsert2Post {randomSeed := some 42, maxSize := 4}
-- ANCHOR_END: insert2-post-check

/--
error:
===================
Found a counter-example!
k := 1
v := -1
t := BST.branch (BST.leaf) 1 1 (BST.leaf)
k' := 1
issue: some 1 = some (-1) does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: insert3-post-check
#check_prop propInsert3Post {randomSeed := some 42, maxSize := 4}
-- ANCHOR_END: insert3-post-check

/-! ## Part IV: BST Operations — `union` -/

-- ANCHOR: union
def union (t1 t2 : BST α) : BST α :=
  /-?-/
  match t1, t2 with
  | .leaf, _           => t2
  | _, .leaf           => t1
  | .branch l k v r, _ => insert k v (union l (union r t2))
  /-?-/
-- ANCHOR_END: union

-- ANCHOR: union1
def union1 (t1 t2 : BST α) : BST α :=
  match t1, t2 with
  | .leaf, _              => t2
  | _, .leaf              => t1
  | .branch l1 k1 v1 r1, _ =>
    .branch l1 k1 v1 (union1 r1 t2)
-- ANCHOR_END: union1

-- ANCHOR: union2
def union2 (t1 t2 : BST α) : BST α :=
  match t1, t2 with
  | .leaf, _ => t2
  | _, .leaf => t1
  | .branch l1 k1 v1 r1, .branch l2 k2 v2 r2 =>
    if k1 < k2 then
      .branch (union2 (.branch l1 k1 v1 r1) l2) k2 v2 r2
    else if k1 > k2 then
      .branch l2 k2 v2 (union2 (.branch l1 k1 v1 r1) r2)
    else
      .branch (union2 l1 l2) k1 v1 (union2 r1 r2)
-- ANCHOR_END: union2

-- ANCHOR: union3
def union3 (t1 t2 : BST α) : BST α :=
  match t1, t2 with
  | .leaf, _ => t2
  | _, .leaf => t1
  | .branch l1 k1 v1 r1, .branch l2 k2 v2 r2 =>
    if k1 < k2 then
      insert k1 v1 (union l1 (union r1 (.branch l2 k2 v2 r2)))
    else
      insert k2 v2 (union l2 (union r2 (.branch l1 k1 v1 r1)))
-- ANCHOR_END: union3

-- Concrete tests for `union` and its buggy variants
-- ANCHOR: union-tests
def u1 : BST String := insert 3 "three" (insert 1 "one" empty)
def u2 : BST String := insert 2 "two" (insert 4 "four" empty)
def u3 : BST String := insert 4 "four" (insert 1 "ONE" empty)

#guard inv (union1 u1 u2) == false              -- BUG in union1: 2 placed right of 3!
#guard inv (union2 u1 u2) == false              -- BUG in union2: 3 placed left of 2!
#guard find 1 (union3 u1 u3) == some "ONE"      -- BUG in union3: right won instead of left!

#guard inv (union u1 u2) == true
#guard find 1 (union u1 u2) == some "one"
#guard find 2 (union u1 u2) == some "two"
#guard find 1 (union u1 u3) == some "one"       -- left-biased!
#guard find 4 (union u1 u3) == some "four"
-- ANCHOR_END: union-tests

-- Validity checks on `union1`, `union2`, `union3`, `union`
-- ANCHOR: union-inv-props
def propUnion1Inv : Prop :=
  ∀ (t1 t2 : Tree), inv (union1 t1 t2) = true

def propUnion2Inv : Prop :=
  ∀ (t1 t2 : Tree), inv (union2 t1 t2) = true

def propUnion3Inv : Prop :=
  ∀ (t1 t2 : Tree), inv (union3 t1 t2) = true

def propUnionInv : Prop :=
  ∀ (t1 t2 : Tree), inv (union t1 t2) = true
-- ANCHOR_END: union-inv-props

/--
error:
===================
Found a counter-example!
t1 := BST.branch (BST.leaf) 0 1 (BST.leaf)
t2 := BST.branch (BST.leaf) (-1) 1 (BST.leaf)
issue: false does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: union1-inv-check
#check_prop propUnion1Inv {randomSeed := some 42}
-- ANCHOR_END: union1-inv-check

/--
error:
===================
Found a counter-example!
t1 := BST.branch (BST.leaf) 0 0 (BST.branch (BST.leaf) 1 0 (BST.leaf))
t2 := BST.branch (BST.leaf) 1 0 (BST.leaf)
issue: false does not hold
(9 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: union2-inv-check
#check_prop propUnion2Inv {randomSeed := some 42}
-- ANCHOR_END: union2-inv-check

-- ANCHOR: union3-inv-check
#check_prop propUnion3Inv           -- passes! (still a valid BST!)
-- ANCHOR_END: union3-inv-check

-- ANCHOR: union-inv-check
#check_prop propUnionInv            -- passes!
-- ANCHOR_END: union-inv-check

-- Postcondition for `union`: left-biased lookup
-- ANCHOR: union-post
def propUnionPost : Prop :=
  /-?-/
  ∀ (t1 t2 : Tree) (k : Key),
    find k (union t1 t2) = (find k t1 <|> find k t2)
  /-?-/

#check_prop propUnionPost
-- ANCHOR_END: union-post

def propUnion1Post : Prop :=
  ∀ (t1 t2 : Tree) (k : Key), find k (union1 t1 t2) = (find k t1 <|> find k t2)

def propUnion2Post : Prop :=
  ∀ (t1 t2 : Tree) (k : Key), find k (union2 t1 t2) = (find k t1 <|> find k t2)

def propUnion3Post : Prop :=
  ∀ (t1 t2 : Tree) (k : Key), find k (union3 t1 t2) = (find k t1 <|> find k t2)

/--
error:
===================
Found a counter-example!
t1 := BST.branch (BST.leaf) 2 (-1) (BST.leaf)
t2 := BST.branch (BST.leaf) (-2) (-1) (BST.leaf)
k := -2
issue: none = some (-1) does not hold
(4 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: union1-post-check
#check_prop propUnion1Post {randomSeed := some 42, maxSize := 4}
-- ANCHOR_END: union1-post-check

/--
error:
===================
Found a counter-example!
t1 := BST.branch (BST.branch (BST.leaf) (-2) (-2) (BST.leaf)) 1 3 (BST.branch (BST.leaf) 2 0 (BST.leaf))
t2 := BST.branch (BST.leaf) 2 (-2) (BST.leaf)
k := 2
issue: some (-2) = some 0 does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: union2-post-check
#check_prop propUnion2Post {randomSeed := some 42, maxSize := 4}
-- ANCHOR_END: union2-post-check

/--
error:
===================
Found a counter-example!
t1 := BST.branch (BST.leaf) 0 1 (BST.leaf)
t2 := BST.branch (BST.leaf) 0 0 (BST.leaf)
k := 0
issue: some 0 = some 1 does not hold
(1 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: union3-post-check
#check_prop propUnion3Post {randomSeed := some 42, maxSize := 3, numInst := 300}
-- ANCHOR_END: union3-post-check

/-! ## Part V: Model-Based Specification -/

-- ANCHOR: abs
def abs (t : BST α) : Assoc α :=
  match t with
  | .leaf           => []
  | .branch l k v r => abs l ++ [(k, v)] ++ abs r
-- ANCHOR_END: abs

#guard abs t2 == [(1, "a"), (2, "b"), (3, "c")]

-- Naive MBT specs using plain `=`
-- ANCHOR: mbt-naive-props
def propFindModel : Prop :=
  ∀ (k : Key) (t : Tree), BST.find k t = Assoc.find k (abs t)

def propInsertModelEq : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree),
    abs (BST.insert k v t) = Assoc.insert k v (abs t)

def propUnionModelEq : Prop :=
  ∀ (t1 t2 : Tree),
    abs (BST.union t1 t2) = Assoc.union (abs t1) (abs t2)
-- ANCHOR_END: mbt-naive-props

#check_prop propFindModel

/--
error:
===================
Found a counter-example!
k := 0
v := 1
t := BST.branch (BST.leaf) (-1) 1 (BST.leaf)
issue: [(-1, 1), (0, 1)] = [(0, 1), (-1, 1)] does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: mbt-insert-eq-check
#check_prop propInsertModelEq {randomSeed := some 42}
-- ANCHOR_END: mbt-insert-eq-check

/--
error:
===================
Found a counter-example!
t1 := BST.branch (BST.leaf) 0 1 (BST.leaf)
t2 := BST.branch (BST.leaf) (-1) 1 (BST.leaf)
issue: [(-1, 1), (0, 1)] = [(0, 1), (-1, 1)] does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: mbt-union-eq-check
#check_prop propUnionModelEq {randomSeed := some 42}
-- ANCHOR_END: mbt-union-eq-check

-- Symmetric equivalence `=~=` on association lists:
-- normalize each list (sort by key, first match wins), then compare!
-- ANCHOR: equiv
def deleteKey (k : Key) (kvs : Assoc α) : Assoc α :=
  kvs.filter (fun (k', _) => k' != k)

def sortedInsert (k : Key) (v : α) (kvs : Assoc α) : Assoc α :=
  match kvs with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k < k' then (k, v) :: (k', v') :: rest
    else (k', v') :: sortedInsert k v rest

def norm (kvs : Assoc α) : Assoc α :=
  kvs.foldr (fun (k, v) acc => sortedInsert k v (deleteKey k acc)) []

abbrev equiv (kvs1 kvs2 : Assoc α) : Prop :=
  norm kvs1 = norm kvs2

infix:50 " =~= " => equiv
-- ANCHOR_END: equiv

-- ANCHOR: equiv-tests
#guard norm [(2, "b"), (1, "a")] == norm [(1, "a"), (2, "b")]
#guard norm [(1, "new"), (1, "old")] == norm [(1, "new")]
-- ANCHOR_END: equiv-tests

-- Revisited MBT specs using `=~=`
-- ANCHOR: mbt-props
def propFindMBT : Prop :=
  ∀ (k : Key) (t : Tree),
    BST.find k t = Assoc.find k (abs t)

def propInsertMBT : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree),
    abs (BST.insert k v t) =~= Assoc.insert k v (abs t)

def propUnionMBT : Prop :=
  ∀ (t1 t2 : Tree),
    abs (BST.union t1 t2) =~= Assoc.union (abs t1) (abs t2)

#check_prop propFindMBT
#check_prop propInsertMBT
#check_prop propUnionMBT
-- ANCHOR_END: mbt-props

-- Verify MBT (+ inv) catches ALL buggy variants!
def propInsert1MBT : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree),
    abs (insert1 k v t) =~= Assoc.insert k v (abs t)

def propInsert2MBT : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree),
    abs (insert2 k v t) =~= Assoc.insert k v (abs t)

def propInsert3MBT : Prop :=
  ∀ (k : Key) (v : Val) (t : Tree),
    abs (insert3 k v t) =~= Assoc.insert k v (abs t)

def propFind1MBT : Prop :=
  ∀ (k : Key) (t : Tree),
    find1 k t = Assoc.find k (abs t)

def propUnion1MBT : Prop :=
  ∀ (t1 t2 : Tree),
    inv (union1 t1 t2) = true ∧ abs (union1 t1 t2) =~= Assoc.union (abs t1) (abs t2)

def propUnion2MBT : Prop :=
  ∀ (t1 t2 : Tree),
    abs (union2 t1 t2) =~= Assoc.union (abs t1) (abs t2)

def propUnion3MBT : Prop :=
  ∀ (t1 t2 : Tree),
    abs (union3 t1 t2) =~= Assoc.union (abs t1) (abs t2)

/--
error:
===================
Found a counter-example!
k := 0
v := 1
t := BST.branch (BST.leaf) (-1) 1 (BST.leaf)
issue: [(0, 1)] = [(-1, 1), (0, 1)] does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: bug-mbt-insert1
#check_prop propInsert1MBT {randomSeed := some 42}
-- ANCHOR_END: bug-mbt-insert1

/--
error:
===================
Found a counter-example!
k := 1
v := 0
t := BST.branch (BST.leaf) 1 (-1) (BST.leaf)
issue: [(1, -1)] = [(1, 0)] does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: bug-mbt-insert2
#check_prop propInsert2MBT {randomSeed := some 42, maxSize := 4}
-- ANCHOR_END: bug-mbt-insert2

/--
error:
===================
Found a counter-example!
k := 1
v := 0
t := BST.branch (BST.leaf) 1 (-1) (BST.leaf)
issue: [(1, -1)] = [(1, 0)] does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: bug-mbt-insert3
#check_prop propInsert3MBT {randomSeed := some 42, maxSize := 4}
-- ANCHOR_END: bug-mbt-insert3

/--
error:
===================
Found a counter-example!
k := 1
t := BST.branch (BST.branch (BST.leaf) 1 0 (BST.leaf)) 2 (-1) (BST.leaf)
issue: none = some 0 does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: bug-mbt-find1
#check_prop propFind1MBT {randomSeed := some 42, maxSize := 4}
-- ANCHOR_END: bug-mbt-find1

/--
error:
===================
Found a counter-example!
t1 := BST.branch (BST.leaf) 0 1 (BST.leaf)
t2 := BST.branch (BST.leaf) (-1) 1 (BST.leaf)
issue: false does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: bug-mbt-union1
#check_prop propUnion1MBT {randomSeed := some 42}
-- ANCHOR_END: bug-mbt-union1

/--
error:
===================
Found a counter-example!
t1 := BST.branch (BST.branch (BST.leaf) (-3) 0 (BST.leaf)) 2 (-2) (BST.leaf)
t2 := BST.branch (BST.leaf) (-3) 2 (BST.branch (BST.leaf) 1 1 (BST.leaf))
issue: [(-3, 2), (1, 1), (2, -2)] = [(-3, 0), (1, 1), (2, -2)] does not hold
(0 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: bug-mbt-union2
#check_prop propUnion2MBT {randomSeed := some 42, maxSize := 4}
-- ANCHOR_END: bug-mbt-union2

/--
error:
===================
Found a counter-example!
t1 := BST.branch (BST.leaf) 0 1 (BST.leaf)
t2 := BST.branch (BST.leaf) 0 0 (BST.leaf)
issue: [(0, 0)] = [(0, 1)] does not hold
(4 shrinks)
-------------------
-/
#guard_msgs in
-- ANCHOR: bug-mbt-union3
#check_prop propUnion3MBT {randomSeed := some 42, maxSize := 4}
-- ANCHOR_END: bug-mbt-union3

end BST
