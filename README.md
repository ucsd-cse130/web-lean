# web-lean

Course materials for lean version of CSE 130 (starting Wi27)

## Lecture Outline

- [ ] PA-A-basics

  - [+] `01-basics` (recipe on small examples on basic types)
  - [+] `02-recursion` recursion on natural numbers
  - [+] `03-datatypes` and recursion

- [ ] PA-B-HOF

  - [ ] `04-hof` higher-order functions
  - [ ] `05-bst` case-study: BSTs (data structure properties)

- [ ] PA-C-nano

  - [ ] `06-eval` environments & scope & closures & interpreter

- [ ] PA-D-repl

  - [ ] `07-classes` type classes
  - [ ] `08-monads` functor & monad
  - [ ] `09-parsing` monadic parsing
  - [ ] `10-proofs` equational reasoning & induction

## Assignments

- [] A. basics [01, 02]
  lists
  doc
  tree-display

- [] B. sierpinski etc [03, 04, 05]
  fold on directory/doc
  bignum?
  bst extensions

- [] C. nano (using lean-parser) [06]
  opts?
  scope check?

- [] D. parser (using monadic combinators) [07]
  repl
  iterator/passwd
  proofs?

## Neon's BST Notes

Here is a 2-day spiral progression that builds the BST one piece at a time so each new operation motivates the next specification style (and connects the opening motivation directly to the
finale):
──────
Day 1: The Datatype, Invariants, Lookup & Insert (Validity + Postconditions)

1. The Problem: Finite Maps (Dictionaries)
   • Goal: map Key → Val with nil, find, insert, delete, union.
   • Naive representation: a sorted association list List (Key × α) — dead simple, O(n) lookup. (Foreshadowing: we'll bring this back on Day 2 as our model!)
   • Fast representation: Binary Search Tree (inductive BST (α : Type) with leaf and branch left key val right).
   • Draw t123 and state the BST ordering invariant.
   • QUIZ (the classic BST trap): Show a tree where every child locally satisfies left.key < k < right.key, except a grandchild violates the root's bound — is it a valid BST? (Motivates
   checking all keys in each subtree, not just immediate children.)
2. Traversing & Checking the Invariant → Style 1: Validity Properties
   • Implement toList (in-order traversal) and keys (using map).
   • Implement valid (obviously correct O(n²) check — Hughes's rule: prefer obvious over clever in tests).
3. Implementing find → The Oracle Problem
   • Recipe: #guard tests → type Key → BST α → Option α → code (match t with ...).
   • Try to write Step 4 (Prop) for find: ∀ k t, find k t = ???.
   • Hit the wall (Oracle Problem): predicting find k t means re-implementing find! ("Avoid replicating your code in your tests.")
   • Brief detour on reverse (or directly on BST) to introduce shrinking counter-examples.
   • Takeaway: to specify find, we need insert so we can construct trees whose contents we know.
4. Implementing insert → Generators, Shrinkers & Validity
   • Recipe: #guard tests (new key + overwriting an existing key) → type → code.
   • Write propInsertValid: ∀ k v t, valid (insert k v t) = true.
   • Problem: How does Plausible generate random valid trees t?
   • Structural Arbitrary creates unsorted junk → build Arbitrary Tree via fromList (foldr insert nil).
   • "Test your tests!": propArbitraryValid + live failing propRawShrinkValid showing naive shrinking breaks the BST invariant → fix Shrinkable by filtering with valid.
   • QUIZ: Is valid enough? (No — insert \_ \_ \_ := nil passes!)
5. Specifying insert and find Together → Style 2: Postconditions
   • Relate return values to arguments of a single call:
   • propInsertPost: find k' (insert k v t) = if k == k' then some v else find k' t.
   • Specialize k' = k → propInsertPostSameKey / propFindPostPresent (and hint at why random k and k' rarely collide).
   • Live Bug #1 (no-update bug): Plant Bug #3 (insert keeps the old value on duplicate key) — propInsertValid passes, propInsertPost catches it.

──────
Day 2: delete, union, Completeness, Models & Proofs (Metamorphic + Inductive + Model-Based)

6. Relating Two inserts → Style 3: Metamorphic Properties & Equivalence
   • Can we specify insert without find? Relate two calls: inserting (k, v) and (k', v') in either order.
   • Live failure #1 (tree shapes): = fails because inserting 0 then 1 vs. 1 then 0 builds different shapes with the same entries → introduce equivalence t1 ≃ t2 (toList t1 = toList t2).
   • Live failure #2 (same key): under ≃, Plausible (with small keys!) catches k = k', v ≠ v' → "last insert wins!"
   • QUIZ (Weak vs. Strong): Why is k ≠ k' → ... dangerous? (Skips the tricky duplicate-key case — Bug #3 escapes!)
7. Implementing delete (the tricky BST operation!)
   • Walk through the 3 cases (k < k', k > k', k = k'), and draw why replacing a 2-child node with deleteMin r preserves the BST invariant.
   • Specify delete with all 3 styles so far:
   • Validity: propDeleteValid (catches broken subtree reattachment).
   • Postcondition: propDeletePost + propFindPostAbsent + propInsertDeleteComplete (closes the loop on find!).
   • Metamorphic: insert/delete and delete/delete commutation laws.
   • (Optional live bug: Bug #4 — forgetting to rebuild the parent branch above the deleted node, or Bug #5 — reversed comparison.)
8. Implementing union → Style 4: Inductive Properties
   • Design decision: left-biased merge (t1 wins on ties).
   • Discuss classic buggy attempts (Hughes Bugs #6–#8: assuming t1 < t2, comparing only roots, wrong tie-breaking), then write the clean recursive union.
   • Validity & Postcondition: propUnionValid, propUnionPost (find k t1 <|> find k t2).
   • Inductive specification: base case union nil t = t + inductive step union (insert k v t1) t2 ≃ insert k v (union t1 t2).
   • Hidden assumption: Can every reachable tree shape (including results of delete and union) be built using only nil and insert?
   • Define pre-order insertions and test structural equality = (propInsertComplete, propInsertCompleteDelete, propInsertCompleteUnion).
   • Payoff: shows why we need both ≃ (for map behavior) and = (for generator/shape completeness).

9. Full Circle → Style 5: Model-Based Properties
   • Remember the "too slow, dead simple" sorted list List (Key × α) from Slide 1?
   • Hoare's 1972 commuting diagram: toList maps concrete BST → abstract sorted list; every BST op must match its tiny list counterpart (deleteKey, modelInsert, modelUnion, modelFind).
   • Live pitfall: forgetting deleteKey in modelInsert — Plausible catches bugs in the model too!
   • Just one property per operation specifies the entire API.
10. Synthesis: Bug Hunting, Test Distribution & Step 5 Proofs
    • Hughes's scoreboard (§5): 8 planted bugs — Validity (3/8), Postconditions (8/8, mean 77 tests), Metamorphic (8/8, mean 56 tests), Model-Based (8/8, mean 5.8 tests — 10× faster
    because it checks every key at once!).
    • Test distribution (§4.6): why small keys (maxSize) matter for collisions (tying back to propInsertInsertComm and propInsertPostSameKey).
    • Step 5 (Lean Proofs): prove FindInsertSame and InsertValid — Plausible gives fast feedback while developing, Lean gives certainty for all trees.
    • Recap: BST design + the 5 specification patterns + the 5-step Recipe.

## BST Lecture Outline

### Part 0: Key-Value Lists

0. Lookup tables using Key-Value "association" lists

- each key maps to value
- first match wins returning `some value`
- returns `none` otherwise

1. Show the implementation of

- `empty`
- `insert`
- `find`
- `union`

Plus unit tests for each operation

### Part I: BST Datatype

1. Motivation for Binary Search Trees (fast lookup)

2. Picture of BST illustrating how ordering helps seach

3. Show the Lean Datatype

4. Show some candidate trees

5. QUIZ: which of these are valid BST?

- 5 examples, 3 valid and 2 invalid (named as code `t1`, `t2`, `t3`, `t4`, `t5`)

6. QUIZ: which of these are the correct invariant

- show multiple candidate invariants (some correct, some incorrect, missing cases, wrong cases)

7. Snippet showing valid trees satisfy valid spec

8. Show spec and english side-by-side

- using colors to highlight corresponding parts of the spec and the English description

9. Generator

- Bad generator: produces trees that do not satisfy the BST invariant
- Good generator: produces only trees that satisfy the BST invariant
- QUIZ: which generator is better and why?
- Run plausible to check that correct generator only produces valid BSTs

10. Implement `empty` and use `prop_check` to show it satisfies `inv`

### Part II: BST Operations: insert

11. QUIZ: Show buggy variant: `insertDiscard` but call it `insert1`

    - is it ok? will it pass `inv`?
    - THINK: what is a spec to catch it?

12. QUIZ: Show buggy variant: `insertDuplicate` but call it `insert2`

    - is it ok? will it pass `inv`?
    - THINK: what is a spec to catch it?

13. QUIZ: Show buggy variant: `insertNoUpdate` but call it `insert3`

    - is it ok? will it pass `inv`?
    - THINK: what is a spec to catch it?

14. EXERCISE: correct variant call it `insert` but with `???` (to be filled in class)
    - is it ok? will it pass `inv`?

### Part III: BST Operations: find

15. QUIZ: Show buggy variant: `findReversed` but call it `find1`

    - is it ok?
    - THINK: what test shows bug?
    - THINK: what is a spec to catch it?

16. EXERCISE: correct variant call it `find` but with `???` (to be filled in class)

    - is it ok?
    - THINK: does it pass test above?
    - THINK: does it pass spec above?

17. Do we have enough specs to catch ALL buggy insert variants?
    - EXERCISE: add other `post` specs; check the buggy variants fail.

### Part IV: BST Operations: union

15. QUIZ: Show buggy variant: `unionAssumeOrdered` but call it `union1`

    - is it ok?
    - THINK: what test shows bug?
    - THINK: what is a spec to catch it?

16. QUIZ: Show buggy variant: `unionCompareRoots` but call it `union2`

    - is it ok?
    - THINK: what test shows bug?
    - THINK: what is a spec to catch it?

17. QUIZ: Show buggy variant: `unionWrongPriority` but call it `union3`

    - is it ok?
    - THINK: what test shows bug?
    - THINK: what is a spec to catch it?

18. EXERCISE: correct variant call it `union` but with `???` (to be filled in class)

    - is it ok?
    - THINK: does it pass test above?
    - THINK: does it pass spec above?

19. Do we have enough specs to catch ALL buggy insert variants?
    - EXERCISE: add other `post` specs; check the buggy variants fail.

### Part V: Model-Based Specification

20. Ideal: Test against "golden" "reference" "model" implementation

- slow but obviously correct
- show Hoare's commuting diagram

21. Show `abs: BST -> List` function mapping to "slow-but-correct" reference implementation

22. Show MBT specs:

- `forall k,t. (find k t) == find k (abs t)`
- `forall k,v,t. abs (insert k v t) == insert k v (abs t)`
- `forall t1,t2. abs (union t1 t2) == union (abs t1) (abs t2)`

Stuff will fail! Why?!

23. Motivate equivalence relation `=~=`

24. Revisit specs

- `forall k,t. (find k t) =~= find k (abs t)`
- `forall k,v,t. abs (insert k v t) =~= insert k v (abs t)`
- `forall t1,t2. abs (union t1 t2) =~= union (abs t1) (abs t2)`

Show it catches all buggy variants!

25. Recap: Three classes of specs

- `inv`
- `post`
- `mbt`

| Bug # | Name in BuggyVariants | Description                                                  | Violated Categories |
| :---- | :-------------------- | :----------------------------------------------------------- | :------------------ |
| #1    | insertDiscard         | insert discards existing tree, returning singleton node      | POST, MBT           |
| #2    | insertDuplicate       | insert inserts a duplicate entry on existing key             | INV, POST, MBT      |
| #3    | insertNoUpdate        | insert keeps old value on existing key                       | POST, MBT           |
| #4    | deleteDropAbove       | delete drops ancestors above deleted key                     | POST, MBT           |
| #5    | deleteReversed        | delete reverses </> comparisons (root-only)                  | POST, MBT           |
| #6    | unionAssumeOrdered    | union assumes all keys in t1 < all keys in t2                | INV, POST, MBT      |
| #7    | unionCompareRoots     | union assumes k1 < k2 implies all keys of t1 < k2            | INV, POST, MBT      |
| #8    | unionWrongPriority    | union does not always give left tree priority on shared keys | POST, MBT           |
