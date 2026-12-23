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
