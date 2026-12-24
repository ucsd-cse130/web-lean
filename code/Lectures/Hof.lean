import Lectures.Check   -- `#check_prop`: random testing with Plausible
import LiquidLean

/-
  Lecture: Higher-Order Functions (Week 3)

  Snippets shown on the slides are delimited by

      -- ANCHOR: name
      ...
      -- ANCHOR_END: name

  and included in `content/lectures/04-hof.typ` via `#snippet("Hof", "name")`.
  Code answers are written as `/-?-/answer/-?-/`: Lean checks the real answer,
  and the slide shows `???` in its place.
-/

namespace Hof

/-! ## Motivation: filter (`evens` and `fourChars`) -/

-- ANCHOR: evens
def evens (xs : List Int) : List Int :=
  /-?-/
  match xs with
  | []      => []
  | x :: xs => if x % 2 == 0 then x :: evens xs else evens xs
  /-?-/
-- ANCHOR_END: evens

-- ANCHOR: evens-tests
#guard evens [] == []
#guard evens [1, 2, 3, 4] == [2, 4]
#guard evens [1, 3, 5] == []
-- ANCHOR_END: evens-tests

rspec evens.all : (xs: List Int) -> List {v:Int // v % 2 = 0}

rspec evens.len : (xs: List Int) -> {v: List Int // v.length ≤ xs.length}

/--
info: Hof.evens.all : ∀ (xs : List Int), List.All (fun v => v % 2 = 0) (evens xs)
(1 VCs)
---
info: Hof.evens.len : ∀ (xs : List Int), (evens xs).length ≤ xs.length
(3 VCs)
-/
#guard_msgs in
rcheck evens

-- ANCHOR: evens-prop
def propEvensAll : Prop :=
  ∀ xs : List Int, (evens xs).all (fun x => x % 2 == 0) = true

def propEvensLength : Prop :=
  ∀ xs : List Int, (evens xs).length ≤ xs.length
-- ANCHOR_END: evens-prop

-- ANCHOR: evens-check
#check_prop propEvensAll
#check_prop propEvensLength
-- ANCHOR_END: evens-check

-- ANCHOR: fourChars
def fourChars (xs : List String) : List String :=
  /-?-/
  match xs with
  | []      => []
  | x :: xs => if x.length == 4 then x :: fourChars xs else fourChars xs
  /-?-/
-- ANCHOR_END: fourChars

-- ANCHOR: fourChars-tests
#guard fourChars [] == []
#guard fourChars ["i","must","do","work"] == ["must","work"]
-- ANCHOR_END: fourChars-tests

-- ANCHOR: fourChars-prop
def propFourCharsAll : Prop :=
  ∀ xs : List String, (fourChars xs).all (fun s => s.length == 4) = true
-- ANCHOR_END: fourChars-prop

-- ANCHOR: fourChars-check
#check_prop propFourCharsAll
-- ANCHOR_END: fourChars-check

/-! ## The `filter` pattern -/

-- ANCHOR: filter
def filter {α: Type} (f : α → Bool) (xs: List α) : List α :=
  match xs with
  | []      => /-?-/[]/-?-/
  | x :: xs => /-?-/if f x then x :: filter f xs else filter f xs/-?-/
-- ANCHOR_END: filter

rspec filter.len : {α: Type} -> (α -> Bool) -> (xs: List α) -> {v: List α // v.length <= xs.length }

/--
info: Hof.filter.len : ∀ (α : Type) (a : α → Bool) (xs : List α), (filter a xs).length ≤ xs.length
(3 VCs)
-/
#guard_msgs in
rcheck filter


rspec filter.res : {α: Type} -> (f: α -> Bool) -> (xs: List α) -> List {v:α // f v}

/--
info: Hof.filter.res : ∀ (α : Type) (f : α → Bool) (xs : List α), List.All (fun v => f v = true) (filter f xs)
(0 VCs)
-/
#guard_msgs in
rcheck filter

-- ANCHOR: filter-refactor
def isEven (x : Int) : Bool := x % 2 == 0

def evens' (xs : List Int) : List Int :=
  filter isEven xs

def isFour (x : String) : Bool := x.length == 4

def fourChars' (xs : List String) : List String :=
  filter isFour xs
-- ANCHOR_END: filter-refactor

-- ANCHOR:filter-rspec
rspec evens'.res : List Int -> List {v: Int // v % 2 == 0}
/--
info: Hof.evens'.res : ∀ (a : List Int), List.All (fun v => (v % 2 == 0) = true) (evens' a)
(1 VCs)
-/
#guard_msgs in
rcheck evens'



-- ANCHOR_END: filter-rspec

-- ANCHOR: filter-tests
#guard filter isEven [1, 2, 3, 4] == [2, 4]
#guard filter isFour ["i", "must", "do", "work"] == ["must", "work"]
-- ANCHOR_END: filter-tests


#guard evens' [1, 2, 3, 4] == [2, 4]
#guard fourChars' ["i", "must", "do", "work"] == ["must", "work"]

-- ANCHOR: filter-props
def propEvensAgree : Prop :=
  ∀ xs : List Int, evens' xs = evens xs

-- ANCHOR_END: filter-props

-- ANCHOR: filter-check
#check_prop propEvensAgree
-- ANCHOR_END: filter-check

-- ANCHOR: filter-proof
theorem FilterIdem (p : α → Bool) (xs : List α) :
  filter p (filter p xs) = filter p xs
  :=
  by induction xs <;> grind [filter]

theorem FilterLength (p : α → Bool) (xs : List α) :
  (filter p xs).length ≤ xs.length
  :=
  by induction xs <;> grind [filter]
-- ANCHOR_END: filter-proof

/-! ## Motivation: map (`shout` and `squares`) -/

-- ANCHOR: shout
def shout (xs : List Char) : List Char :=
  /-?-/
  match xs with
  | []      => []
  | x :: xs => x.toUpper :: shout xs
  /-?-/
-- ANCHOR_END: shout

-- ANCHOR: shout-tests
#guard shout [] == []
#guard shout ['h', 'e', 'l', 'l', 'o'] == ['H', 'E', 'L', 'L', 'O']
-- ANCHOR_END: shout-tests

rspec shout.len : (xs: List Char) -> {v : List Char // v.length = xs.length}
/--
info: Hof.shout.len : ∀ (xs : List Char), (shout xs).length = xs.length
(2 VCs)
-/
#guard_msgs in
rcheck shout

-- ANCHOR: shout-prop
def propShoutLength : Prop :=
  ∀ xs : List Char, (shout xs).length = xs.length
-- ANCHOR_END: shout-prop

-- ANCHOR: shout-check
#check_prop propShoutLength
-- ANCHOR_END: shout-check

-- ANCHOR: squares
def squares (xs : List Int) : List Int :=
  /-?-/
  match xs with
  | []      => []
  | x :: xs => (x * x) :: squares xs
  /-?-/
-- ANCHOR_END: squares

-- ANCHOR: squares-tests
#guard squares [] == []
#guard squares [1, 2, 3, 4] == [1, 4, 9, 16]
-- ANCHOR_END: squares-tests

-- ANCHOR: squares-prop
def propSquaresLength : Prop :=
  ∀ xs : List Int, (squares xs).length = xs.length

def propSquaresNonneg : Prop :=
  ∀ xs : List Int, (squares xs).all (fun x => x ≥ 0) = true
-- ANCHOR_END: squares-prop

-- ANCHOR: squares-check
#check_prop propSquaresLength
#check_prop propSquaresNonneg
-- ANCHOR_END: squares-check

/-! ## The `map` pattern -/

-- ANCHOR: map
def map {α β: Type} (f : α → β) (xs : List α) : List β :=
  match xs with
  | []      => /-?-/[]/-?-/
  | x :: xs => /-?-/f x :: map f xs/-?-/
-- ANCHOR_END: map

-- ANCHOR: map-tests
#guard map Char.toUpper ['h', 'e', 'l', 'l', 'o'] == ['H', 'E', 'L', 'L', 'O']
#guard map (fun x => x * x) [1, 2, 3, 4] == [1, 4, 9, 16]
-- ANCHOR_END: map-tests

-- ANCHOR: map-refactor
def shout' (xs : List Char) : List Char :=
  /-?-/map Char.toUpper xs/-?-/

def squares' (xs : List Int) : List Int :=
  /-?-/map (fun x => x * x) xs/-?-/
-- ANCHOR_END: map-refactor

#guard shout' ['h', 'e', 'l', 'l', 'o'] == ['H', 'E', 'L', 'L', 'O']
#guard squares' [1, 2, 3, 4] == [1, 4, 9, 16]

-- ANCHOR: map-props
rspec map.length : {α β : Type} -> (α -> β) -> (xs: List α) -> {v : List β // v.length = xs.length}

/--
info: Hof.map.length : ∀ (α β : Type) (a : α → β) (xs : List α), (map a xs).length = xs.length
(2 VCs)
-/
#guard_msgs in
rcheck map

def propMapFusion : Prop :=
  ∀ xs : List Int,
    map (fun x => x + 1) (map (fun x => x * 2) xs)
      = map (fun x => x * 2 + 1) xs
-- ANCHOR_END: map-props

-- ANCHOR: map-check
#check_prop propMapFusion
-- ANCHOR_END: map-check

-- ANCHOR: map-proof
theorem MapFusion (f : β → γ) (g : α → β) (xs : List α) :
    map f (map g xs) = map (f ∘ g) xs := by
  induction xs <;> grind [map]
-- ANCHOR_END: map-proof

set_option pp.mvars false in
/--
error: Type mismatch
  (x, y)
has type
  ?_ × ?_
but is expected to have type
  Nat
-/
#guard_msgs in
-- ANCHOR: map-quiz
def quiz := map (fun (x, y) => x + y) [1, 2, 3]
-- ANCHOR_END: map-quiz

/-! ## Motivation: fold-right (`len`, `sum`, `cat`) -/

-- ANCHOR: len
def len (xs : List α) : Nat :=
  match xs with
  | []      => 0
  | _ :: xs => 1 + len xs
-- ANCHOR_END: len

-- ANCHOR: len-tests
#guard len ([] : List String) == 0
#guard len ["carne", "asada"] == 2
-- ANCHOR_END: len-tests

-- ANCHOR: sum
def sum (xs : List Int) : Int :=
  match xs with
  | []      => 0
  | x :: xs => x + sum xs
-- ANCHOR_END: sum

-- ANCHOR: sum-tests
#guard sum [] == 0
#guard sum [1, 2, 3] == 6
-- ANCHOR_END: sum-tests

-- ANCHOR: cat
def cat (xs : List String) : String :=
  /-?-/
  match xs with
  | []      => ""
  | x :: xs => x ++ cat xs
  /-?-/
-- ANCHOR_END: cat

-- ANCHOR: cat-tests
#guard cat [] == ""
#guard cat ["carne", "asada", "torta"] == "carneasadatorta"
-- ANCHOR_END: cat-tests

-- ANCHOR: cat-prop
def propCatAppend : Prop :=
  ∀ xs ys : List String, cat (xs ++ ys) = cat xs ++ cat ys
-- ANCHOR_END: cat-prop

-- ANCHOR: cat-check
#check_prop propCatAppend
-- ANCHOR_END: cat-check

/-! ## The `foldr` pattern -/

-- ANCHOR: foldr
def foldr (f : α → β → β) (b : β) (xs : List α) : β :=
  match xs with
  | []      => /-?-/b/-?-/
  | x :: xs => /-?-/f x (foldr f b xs)/-?-/
-- ANCHOR_END: foldr

-- ANCHOR: foldr-refactor
def sum' (xs : List Int) : Int :=
  /-?-/foldr (fun x n => x + n) 0 xs/-?-/

def cat' (xs : List String) : String :=
  /-?-/foldr (fun x s => x ++ s) "" xs/-?-/

def len' (xs : List α) : Nat :=
  /-?-/foldr (fun _ n => 1 + n) 0 xs/-?-/
-- ANCHOR_END: foldr-refactor

-- ANCHOR: foldr-short
def sumShort (xs : List Int)    : Int    := foldr (· + ·) 0 xs
def catShort (xs : List String) : String := foldr (· ++ ·) "" xs
-- ANCHOR_END: foldr-short

-- ANCHOR: foldr-tests
#guard sum' [1, 2, 3] == 6
#guard cat' ["carne", "asada", "torta"] == "carneasadatorta"
#guard len' ["carne", "asada"] == 2
-- ANCHOR_END: foldr-tests

-- ANCHOR: foldr-quiz
def foldrQuiz := foldr (fun x v => x :: v) [] [1, 2, 3]
-- ANCHOR_END: foldr-quiz

#guard foldrQuiz == [1, 2, 3]

-- ANCHOR: foldr-props
def propSumAgree : Prop := ∀ xs : List Int, sum' xs = sum xs
def propCatAgree : Prop := ∀ xs : List String, cat' xs = cat xs
def propFoldrCons : Prop := ∀ xs : List Int, foldr (· :: ·) [] xs = xs
-- ANCHOR_END: foldr-props

-- ANCHOR: foldr-check
#check_prop propSumAgree
#check_prop propCatAgree
#check_prop propFoldrCons
-- ANCHOR_END: foldr-check

-- ANCHOR: foldr-proof
theorem FoldrCons (xs : List α) : foldr (· :: ·) [] xs = xs := by
  induction xs with
  | nil => simp [foldr]
  | cons x xs ih => simp [foldr, ih]
-- ANCHOR_END: foldr-proof

/-! ## Tail-recursive fold (`sumTR`, `catTR`, `foldl`) -/

-- ANCHOR: sumTR
def sumTR (xs : List Int) : Int :=
  /-?-/
  helper 0 xs
where
  helper (acc : Int) (xs : List Int) : Int :=
    match xs with
    | []      => acc
    | x :: xs => helper (acc + x) xs
  /-?-/
-- ANCHOR_END: sumTR

-- ANCHOR: sumTR-tests
#guard sumTR [] == 0
#guard sumTR [1, 2, 3] == 6
-- ANCHOR_END: sumTR-tests

-- ANCHOR: sumTR-prop
def propSumTR : Prop := ∀ xs : List Int, sumTR xs = sum xs
-- ANCHOR_END: sumTR-prop

-- ANCHOR: sumTR-check
#check_prop propSumTR
-- ANCHOR_END: sumTR-check

-- ANCHOR: catTR
def catTR (xs : List String) : String :=
  /-?-/
  helper "" xs
where
  helper (acc : String) (xs : List String) : String :=
    match xs with
    | []      => acc
    | x :: xs => helper (acc ++ x) xs
  /-?-/
-- ANCHOR_END: catTR

-- ANCHOR: catTR-tests
#guard catTR [] == ""
#guard catTR ["carne", "asada", "torta"] == "carneasadatorta"
-- ANCHOR_END: catTR-tests

-- ANCHOR: catTR-prop
def propCatTR : Prop := ∀ xs : List String, catTR xs = cat xs
-- ANCHOR_END: catTR-prop

-- ANCHOR: catTR-check
#check_prop propCatTR
-- ANCHOR_END: catTR-check

-- ANCHOR: foldl
def foldl (f : β → α → β) (b : β) (xs : List α) : β :=
  helper b xs
where
  helper (acc : β) (xs : List α) : β :=
    match xs with
    | []      => /-?-/acc/-?-/
    | x :: xs => /-?-/helper (f acc x) xs/-?-/
-- ANCHOR_END: foldl

-- ANCHOR: foldl-refactor
def sumTR' (xs : List Int) : Int :=
  /-?-/foldl (· + ·) 0 xs/-?-/

def catTR' (xs : List String) : String :=
  /-?-/foldl (· ++ ·) "" xs/-?-/
-- ANCHOR_END: foldl-refactor

-- ANCHOR: foldl-tests
#guard sumTR' [1, 2, 3] == 6
#guard catTR' ["carne", "asada", "torta"] == "carneasadatorta"
-- ANCHOR_END: foldl-tests

-- ANCHOR: foldl-quiz
def foldlQuiz := foldl (fun xs x => x :: xs) [] [1, 2, 3]
-- ANCHOR_END: foldl-quiz

#guard foldlQuiz == [3, 2, 1]

-- ANCHOR: foldl-props
def propFoldlSum : Prop :=
  ∀ xs : List Int, foldl (· + ·) 0 xs = foldr (· + ·) 0 xs

def propFoldlRev : Prop :=
  ∀ xs : List Int, foldl (fun acc x => x :: acc) [] xs = xs.reverse
-- ANCHOR_END: foldl-props

-- ANCHOR: foldl-check
#check_prop propFoldlSum
#check_prop propFoldlRev
-- ANCHOR_END: foldl-check

-- ANCHOR: foldl-proof
theorem FoldlSumHelper (acc : Int) (xs : List Int):
  foldl.helper (· + ·) acc xs = acc + foldr (· + ·) 0 xs
  := by
  induction xs generalizing acc <;> grind [foldl.helper, foldr]


theorem FoldlSum : propFoldlSum
  := by
  intro xs
  simp [foldl, FoldlSumHelper]
-- ANCHOR_END: foldl-proof

end Hof
