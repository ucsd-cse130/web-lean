import LiquidLean
import Lectures.Check

/-
  Lecture: Datatypes and Recursion

  The anchors below are included in content/lectures/03-datatypes.typ.
  Lean checks the answers between /-?-/ markers, which render as ???.
-/

namespace Datatypes

/-! ## Products: tuples, aliases, and structures -/

namespace Tuples

-- ANCHOR: tuples
def pixel : Nat × Nat := (10, 20)
def size  : Nat × Nat := (640, 480)

def isInside (p size : Nat × Nat) : Bool :=
  decide (p.1 < size.1 ∧ p.2 < size.2)
-- ANCHOR_END: tuples

end Tuples

namespace Aliases

-- ANCHOR: aliases
abbrev PixelPos := Nat × Nat
abbrev ImageSize := Nat × Nat

def pixel : PixelPos := (10, 20)
def size  : ImageSize := (640, 480)
-- ANCHOR_END: aliases

-- ANCHOR: mix_up
def isInside (p : PixelPos) (size : ImageSize) : Bool :=
  p.1 < size.1 && p.2 < size.2

#eval isInside pixel size  -- true
#eval isInside size pixel  -- false; yikes mixed up the order, but no error!
-- ANCHOR_END: mix_up

#guard isInside pixel size
#guard !isInside size pixel

end Aliases

-- ANCHOR: records
structure PixelPos where
  x : Nat
  y : Nat

structure ImageSize where
  width  : Nat
  height : Nat
-- ANCHOR_END: records

-- ANCHOR: record-values
def pixel : PixelPos := PixelPos.mk 10 20
def size  : ImageSize := { width := 640, height := 480 }
-- ANCHOR_END: record-values

-- ANCHOR: ok-record
def isInside (p : PixelPos) (size : ImageSize) : Bool :=
  p.x < size.width && p.y < size.height

#guard isInside pixel size == true
-- ANCHOR_END: ok-record

/--
error: Application type mismatch: The argument
  size
has type
  ImageSize
but is expected to have type
  PixelPos
in the application
  isInside size
---
info: isInside sorry sorry : Bool
-/
#guard_msgs in
-- ANCHOR: wrong-record
#check isInside size pixel
-- ANCHOR_END: wrong-record

/-! ## Sums: Shapes -/

-- ANCHOR: shapes-structures
structure Circle where
  radius : Nat

structure Rectangle where
  width  : Nat
  height : Nat

def circle2 : Circle := { radius := 2 }
def square4 : Rectangle := { width := 4, height := 4 }
-- ANCHOR_END: shapes-structures

deriving instance Repr, Plausible.Arbitrary, Plausible.Shrinkable for Circle, Rectangle

namespace RawShape

/--
error: Application type mismatch: The argument
  square4
has type
  Rectangle
but is expected to have type
  Circle
in the application
  if round = true then circle2 else square4
-/
#guard_msgs in
-- ANCHOR: mixed-shape
def choose (round : Bool) :=
  if round then circle2 else square4
-- ANCHOR_END: mixed-shape

end RawShape

-- ANCHOR: shape
inductive Shape where
  | mkCircle (circle : Circle)
  | mkRect (rect : Rectangle)
-- ANCHOR_END: shape
  deriving Repr, Plausible.Arbitrary, Plausible.Shrinkable

namespace Shape

-- ANCHOR: shape-choose
def chooseShape (round : Bool) : Shape :=
  if round
    then Shape.mkCircle circle2 -- make a Shape from a Circle
    else Shape.mkRect square4   -- make a Shape from a Rectangle
-- ANCHOR_END: shape-choose

-- ANCHOR: shape-check
#check Shape.mkCircle
-- ANCHOR_END: shape-check

-- ANCHOR: shape-constructors
#check Shape.mkCircle  -- Circle -> Shape
#check Shape.mkRect    -- Rectangle -> Shape
-- ANCHOR_END: shape-constructors

-- ANCHOR: shape-examples
def disk : Shape := .mkCircle circle2
def tile : Shape := .mkRect { width := 4, height := 5 }

def choose (round : Bool) : Shape :=
  if round then disk else tile
-- ANCHOR_END: shape-examples

-- ANCHOR: shape-area-circle-rect
def areaCircle (c : Circle) : Float :=
  let r := Nat.toFloat c.radius;
  3.14159 * r * r

def areaRect (r : Rectangle) : Float :=
  let w := r.width.toFloat
  let h := r.height.toFloat
  w * h
-- ANCHOR_END: shape-area-circle-rect

-- ANCHOR: shape-area-match
def area (s : Shape) : Float :=
  /-?-/
  match s with
  | .mkCircle c => areaCircle c
  | .mkRect r => areaRect r
  /-?-/
-- ANCHOR_END: shape-area-match


-- ANCHOR: match-eval-example
example: area tile = 20.0 := by calc
  area tile
    = area (.mkRect { width := 4, height := 5 })      := by rfl
  _ = areaRect { width := 4, height := 5 }            := by rfl
  _ = Nat.toFloat 4 * Nat.toFloat 5                   := by rfl
  _ = 20.0                                            := by rfl
-- ANCHOR_END: match-eval-example

/--
error: Missing cases:
(mkRect (Rectangle.mk _ _))
-/
#guard_msgs in
-- ANCHOR: shape-missing-case
def missingCase (s : Shape) : Float :=
  match s with
  | .mkCircle c => 3.14159 * c.radius.toFloat * c.radius.toFloat
-- ANCHOR_END: shape-missing-case

/--
error: Redundant alternative: Any expression matching
  mkCircle { radius := 0 }
will match one of the preceding alternatives
-/
#guard_msgs in
-- ANCHOR: shape-redundant-case
def redundantCase (s : Shape) : Float :=
  match s with
  | .mkCircle c => 3.14159 * c.radius.toFloat * c.radius.toFloat
  | .mkCircle { radius := 0 } => 0.0
  | .mkRect r => r.width.toFloat * r.height.toFloat
-- ANCHOR_END: shape-redundant-case

/--
error: Type mismatch
  (r.width, r.height)
has type
  Nat × Nat
but is expected to have type
  Nat
-/
#guard_msgs in
-- ANCHOR: shape-match-bad-type
def measurements (s : Shape) :=
  match s with
  | .mkCircle c => c.radius
  | .mkRect r => (r.width, r.height)
-- ANCHOR_END: shape-match-bad-type

-- ANCHOR: shape-match-good-type
def straightSides (s : Shape) :=
  match s with
  | .mkCircle _ => 0
  | .mkRect _ => 4
-- ANCHOR_END: shape-match-good-type
example : Shape -> Nat := straightSides

end Shape

/-! ## Sums: NanoMarkdown -/

namespace RawParagraph

/--
error: Application type mismatch: The argument
  "There are two types of languages:"
has type
  String
but is expected to have type
  Nat × String
in the application
  if showTitle = true then (1, "Notes from 130") else "There are two types of languages:"
-/
#guard_msgs in
-- ANCHOR: mixed-paragraph
def opening (showTitle : Bool) :=
  if showTitle then ((1, "Notes from 130") : Nat × String)
  else "There are two types of languages:"
-- ANCHOR_END: mixed-paragraph

end RawParagraph

-- ANCHOR: paragraph
inductive Paragraph where
  | text (str : String)
  | heading (level : Nat) (str : String)
-- ANCHOR_END: paragraph
  deriving Repr, Plausible.Arbitrary, Plausible.Shrinkable

-- ANCHOR: paragraph-check
#check Paragraph.text "Hey there!"
-- ANCHOR_END: paragraph-check

-- ANCHOR: paragraph-constructors
#check Paragraph.text     -- String -> Paragraph
#check Paragraph.heading  -- Nat -> String -> Paragraph
-- ANCHOR_END: paragraph-constructors

-- ANCHOR: paragraph-examples
def title : Paragraph := .heading 1 "Notes from 130"
def intro : Paragraph := .text "There are two types of languages:"

def opening (showTitle : Bool) : Paragraph :=
  if showTitle then title else intro
-- ANCHOR_END: paragraph-examples

/-! ## Pattern matching -/

-- ANCHOR: wrap
def wrap (tag body : String) : String :=
  "<" ++ tag ++ ">" ++ body ++ "</" ++ tag ++ ">"
-- ANCHOR_END: wrap

-- ANCHOR: html-match
def html (p : Paragraph) : String :=
  match p with
  | .text str => wrap "p" str
  | .heading level str => wrap ("h" ++ toString level) str
-- ANCHOR_END: html-match

-- ANCHOR: html-equations
def html' : Paragraph -> String
  | .text str => wrap "p" str
  | .heading level str => wrap ("h" ++ toString level) str
-- ANCHOR_END: html-equations

-- ANCHOR: html-tests
#guard html (.text "Hello!") == "<p>Hello!</p>"
#guard html (.heading 2 "Intro") == "<h2>Intro</h2>"
-- ANCHOR_END: html-tests

-- ANCHOR: html-prop
def propHtmlFormsAgree : Prop := ∀ p : Paragraph, html p = html' p
-- ANCHOR_END: html-prop

-- ANCHOR: html-check
#check_prop propHtmlFormsAgree
-- ANCHOR_END: html-check

-- ANCHOR: html-proof
theorem HtmlFormsAgree : propHtmlFormsAgree := by
  intro p
  cases p <;> rfl
-- ANCHOR_END: html-proof

/--
error: Missing cases:
(Paragraph.heading _ (String.ofByteArray (ByteArray.mk (Array.mk _)) (ByteArray.IsValidUTF8.intro _ _)))
-/
#guard_msgs in
-- ANCHOR: missing-case
def missingCase (p : Paragraph) : String :=
  match p with
  | .text str => wrap "p" str
-- ANCHOR_END: missing-case

/--
error: Redundant alternative: Any expression matching
  Paragraph.heading 0 str
will match one of the preceding alternatives
-/
#guard_msgs in
-- ANCHOR: redundant-case
def redundantCase (p : Paragraph) : String :=
  match p with
  | .text str => wrap "p" str
  | .heading level str => wrap ("h" ++ toString level) str
  | .heading 0 str => wrap "h1" str
-- ANCHOR_END: redundant-case

/--
error: Type mismatch
  level
has type
  Nat
but is expected to have type
  String
-/
#guard_msgs in
-- ANCHOR: match-bad-type
def mixedResult :=
  match Paragraph.text "Hey there!" with
  | .text str => str
  | .heading level _ => level
-- ANCHOR_END: match-bad-type

-- ANCHOR: match-good-type
def paragraphKind :=
  match Paragraph.text "Hey there!" with
  | .text _ => 1
  | .heading _ _ => 2
-- ANCHOR_END: match-good-type
example : Nat := paragraphKind

/-! ## Lists -/

namespace Lists

-- ANCHOR: list-cons-examples
#guard 3 :: [] == [3]
#guard 2 :: (3 :: []) == [2, 3]
#guard 1 :: (2 :: (3 :: [])) == [1, 2, 3]
-- ANCHOR_END: list-cons-examples

-- ANCHOR: list-typed-examples
def chars : List Char := ['a', 'b', 'c']
def ints  : List Int  := [1, 3, 5, 7]
def pairs : List (Int × Bool) := [(1, true), (2, false)]
-- ANCHOR_END: list-typed-examples

-- ANCHOR: list-things-quiz
def things := [ [1], [2, 3], [4, 5, 6] ]
-- ANCHOR_END: list-things-quiz
example : List (List Nat) := things

/--
error: failed to synthesize instance of type class
  OfNat Char 1
numerals are polymorphic in Lean, but the numeral `1` cannot be used in a context where the expected type is
  Char
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
---
error: failed to synthesize instance of type class
  OfNat Char 2
numerals are polymorphic in Lean, but the numeral `2` cannot be used in a context where the expected type is
  Char
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
-- ANCHOR: list-oops
def oops := [1, 2, 'c']
-- ANCHOR_END: list-oops

-- ANCHOR: copy3
def copy3 (x : α) : List α :=
  /-?-/[x, x, x]/-?-/
-- ANCHOR_END: copy3

-- ANCHOR: copy3-tests
#guard copy3 5 == [5, 5, 5]
#guard copy3 "cat" == ["cat", "cat", "cat"]
-- ANCHOR_END: copy3-tests

-- ANCHOR: copy3-prop
def propCopy3Length : Prop := ∀ x : Int, (copy3 x).length = 3
-- ANCHOR_END: copy3-prop

-- ANCHOR: copy3-check
#check_prop propCopy3Length
-- ANCHOR_END: copy3-check

-- ANCHOR: clone
def clone (n : Nat) (x : α) : List α :=
  /-?-/
  match n with
  | 0     => []
  | n + 1 => x :: clone n x
  /-?-/
-- ANCHOR_END: clone

-- ANCHOR: clone-tests
#guard clone 0 "cat" == []
#guard clone 1 "cat" == ["cat"]
#guard clone 2 "cat" == ["cat", "cat"]
#guard clone 3 "cat" == ["cat", "cat", "cat"]
#guard clone 3 100   == [100, 100, 100]
-- ANCHOR_END: clone-tests

-- ANCHOR: clone-prop
def propCloneLength : Prop :=
  /-?-/ ∀ (n : Nat) (x : Int), (clone n x).length = n /-?-/
-- ANCHOR_END: clone-prop

-- ANCHOR: clone-check
#check_prop propCloneLength
-- ANCHOR_END: clone-check

-- ANCHOR: range
def range (i j : Nat) : List Nat :=
  /-?-/
  if i > j then []
  else i :: range (i + 1) j
termination_by j + 1 - i
  /-?-/
-- ANCHOR_END: range

-- ANCHOR: range-tests
#guard range 4 3 == []
#guard range 3 3 == [3]
#guard range 2 3 == [2, 3]
#guard range 1 3 == [1, 2, 3]
#guard range 0 3 == [0, 1, 2, 3]
-- ANCHOR_END: range-tests

-- ANCHOR: range-prop
def propRangeLength : Prop :=
  ∀ i j : Nat, (range i j).length = if i ≤ j then j - i + 1 else 0
-- ANCHOR_END: range-prop

-- ANCHOR: range-check
#check_prop propRangeLength
-- ANCHOR_END: range-check

-- ANCHOR: firstElem
def firstElem (xs : List Int) : Int :=
  /-?-/
  match xs with
  | []     => 0
  | x :: _ => x
  /-?-/
-- ANCHOR_END: firstElem

-- ANCHOR: firstElem-tests
#guard firstElem [] == 0
#guard firstElem [10, 20, 30] == 10
#guard firstElem [5, 6, 7, 8] == 5
-- ANCHOR_END: firstElem-tests

-- ANCHOR: firstElem-prop
def propFirstElemCons : Prop :=
  ∀ (x : Int) (xs : List Int), firstElem (x :: xs) = x
-- ANCHOR_END: firstElem-prop

-- ANCHOR: firstElem-check
#check_prop propFirstElemCons
-- ANCHOR_END: firstElem-check

-- ANCHOR: list-mystery
def mystery (l : List α) : Nat :=
  match l with
  | []      => 0
  | _ :: xs => 1 + mystery xs
-- ANCHOR_END: list-mystery

#guard mystery [10, 20, 30] == 3

-- ANCHOR: sumList
def sumList (xs : List Int) : Int :=
  /-?-/
  match xs with
  | []      => 0
  | x :: xs => x + sumList xs
  /-?-/
-- ANCHOR_END: sumList

-- ANCHOR: sumList-tests
#guard sumList [] == 0
#guard sumList [3] == 3
#guard sumList [2, 3] == 5
#guard sumList [1, 2, 3] == 6
-- ANCHOR_END: sumList-tests

-- ANCHOR: sumList-prop
def propSumListAppend : Prop :=
  ∀ xs ys : List Int, sumList (xs ++ ys) = sumList xs + sumList ys
-- ANCHOR_END: sumList-prop

-- ANCHOR: sumList-check
#check_prop propSumListAppend
-- ANCHOR_END: sumList-check

-- ANCHOR: take
def take (n : Nat) (xs : List α) : List α :=
  /-?-/
  match n, xs with
  | 0,     _       => []
  | _,     []      => []
  | n + 1, x :: xs => x :: take n xs
  /-?-/
-- ANCHOR_END: take

-- ANCHOR: take-tests
#guard take 0 [1, 2, 3] == []
#guard take 2 [1, 2, 3] == [1, 2]
#guard take 5 [1, 2, 3] == [1, 2, 3]
#guard take 2 ([] : List Int) == []
-- ANCHOR_END: take-tests

-- ANCHOR: take-prop
def propTake : Prop :=
  /-?-/ ∀ (n : Nat) (xs : List Int), (take n xs).length = min n xs.length /-?-/
-- ANCHOR_END: take-prop

-- ANCHOR: take-check
#check_prop propTake
-- ANCHOR_END: take-check

-- ANCHOR: drop
def drop (n : Nat) (xs : List α) : List α :=
  /-?-/
  match n, xs with
  | 0,     xs      => xs
  | _,     []      => []
  | n + 1, _ :: xs => drop n xs
  /-?-/
-- ANCHOR_END: drop

-- ANCHOR: drop-tests
#guard drop 0 [1, 2, 3] == [1, 2, 3]
#guard drop 2 [1, 2, 3] == [3]
#guard drop 5 [1, 2, 3] == []
#guard drop 2 ([] : List Int) == []
-- ANCHOR_END: drop-tests

-- ANCHOR: drop-prop
def propDrop : Prop :=
  /-?-/ ∀ (n : Nat) (xs : List Int), take n xs ++ drop n xs = xs /-?-/
-- ANCHOR_END: drop-prop

-- ANCHOR: drop-check
#check_prop propDrop
-- ANCHOR_END: drop-check

-- ANCHOR: append
def append (xs ys : List α) : List α :=
  /-?-/
  match xs with
  | []      => ys
  | x :: xs => x :: append xs ys
  /-?-/
-- ANCHOR_END: append

-- ANCHOR: append-tests
#guard append [] [1, 2, 3] == [1, 2, 3]
#guard append [1, 2, 3] [] == [1, 2, 3]
#guard append [1, 2, 3] [4] == [1, 2, 3, 4]
-- ANCHOR_END: append-tests

-- ANCHOR: append-prop
def propAppendLength : Prop :=
  ∀ xs ys : List Int, (append xs ys).length = xs.length + ys.length
-- ANCHOR_END: append-prop

-- ANCHOR: append-check
#check_prop propAppendLength
-- ANCHOR_END: append-check

-- ANCHOR: append-proof
theorem AppendLength : propAppendLength := by
  intro xs ys
  induction xs with
  | nil => simp [append]
  | cons x xs ih => simp [append, ih]; omega
-- ANCHOR_END: append-proof

end Lists

/-! ## Recursive data: natural numbers -/

-- ANCHOR: peano
inductive Peano where
  | zero
  | succ (n : Peano)
-- ANCHOR_END: peano
  deriving Repr, DecidableEq, Plausible.Arbitrary, Plausible.Shrinkable

namespace Peano

-- ANCHOR: peano-values-quiz
def p0 : Peano := /-?-/.zero/-?-/

def p1 : Peano := /-?-/.succ p0/-?-/

def p2 : Peano := /-?-/.succ p1/-?-/

def p3 : Peano := /-?-/.succ p2/-?-/
-- ANCHOR_END: peano-values-quiz

-- ANCHOR: peano-values
def one : Peano := .succ .zero
def two : Peano := .succ one
def three : Peano := .succ two
-- ANCHOR_END: peano-values

-- ANCHOR: toNat
def toNat (p: Peano) : Nat :=
  /-?-/
  match p with
  | .zero   => 0
  | .succ n => 1 + toNat n
  /-?-/
-- ANCHOR_END: toNat

-- ANCHOR: toNat-tests
#guard toNat p0 == 0
#guard toNat p1 == 1
#guard toNat p2 == 2
#guard toNat p3 == 3
-- ANCHOR_END: toNat-tests

-- ANCHOR: int-peano-quiz
def mystery (n: Nat) : Peano :=
  if n = 0
    then .zero
    else .succ (mystery (n - 1))

#eval mystery 2
-- ANCHOR_END: int-peano-quiz

-- ANCHOR: fromNat
def fromNat (n: Nat) : Peano :=
  if n = 0
    then .zero
    else .succ (fromNat (n - 1))
-- ANCHOR_END: fromNat



-- ANCHOR: roundtrip-props
def propToFrom : Prop := ∀ n : Nat, toNat (fromNat n) = n
def propFromTo : Prop := ∀ n : Peano, fromNat (toNat n) = n
-- ANCHOR_END: roundtrip-props

-- ANCHOR: roundtrip-check
#check_prop propToFrom
#check_prop propFromTo
-- ANCHOR_END: roundtrip-check

-- ANCHOR: roundtrip-proof
theorem ToFrom : propToFrom := by
  unfold propToFrom
  intro n
  induction n with
  | zero => rw [fromNat]; rfl
  | succ n ih => rw [fromNat]; simp [toNat, ih, Nat.add_comm]

theorem FromTo : propFromTo := by
  intro n
  induction n with
  | zero => rw [toNat, fromNat]; rfl
  | succ n ih =>
    rw [toNat, fromNat]
    simp [ih]
-- ANCHOR_END: roundtrip-proof

-- ANCHOR: add
def add (n m : Peano) : Peano :=
  match n, m with
  | .zero,   m => /-?-/m/-?-/
  | .succ n, m => /-?-/.succ (add n m)/-?-/
-- ANCHOR_END: add

-- ANCHOR: add-tests
#guard add p0 p0 == p0
#guard add p0 p1 == p1
#guard add p0 p2 == p2
#guard add p0 p3 == p3
#guard add p1 p0 == p1
#guard add p1 p1 == p2
#guard add p1 p2 == p3
-- ANCHOR_END: add-tests

-- ANCHOR: add-prop
def propAddOk : Prop := ∀ n m : Peano, toNat (add n m) = toNat n + toNat m
-- ANCHOR_END: add-prop

-- ANCHOR: add-check
#check_prop propAddOk
-- ANCHOR_END: add-check

-- ANCHOR: add-proof
theorem AddOk : propAddOk := by
  intro n m
  induction n with
  | zero => simp [add, toNat]
  | succ n ih => simp [add, toNat, ih, Nat.add_assoc]
-- ANCHOR_END: add-proof

-- ANCHOR: sub
def sub (n m : Peano) : Peano :=
  match n, m with
  | n,       .zero   => /-?-/n/-?-/
  | .zero,   .succ _ => /-?-/.zero/-?-/
  | .succ n, .succ m => /-?-/sub n m/-?-/
-- ANCHOR_END: sub

rspec sub.ok : (n: Peano) -> (m: Peano) -> {v: Peano // toNat v = toNat n - toNat m}
  -- := by liquid
rcheck sub

-- ANCHOR: sub-tests
#guard sub two .zero == two
#guard sub .zero two == .zero
#guard sub three two == one
#guard sub one two == .zero
-- ANCHOR_END: sub-tests

-- ANCHOR: sub-prop
def propSubOk : Prop := ∀ n m : Peano, toNat (sub n m) = toNat n - toNat m
-- ANCHOR_END: sub-prop

-- ANCHOR: sub-check
#check_prop propSubOk
-- ANCHOR_END: sub-check

-- ANCHOR: sub-proof
theorem SubOk : propSubOk := by
  intro n m
  induction n generalizing m with
  | zero => cases m <;> simp [sub, toNat]
  | succ n ih =>
    cases m with
    | zero => simp [sub, toNat]
    | succ m => simpa [sub, toNat, Nat.add_comm 1] using ih m
-- ANCHOR_END: sub-proof

end Peano

/-! ## Recursive data: expressions -/

-- ANCHOR: expr
inductive Expr where
  | num (n : Int)
  | add (left right : Expr)
  | sub (left right : Expr)
  | mul (left right : Expr)
-- ANCHOR_END: expr
  deriving Repr, Plausible.Arbitrary, Plausible.Shrinkable

namespace Expr

-- ANCHOR: expr-values
def e₀ : Expr := .add (.num 4) (.num 3)
def e₁ : Expr := .sub (.num 3) (.num 6)
def e₂ : Expr := .mul e₀ e₁
-- ANCHOR_END: expr-values

-- ANCHOR: eval
def eval (e : Expr) : Int :=
  match e with
  | .num n   => /-?-/n/-?-/
  | .add l r => /-?-/eval l + eval r/-?-/
  | .sub l r => /-?-/eval l - eval r/-?-/
  | .mul l r => /-?-/eval l * eval r/-?-/
-- ANCHOR_END: eval

-- ANCHOR: eval-tests
#guard eval (.num 4) == 4
#guard eval e₀ == 7
#guard eval e₁ == -3
#guard eval e₂ == -21
-- ANCHOR_END: eval-tests

-- ANCHOR: eval-prop
def propEvalAddZero : Prop := ∀ e : Expr, eval (.add e (.num 0)) = eval e
-- ANCHOR_END: eval-prop

-- ANCHOR: eval-check
#check_prop propEvalAddZero {maxSize := 12}
-- ANCHOR_END: eval-check

-- ANCHOR: eval-proof
theorem EvalAddZero : propEvalAddZero := by
  intro e
  simp [eval]
-- ANCHOR_END: eval-proof

end Expr

/-! ## Recursive data: trees -/

-- ANCHOR: tree
inductive Tree where
  | leaf
  | node (value : Int) (left right : Tree)
-- ANCHOR_END: tree
  deriving Repr, Plausible.Arbitrary, Plausible.Shrinkable

namespace Tree

-- ANCHOR: tree-value
def t1234 : Tree := .node 1
  (.node 2 (.node 3 .leaf .leaf) .leaf)
  (.node 4 .leaf .leaf)
-- ANCHOR_END: tree-value

-- ANCHOR: depth
def depth (t : Tree) : Nat :=
  match t with
  | .leaf       => /-?-/0/-?-/
  | .node _ l r => /-?-/1 + max (depth l) (depth r)/-?-/
-- ANCHOR_END: depth

-- ANCHOR: depth-tests
#guard depth .leaf == 0
#guard depth (.node 1 .leaf .leaf) == 1
#guard depth t1234 == 3
-- ANCHOR_END: depth-tests

-- ANCHOR: depth-prop
def propDepthSwap : Prop :=
  ∀ (v : Int) (l r : Tree), depth (.node v l r) = depth (.node v r l)
-- ANCHOR_END: depth-prop

-- ANCHOR: depth-check
#check_prop propDepthSwap {maxSize := 12}
-- ANCHOR_END: depth-check

-- ANCHOR: depth-proof
theorem DepthSwap : propDepthSwap := by
  intro v l r
  simp [depth, Nat.max_comm]
-- ANCHOR_END: depth-proof

end Tree

-- ANCHOR: leaf-tree
inductive LeafTree where
  | leaf (value : Int)
  | node (left right : LeafTree)

def t12345 : LeafTree := .node
  (.node (.node (.leaf 1) (.leaf 2)) (.leaf 3))
  (.node (.leaf 4) (.leaf 5))
-- ANCHOR_END: leaf-tree

/-! ## Tail recursion -/

-- ANCHOR: fac
def fac (n: Nat): Nat :=
  match n with
  | 0     => 1
  | n + 1 => (n + 1) * fac n
-- ANCHOR_END: fac

-- ANCHOR: facTR
def facTR (n : Nat) : Nat := loop 1 n
where
  loop (acc n : Nat) : Nat :=
    match n with
    | 0     => /-?-/acc/-?-/
    | n + 1 => /-?-/loop (acc * (n + 1)) n/-?-/
-- ANCHOR_END: facTR

-- ANCHOR: fac-tests
#guard facTR 0 == 1
#guard facTR 1 == 1
#guard facTR 4 == 24
-- ANCHOR_END: fac-tests

rspec facTR.loop.ok : (acc: Nat) -> (n : Nat) -> {v: Nat // v = acc * fac n }
rcheck facTR.loop

rspec facTR.ok : (n : Nat) -> {v: Nat // v = fac n }
rcheck facTR

#check_prop facTR.ok

-- ANCHOR: fac-prop
def propFacSame : Prop := ∀ n : Nat, facTR n = fac n
-- ANCHOR_END: fac-prop

-- ANCHOR: fac-check
#check_prop propFacSame
-- ANCHOR_END: fac-check

-- ANCHOR: fac-proof
theorem FacLoop (acc n : Nat) : facTR.loop acc n = acc * fac n := by
  induction n generalizing acc with
  | zero => simp [facTR.loop, fac]
  | succ n ih => simp [facTR.loop, fac, ih, Nat.mul_assoc]

theorem FacSame : propFacSame := by
  intro n
  simp [facTR, FacLoop]
-- ANCHOR_END: fac-proof

end Datatypes
